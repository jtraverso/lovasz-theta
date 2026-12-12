#!/usr/bin/env python3
"""Publish one verified Paper IV tag without replacing existing tags or assets.

Called only by the workflow's successful push-to-main publication job. An
existing draft may receive missing, identical-edition assets; a published
release is only checked. Any conflicting tag, filename or byte is an error.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

TAG = "paper-iv-v1.0.1"
STEM = "psd-quadratic-paper-iv-v1.0.1"
TITLE = "Block allocation for sparse semidefinite images — Paper IV, Preprint 1.0.1"
EXPECTED = {
    STEM + ".zip", STEM + ".zip.sha256",
    "paper-iv-preprint-1.0.1-en.pdf", "paper-iv-preprint-1.0.1-es.pdf",
    "companion-en.pdf", "companion-es.pdf", "SHA256SUMS",
    "psd-iv-formal-preprint-1.0.1.zip",
}


def run(arguments):
    return subprocess.check_output(arguments, text=True).strip()


def api(path):
    return json.loads(run(["gh", "api", "--paginate", "--slurp", path]))


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def local_assets(directory):
    paths = {p.name: p for p in directory.iterdir()}
    if set(paths) != EXPECTED or any(not p.is_file() or p.is_symlink() for p in paths.values()):
        raise ValueError("Unexpected local release asset inventory")
    expected_lines = {
        digest(path) + "  " + name
        for name, path in paths.items() if name != "SHA256SUMS"
    }
    actual_lines = paths["SHA256SUMS"].read_text().splitlines()
    if len(actual_lines) != len(expected_lines) or set(actual_lines) != expected_lines:
        raise ValueError("Release asset checksum manifest is incomplete or stale")
    return paths


def tag_commit():
    rows = run(["git", "ls-remote", "--tags", "origin",
                "refs/tags/" + TAG, "refs/tags/" + TAG + "^{}"]).splitlines()
    refs = {}
    for row in rows:
        commit, ref = row.split()
        if ref in refs:
            raise RuntimeError("Duplicate remote tag reference")
        refs[ref] = commit
    if not refs:
        return None
    return refs.get("refs/tags/" + TAG + "^{}", refs.get("refs/tags/" + TAG))


def release_record(repository):
    matches = [r for page in api(f"repos/{repository}/releases?per_page=100")
               for r in page if r["tag_name"] == TAG]
    if len(matches) > 1:
        raise RuntimeError("Duplicate release tag")
    return matches[0] if matches else None


def check_remote_assets(repository, release, expected, require_complete):
    entries = [a for page in api(f"repos/{repository}/releases/{release['id']}/assets?per_page=100")
               for a in page]
    names = [a["name"] for a in entries]
    if len(names) != len(set(names)) or not set(names) <= set(expected):
        raise RuntimeError("Existing release has duplicate or unexpected assets")
    if require_complete and set(names) != set(expected):
        raise RuntimeError("Published release assets are incomplete; refusing to alter them")
    for entry in entries:
        if entry["size"] != expected[entry["name"]].stat().st_size:
            raise RuntimeError("Existing asset has conflicting size: " + entry["name"])
    if entries:
        with tempfile.TemporaryDirectory(prefix="paper-iv-release-check-") as temporary:
            run(["gh", "release", "download", TAG, "--repo", repository, "--dir", temporary])
            downloaded = {p.name: p for p in Path(temporary).iterdir()}
            if set(downloaded) != set(names):
                raise RuntimeError("Release asset inventory changed while downloading")
            for name, path in downloaded.items():
                if not path.is_file() or digest(path) != digest(expected[name]):
                    raise RuntimeError("Existing asset has conflicting bytes: " + name)
    return sorted(set(expected) - set(names))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", required=True, type=Path)
    parser.add_argument("--notes", required=True, type=Path)
    arguments = parser.parse_args()
    if os.environ.get("GITHUB_EVENT_NAME") != "push" or os.environ.get("GITHUB_REF") != "refs/heads/main":
        raise RuntimeError("Publication is permitted only for a verified push to main")
    repository, commit = os.environ.get("GITHUB_REPOSITORY", ""), os.environ.get("GITHUB_SHA", "")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("Invalid repository")
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or run(["git", "rev-parse", "HEAD"]) != commit:
        raise ValueError("The checkout is not the verified push commit")
    assets = local_assets(arguments.assets.resolve())
    if not arguments.notes.is_file():
        raise FileNotFoundError(arguments.notes)
    tagged = tag_commit()
    if tagged is not None and tagged != commit:
        raise RuntimeError(f"Tag {TAG} already points to another commit: {tagged}")
    release = release_record(repository)
    if release is not None:
        if not release["draft"] and tagged is None:
            raise RuntimeError("Published release is missing its tag")
        if release["draft"] and tagged is None and release["target_commitish"] != commit:
            raise RuntimeError("Existing draft belongs to a different commit")
    else:
        run(["gh", "release", "create", TAG, "--repo", repository, "--draft",
             "--target", commit, "--title", TITLE, "--notes-file", str(arguments.notes)])
        release = release_record(repository)
        if release is None or not release["draft"]:
            raise RuntimeError("Draft creation was not confirmed")
    missing = check_remote_assets(repository, release, assets, require_complete=not release["draft"])
    if missing:
        # No --clobber: neither this workflow nor a concurrent writer may replace assets.
        run(["gh", "release", "upload", TAG, "--repo", repository,
             *(str(assets[name]) for name in missing)])
    check_remote_assets(repository, release, assets, require_complete=True)
    tagged = tag_commit()
    if tagged is not None and tagged != commit:
        raise RuntimeError("Tag changed during verification; publication stopped")
    if release["draft"]:
        run(["gh", "release", "edit", TAG, "--repo", repository, "--draft=false"])
    published = release_record(repository)
    if published is None or published["draft"] or tag_commit() != commit:
        raise RuntimeError("Final public release/tag verification failed")
    check_remote_assets(repository, published, assets, require_complete=True)
    print(json.dumps({
        "status": "PUBLISHED_VERIFIED", "tag": TAG, "commit": commit,
        "url": published["html_url"],
        "assets": {name: digest(path) for name, path in sorted(assets.items())},
    }, indent=2))


if __name__ == "__main__":
    main()

