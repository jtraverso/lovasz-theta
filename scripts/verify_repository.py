#!/usr/bin/env python3
"""Check the repository manifest, the 2026-12-13 path migration and the publication index.

  python3 scripts/verify_repository.py           verify
  python3 scripts/verify_repository.py --write   regenerate manifest_sha256.txt

manifest_sha256.txt lists the SHA-256 of every file tracked by Git
(`git ls-files`), except manifest_sha256.txt itself, one "<sha256>  <path>"
line per file, sorted by path, with LF line endings.  Outside a Git checkout
the listed files are verified without the completeness check.
Python 3.9+ standard library only; no Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import series_paths  # noqa: E402

ROOT = series_paths.REPOSITORY
MANIFEST = "manifest_sha256.txt"


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def tracked():
    try:
        out = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z"], capture_output=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return sorted({p for p in out.decode("utf-8").split("\0") if p and p != MANIFEST})


def write_manifest():
    files = tracked()
    if files is None:
        raise SystemExit("--write needs a Git checkout")
    lines = [f"{sha(ROOT / p)}  {p}\n" for p in files]
    (ROOT / MANIFEST).write_text("".join(lines), encoding="utf-8", newline="\n")
    print(f"Wrote {MANIFEST} with {len(lines)} entries.")


def verify():
    errors, checks = [], {}

    # 1. Repository manifest.
    entries = {}
    for line in (ROOT / MANIFEST).read_text(encoding="utf-8").splitlines():
        digest, path = line.split("  ", 1)
        entries[path] = digest
    for path, digest in entries.items():
        if not (ROOT / path).is_file():
            errors.append("Missing file: " + path)
        elif sha(ROOT / path) != digest:
            errors.append("SHA-256 differs: " + path)
    files = tracked()
    if files is not None and set(files) != set(entries):
        extra, missing = sorted(set(files) - set(entries)), sorted(set(entries) - set(files))
        errors.append(f"Manifest inventory differs: untracked-in-manifest={extra[:5]} not-tracked={missing[:5]}")
    checks["manifest_entries"] = len(entries)

    # 2. Path migration: targets exist, old locations hold only their stub.
    migration = series_paths.load(ROOT)
    for old, new in migration["files"].items():
        if not (ROOT / new).is_file():
            errors.append(f"Migrated file missing: {old} -> {new}")
    for old, new in migration["directories"].items():
        if not (ROOT / new).is_dir():
            errors.append(f"Migrated directory missing: {old} -> {new}")
    for old, stub in migration["stubs"].items():
        content = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / old).rglob("*") if p.is_file()) \
            if (ROOT / old).is_dir() else []
        if content != [stub]:
            errors.append(f"Old location {old} should contain only {stub}: {content[:5]}")
    for paper, record in migration["packages"].items():
        for rel, target in record["relocated_members"].items():
            if not (ROOT / target).is_file():
                errors.append(f"Paper {paper} relocated member missing: {rel} -> {target}")
    checks["migrated_files"] = len(migration["files"])
    checks["relocated_members"] = sum(len(r["relocated_members"]) for r in migration["packages"].values())

    # 3. Publication index: local paths of the current editions exist.
    index = json.loads((ROOT / "PUBLICATION_INDEX.json").read_text(encoding="utf-8"))
    local = []

    def walk(node, key=""):
        if isinstance(node, dict):
            for k, v in node.items():
                if k not in ("previous_editions", "released_path", "relocated_members", "palomar",
                             "repository", "doi", "doi_concept", "tag"):
                    walk(v, k)
        elif isinstance(node, list):
            for v in node:
                walk(v, key)
        elif isinstance(node, str) and "://" not in node and "/" in node:
            local.append(node)

    walk(index)
    for path in local:
        if not (ROOT / path).exists():
            errors.append("Publication index path missing: " + path)
    checks["index_local_paths"] = len(local)

    status = "FAIL" if errors else "PASS"
    print(json.dumps({"status": status, "checks": checks, "errors": errors}, indent=2))
    return 1 if errors else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true", help="regenerate manifest_sha256.txt")
    if parser.parse_args().write:
        write_manifest()
    else:
        sys.exit(verify())
