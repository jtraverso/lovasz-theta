#!/usr/bin/env python3
"""Materialize and verify Paper IV archives, then stage eight release assets."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

REPOSITORY = Path(__file__).resolve().parents[2]
PAPER = Path("preprints/PSD-QUADRATIC-IV")
DIST = Path("distributions/PSD-QUADRATIC-IV")
STEM = "psd-quadratic-paper-iv-v1.0.1"
FORMAL_ARCHIVE = "05_formalization/psd-iv-formal-preprint-1.0.1.zip"
DOCUMENTS = (
    "01_manuscript/paper-iv-preprint-1.0.1-en.pdf",
    "01_manuscript/paper-iv-preprint-1.0.1-es.pdf",
    "05_formalization/companion-en.pdf",
    "05_formalization/companion-es.pdf",
)


def digest(stream):
    h = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(chunk)
    return h.hexdigest()


def checksum(path):
    with path.open("rb") as stream:
        return digest(stream) + "  " + path.name + "\n"


def prepare(output, repository=REPOSITORY):
    repository = repository.resolve()
    paper, dist = repository / PAPER, repository / DIST
    output = output.resolve()
    if any(output == root or root in output.parents for root in [paper, dist]):
        raise ValueError("Asset output must be outside the frozen source and distribution")
    if output.exists() and any(output.iterdir()):
        raise ValueError(f"Asset directory must be empty: {output}")
    subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("materialize-paper-iv-archives.py")),
                    "--repo-root", str(repository)], check=True)
    archive_path = dist / (STEM + ".zip")
    sidecar = archive_path.with_suffix(".zip.sha256")
    if sidecar.read_text() != checksum(archive_path):
        raise ValueError("Distribution ZIP checksum mismatch")
    members = list(paper.rglob("*"))
    if any(p.is_symlink() for p in members):
        raise ValueError("A frozen package cannot contain symbolic links")
    sources = {f"{STEM}/{p.relative_to(paper).as_posix()}": p for p in members if p.is_file()}
    if not sources:
        raise ValueError("Empty frozen package")
    with ZipFile(archive_path) as archive:
        entries = archive.namelist()
        if len(entries) != len(sources) or set(entries) != sources.keys():
            raise ValueError("Distribution ZIP inventory differs from the checked-out edition")
        for name, path in sources.items():
            if archive.getinfo(name).file_size != path.stat().st_size:
                raise ValueError(f"Distribution ZIP member size differs: {name}")
            with archive.open(name) as packed, path.open("rb") as original:
                if digest(packed) != digest(original):
                    raise ValueError(f"Distribution ZIP member differs: {name}")
    assets = [archive_path, *(paper / name for name in DOCUMENTS), paper / FORMAL_ARCHIVE, sidecar]
    if any(not p.is_file() or p.is_symlink() for p in assets):
        raise ValueError("Missing or nonregular release asset")
    if len({p.name for p in assets}) != len(assets):
        raise ValueError("Release asset names collide")
    output.mkdir(parents=True, exist_ok=True)
    for path in assets:
        shutil.copyfile(path, output / path.name)
    (output / "SHA256SUMS").write_text("".join(checksum(output / p.name) for p in assets))
    print(f"Verified all {len(sources)} ZIP members and staged {len(assets) + 1} release files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repository-root", type=Path, default=REPOSITORY)
    arguments = parser.parse_args()
    prepare(arguments.output, arguments.repository_root)

