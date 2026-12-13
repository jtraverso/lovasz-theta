"""Resolve pre-2026-12-13 repository paths and rebuild released package views.

The released editions keep their frozen, package-relative manifests and
verifiers.  The 2026-12-13 restructuring moved a few Paper IV members out of
the package (see publication/PATH_MIGRATION_2026-12-13.json).  This module maps
old repository paths to their current location and reassembles the exact
released file set of each paper, so the frozen verifiers can run unchanged.

Python 3.9+ standard library only.
"""
from __future__ import annotations

import json
import shutil
from pathlib import Path, PurePosixPath

REPOSITORY = Path(__file__).resolve().parents[1]
MIGRATION = PurePosixPath("publication/PATH_MIGRATION_2026-12-13.json")


def load(root: Path = REPOSITORY) -> dict:
    return json.loads((Path(root) / MIGRATION).read_text(encoding="utf-8"))


def resolve(path: str, migration: dict | None = None) -> str:
    """Map a repository path written before 2026-12-13 to its current location."""
    migration = migration or load()
    path = PurePosixPath(path).as_posix()
    if path in migration["files"]:
        return migration["files"][path]
    for old in sorted(migration["directories"], key=len, reverse=True):
        if path == old or path.startswith(old + "/"):
            return migration["directories"][old] + path[len(old):]
    return path


def package_view(paper: str, root: Path = REPOSITORY, migration: dict | None = None) -> dict:
    """Return {package-relative name: current file} for the released layout of a paper."""
    root = Path(root)
    migration = migration or load(root)
    record = migration["packages"][paper]
    base = root / record["path"]
    relocated = record["relocated_members"]
    moved_inside = {target[len(record["path"]) + 1:] for target in relocated.values()
                    if target.startswith(record["path"] + "/")}
    view = {}
    for path in base.rglob("*"):
        if path.is_file() and "__pycache__" not in path.parts:
            rel = path.relative_to(base).as_posix()
            if rel not in moved_inside:
                view[rel] = path
    for rel, target in relocated.items():
        if rel in view:
            raise ValueError("Relocated member collides with a package file: " + rel)
        view[rel] = root / target
    return view


def build_release_view(paper: str, destination: Path, root: Path = REPOSITORY) -> Path:
    """Copy the released layout of a paper into destination/<released directory name>."""
    migration = load(root)
    name = PurePosixPath(migration["packages"][paper]["released_path"]).name
    target = Path(destination) / name
    for rel, source in package_view(paper, root, migration).items():
        out = target / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, out)
    return target
