"""Resolve repository paths written before the 2026-12-13 restructuring.

publication/PATH_MIGRATION_2026-12-13.json maps the old paths
(preprints/THETA-SDP, ..., distributions/) to the current layout.  Every
package directory moved whole, so the frozen verifiers inside the packages
work in place; this table is needed only where an old repository-root path is
recorded, such as the frozen Paper IV archive-parts manifest.

Python 3.9+ standard library only.
"""
from __future__ import annotations

import json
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
