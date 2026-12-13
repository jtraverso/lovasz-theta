#!/usr/bin/env python3
"""Run the frozen release verifier of each paper on its exact released layout.

For every paper the released file set is reassembled in a temporary directory
(scripts/series_paths.py, publication/PATH_MIGRATION_2026-12-13.json) and the
paper's own, unchanged verifier is run there:

  Paper I    03_reproducibility/verify_release.py
  Paper II   03_reproducibility/verify_release.py
  Paper III  03_reproducibility/verify_release.py
  Paper IV   03_reproducibility/verify_package.py   (needs pandoc)

In a Git checkout it also checks that the package trees of Papers I-III equal
the published trees recorded in PUBLICATION_INDEX.json.  Paper IV needs its
formal archive, reassembled first by
    python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .
No Lean build is run.  Usage: python3 scripts/verify_series.py [--paper I|II|III|IV ...]
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import series_paths  # noqa: E402

ROOT = series_paths.REPOSITORY
VERIFIERS = {
    "I": "03_reproducibility/verify_release.py",
    "II": "03_reproducibility/verify_release.py",
    "III": "03_reproducibility/verify_release.py",
    "IV": "03_reproducibility/verify_package.py",
}


def git_tree(path):
    try:
        return subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD:" + path],
                              capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--paper", action="append", choices=sorted(VERIFIERS))
    papers = parser.parse_args().paper or list(VERIFIERS)
    migration = series_paths.load(ROOT)
    index = json.loads((ROOT / "PUBLICATION_INDEX.json").read_text(encoding="utf-8"))
    recorded = {p["label"]: p for p in index["papers"]}
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    results, failed = {}, False
    for paper in papers:
        record = migration["packages"][paper]
        row = {"path": record["path"], "released_path": record["released_path"],
               "relocated_members": len(record["relocated_members"])}
        if not record["relocated_members"]:
            tree = git_tree(record["path"])
            if tree is not None:
                row["package_tree"] = tree
                row["tree_matches_publication"] = tree == recorded[paper].get("published_tree")
                failed |= not row["tree_matches_publication"]
        with tempfile.TemporaryDirectory(prefix="series-" + paper.lower() + "-") as temporary:
            package = series_paths.build_release_view(paper, Path(temporary), ROOT)
            run = subprocess.run([sys.executable, str(package / VERIFIERS[paper])], cwd=package, env=env,
                                 capture_output=True, text=True, encoding="utf-8", errors="replace")
        row["verifier"] = VERIFIERS[paper]
        row["status"] = "PASS" if run.returncode == 0 else "FAIL"
        lines = (run.stdout + run.stderr).strip().splitlines()
        row["output_tail"] = lines[-3:]
        failed |= run.returncode != 0
        results[paper] = row
        print(f"{row['status']}  Paper {paper}: {lines[-1] if lines else ''}", file=sys.stderr)
    print(json.dumps({"status": "FAIL" if failed else "PASS", "papers": results}, indent=2, ensure_ascii=False))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
