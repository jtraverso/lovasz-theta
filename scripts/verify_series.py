#!/usr/bin/env python3
"""Run the frozen release verifier of each paper in place.

  Paper I    preprints/PAPER_I/03_reproducibility/verify_release.py
  Paper II   preprints/PAPER_II/03_reproducibility/verify_release.py
  Paper III  preprints/PAPER_III/03_reproducibility/verify_release.py
  Paper IV   preprints/PAPER_IV/03_reproducibility/verify_package.py   (needs pandoc)

In a Git checkout it first checks that each package tree equals the tree of
its release tag recorded in publication/PATH_MIGRATION_2026-12-13.json.
Paper IV needs its formal archive, reassembled first by
    python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .
No Lean build is run.  Usage: python3 scripts/verify_series.py [--paper I|II|III|IV ...]
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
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
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    results, failed = {}, False
    for paper in papers:
        record = migration["packages"][paper]
        row = {"path": record["path"], "tag": record["tag"]}
        tree = git_tree(record["path"])
        if tree is not None:
            row["package_tree"] = tree
            row["tree_matches_release_tag"] = tree == record["package_tree"]
            failed |= not row["tree_matches_release_tag"]
        package = ROOT / record["path"]
        run = subprocess.run([sys.executable, str(package / VERIFIERS[paper])], cwd=ROOT, env=env,
                             capture_output=True, text=True, encoding="utf-8", errors="replace")
        row["verifier"] = record["path"] + "/" + VERIFIERS[paper]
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
