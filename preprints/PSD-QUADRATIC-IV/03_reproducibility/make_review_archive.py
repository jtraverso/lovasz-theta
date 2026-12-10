#!/usr/bin/env python3
"""Build a deterministic review archive, then verify a fresh extraction.

Run after document compilation and editorial review. The integrity manifest
is regenerated from the distributed bytes; the archive and its receipt are
written outside the source package. Requires Python and Pandoc.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TOP = "psd-quadratic-paper-iv-v1.0"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT.parent / "output")
    parser.add_argument("--certo", help="Installed Certo CLI, for an additional replay from the extracted archive")
    args = parser.parse_args()
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        raise SystemExit("The archive output must be outside the review package.")
    output.mkdir(parents=True, exist_ok=True)
    manifest = ROOT / "04_integrity/SHA256SUMS.txt"
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text("".join(sha(p) + "  " + p.relative_to(ROOT).as_posix() + "\n" for p in files if p != manifest))
    files = sorted(p for p in ROOT.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    verifier = ROOT / "03_reproducibility/verify_package.py"
    original = json.loads(subprocess.run([sys.executable, str(verifier)], capture_output=True, text=True, check=True).stdout)
    archive = output / (TOP + ".zip")
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zipped:
        for path in files:
            info = zipfile.ZipInfo(TOP + "/" + path.relative_to(ROOT).as_posix(), date_time=(2026, 12, 10, 3, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            zipped.writestr(info, path.read_bytes())
    with tempfile.TemporaryDirectory(prefix="paper-iv-extract-") as directory:
        with zipfile.ZipFile(archive) as zipped:
            assert zipped.testzip() is None
            assert len(zipped.infolist()) == len(files)
            zipped.extractall(directory)
        extracted = Path(directory) / TOP
        for path in files:
            assert path.read_bytes() == (extracted / path.relative_to(ROOT)).read_bytes()
        extracted_result = json.loads(subprocess.run([sys.executable, str(extracted / "03_reproducibility/verify_package.py")], capture_output=True, text=True, check=True).stdout)
        assert original == extracted_result
        certo_replay = None
        if args.certo:
            certo_replay = json.loads(subprocess.run([
                sys.executable, str(extracted / "03_reproducibility/verify_certo.py"),
                "--certo", str(Path(args.certo).resolve())],
                capture_output=True, text=True, check=True).stdout)
            assert certo_replay["status"] == "PASS"
    formal = json.loads((ROOT / "05_formalization/source/build-receipt.json").read_text())
    receipt = {
        "status": "PASS", "date": "2026-12-10", "archive": archive.name,
        "edition": "Preprint 1.0", "private_review_only": False,
        "release_candidate_verified": True,
        "doi": "10.5281/zenodo.25058093",
        "doi_reserved": True,
        "publication_status": "See the separate publication receipt for repository release and Zenodo deposit status.",
        "bytes": archive.stat().st_size, "sha256": sha(archive),
        "entries": len(files), "checksummed_files": len(files) - 1,
        "zip_crc": "PASS", "fresh_extraction_byte_comparison": "PASS",
        "verification_on_original_and_extracted_copy": original,
        "verification_scope": "Package integrity and bilingual parity; Lean compilation is recorded in the separate formal build receipt",
        "lean_recompiled_during_archive_check": False,
        "recorded_fresh_lean_build": {
            "status": formal["status"], "all_project_modules_compiled_from_source": formal["all_project_modules_compiled_from_source"],
            "declarations": formal["audited_declarations"], "theorems": formal["kind_counts"]["theorem"],
            "axiom_union": formal["axiom_union"],
            "receipt_sha256": sha(ROOT / "05_formalization/source/build-receipt.json"),
        },
        "certo_replay_on_extracted_copy": certo_replay,
        "independent_external_kernel_replay": False,
        "documents": {str(p.relative_to(ROOT)): sha(p) for p in files if p.suffix == ".pdf" and "figures" not in p.parts},
    }
    (output / "paper-iv-preprint-1.0-distribution.json").write_text(json.dumps(receipt, indent=2) + "\n")
    (output / (archive.name + ".sha256")).write_text(receipt["sha256"] + "  " + archive.name + "\n")
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
