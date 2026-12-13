#!/usr/bin/env python3
"""Replay the nine delivered exact Certo certificates without changing them."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent / "certo"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certo", default=shutil.which("certo"))
    args = parser.parse_args()
    if not args.certo:
        raise SystemExit("Pass --certo /path/to/certo for an installed compatible Certo CLI.")
    saved = json.loads((ROOT / "CERTO-RECEIPT.json").read_text())
    results = []
    for entry in saved["certificates"]:
        name = entry["name"]
        spec = ROOT / "specs" / (name + ".py")
        certificate = ROOT / "proofs" / (name + ".json")
        assert hashlib.sha256(spec.read_bytes()).hexdigest() == entry["spec_sha256"]
        assert hashlib.sha256(certificate.read_bytes()).hexdigest() == entry["certificate_sha256"]
        result = subprocess.run([args.certo, "verify", "--oneline", "--spec", str(spec), str(certificate)], capture_output=True, text=True, timeout=60)
        assert result.returncode == 0 and result.stdout.startswith("valid\tcomplete"), name + ": " + result.stdout + result.stderr
        results.append({"name": name, "status": "PASS", "result": result.stdout.strip().split("\t")[:4]})
    assert len(results) == 9
    print(json.dumps({"status": "PASS", "certificates": results}, indent=2))

if __name__ == "__main__":
    main()
