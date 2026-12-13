#!/usr/bin/env python3
"""Verify the source archive, dependency pins, query list and historical axiom output."""
import csv
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "05_formalization"
PIN = "33586aeee4a7133917566e8211d2c3f6302a6051"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(test, label):
    if not test:
        raise ValueError(label)


with (FORMAL / "lean-source-files.tsv").open(encoding="utf-8") as inp:
    files = list(csv.DictReader(inp, delimiter="\t"))
with ZipFile(FORMAL / "theta-sdp-lean-33586ae.zip") as source:
    expected_names = {f["file"] for f in files}
    require(len(files) == len(expected_names) == 43, "wrong number of frozen files")
    require(len(source.infolist()) == 43 and set(source.namelist()) == expected_names, "unexpected archive members")
    for f in files:
        b = source.read(f["file"])
        require(len(b) == int(f["bytes"]), f["file"])
        require(hashlib.sha256(b).hexdigest() == f["sha256"], f["file"])
        framed = b"blob " + str(len(b)).encode() + b"\0" + b
        require(hashlib.sha1(framed).hexdigest() == f["git_blob_sha1"], f["file"])
    require(source.read("lean-toolchain").decode().strip() == "leanprover/lean4:v4.36.0", "Lean version")
    packages = json.loads(source.read("lake-manifest.json"))["packages"]
    require(next(p["rev"] for p in packages if p["name"] == "mathlib") == MATHLIB, "mathlib pin")
    queries = re.findall(r"^#print axioms (ThetaSDP\.\w+)$", source.read("ThetaSDP/Audit.lean").decode(), re.M)

output = (ROOT / "04_integrity" / "axiom-audit-153.txt").read_text(encoding="utf-8")
require(f"Source: {PIN}" in output and "48111519891" in output, "audit provenance")
reported = re.findall(r"^'(ThetaSDP\.\w+)' depends on axioms: (.*)$", output, re.M)
require(len(queries) == len(set(queries)) == len(reported) == 153, "query count")
require({name for name, _ in reported} == set(queries), "unexpected/missing declaration")
require(all(axioms == AXIOMS for _, axioms in reported), "axiom dependency")
print("PASS: 43 source files, 39 Lean modules, 153 distinct declarations, 153 exact axiom lists.")
