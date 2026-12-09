#!/usr/bin/env python3
"""Check the edition manifest and interpret its recorded test results (standard library)."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from fractions import Fraction
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "04_integrity/manifest_sha256.txt"

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify_inventory(manifest, target):
    names = set()
    for line in manifest.read_text().splitlines():
        checksum, name = line.split("  ", 1)
        if name in names or Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError(name)
        names.add(name)
        if digest(target / name) != checksum:
            raise ValueError(f"SHA-256 mismatch: {name}")
    return names

def main():
    files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
             if p.is_file() and p != MANIFEST and "__pycache__" not in p.parts}
    if verify_inventory(MANIFEST, ROOT) != files:
        raise ValueError("Incomplete edition manifest")
    i = ROOT / "04_integrity"
    v = ROOT / "02_validation"
    lean = ROOT / "05_formalization/lean"
    frozen = verify_inventory(i / "FROZEN-LEAN-SHA256.txt", lean)
    if frozen != {p.relative_to(lean).as_posix() for p in lean.rglob("*") if p.is_file() and ".lake" not in p.parts}:
        raise ValueError("Lean source roster mismatch")
    recheck = Path(__file__).with_name("recheck-axioms.py")
    modules = {"TriangleScalar": 9, "PrismThreshold": 2}
    for module, size in modules.items():
        subprocess.run([sys.executable, str(recheck), str(lean / f"PaperIII/{module}.lean"),
                        str(i / f"axiom-audit-{size}.txt")], check=True)
    freeze = json.loads((i / "formal-freeze.json").read_text())
    if not freeze["checks"] or any(check["exit"] != 0 or not (i / check["output"]).is_file()
                                   for check in freeze["checks"]):
        raise ValueError("Unsuccessful frozen verification")
    expected_sizes = {**modules, "Verification": sum(modules.values())}
    for module, size in expected_sizes.items():
        export = freeze["exports"][module]
        if (export["named_declarations"] != size or export["closure_declarations"] < size
                or export["bytes"] <= 0 or not re.fullmatch("[0-9a-f]{64}", export["sha256_this_run"])):
            raise ValueError(f"Inconsistent Lean export for {module}")
    expected_certificates = {
        "certo": {"endpoint-proof", "endpoint", "objective", "value", "determinant"},
        "certo-prisms": {"count_family", "count_gap", "total_prism", "angular_budget",
                         "distinct_rows", "angular_chain"},
    }
    for folder, expected in expected_certificates.items():
        records = {p.name.removesuffix(".verify.json"): p
                   for p in (ROOT / "03_reproducibility" / folder).glob("*.verify.json")}
        if set(records) != expected or any(json.loads(p.read_text())["ok"] is not True
                                           for p in records.values()):
            raise ValueError(f"CERTO replay evidence failed for {folder}")
    document_checks = json.loads((v / "document-checks.json").read_text())
    pdfs = document_checks["documents"]
    documents = {f"{base}-{lang}" for lang in ("en", "es")
                 for base in ("01_manuscript/paper-iii", "05_formalization/companion")}
    if document_checks["status"] != "PASS" or set(pdfs) != documents:
        raise ValueError("Expected checks for two manuscripts and two companions")
    companion_revisions = set()
    for name, record in pdfs.items():
        for ext in ("md", "tex", "pdf"):
            if digest(ROOT / (name+"."+ext)) != record["file_sha256"][ext]:
                raise ValueError("Typesetting evidence no longer matches "+name)
        if record["format"] != "A4" or record["pages"] < 1:
            raise ValueError(f"Invalid page evidence for {name}")
        urls = record["reader_urls"]
        if len(urls) != len(set(urls)) or len(urls) != record["distinct_link_destinations"]:
            raise ValueError(f"Reader URL inventory mismatch in {name}")
        for url in urls:
            parsed = urlsplit(url)
            if (not ((parsed.scheme == "https" and parsed.hostname) or (parsed.scheme == "mailto" and parsed.path))
                    or "combinatorics-graph-theory-papers" in url.lower()):
                raise ValueError(f"Local or private reading destination in {name}: {url}")
        lang = name[-2:]
        if name.startswith("01_manuscript/"):
            absolute = record["companion_links"]["absolute"]
            revision = re.fullmatch(
                r"https://github\.com/jtraverso/lovasz-theta/blob/([0-9a-f]{40})/"
                rf"preprints/PSD-QUADRATIC-III/05_formalization/companion-{lang}\.pdf", absolute)
            if not revision or absolute not in urls or set(record["companion_links"]) != {"absolute"}:
                raise ValueError(f"Invalid frozen companion PDF for {name}")
            companion_revisions.add(revision[1])
            if record["table_page"] < 1 or set(record["figures"]) != {"Figure 1", "Figure 2"}:
                raise ValueError(f"Missing table or figures in {name}")
        else:
            tag_prefix = "https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/"
            tagged_files = {url[len(tag_prefix):] for url in urls if url.startswith(tag_prefix)}
            if (tagged_files != set(record["tagged_edition_files"]) or not tagged_files <= files
                    or f"01_manuscript/paper-iii-{lang}.pdf" not in tagged_files):
                raise ValueError(f"Tagged manuscript or evidence absent for {name}")
    if len(companion_revisions) != 1:
        raise ValueError("Companion links point to different frozen revisions")
    # The Git bundle header names the actual prepared refs; the edition
    # manifest authenticates its bytes. This check needs no hosted tag or Git.
    with (i / "companion-source.bundle").open("rb") as bundle:
        if bundle.readline().strip() not in {b"# v2 git bundle", b"# v3 git bundle"}:
            raise ValueError("Unrecognized companion Git bundle")
        advertised = set()
        for line in bundle:
            if not line.strip():
                break
            match = re.fullmatch(rb"([0-9a-f]{40}) refs/[^\s]+\n", line)
            if match:
                advertised.add(match[1].decode())
    if not companion_revisions <= advertised:
        raise ValueError("Frozen PDF revision is absent from the companion bundle")
    math = json.loads((v / "math-checks.json").read_text())
    gap = math["prism_gap"]
    expected_gap = {"source_gap": "172/2925", "local_loss_cutoff": "5/43",
                    "open_endpoint_for_source_deficiency": "1/17",
                    "relative_gap_per_unit_source_deficiency": "5/172",
                    "relative_gap": "1/585", "open_endpoint_for_relative_gap": "5/2924",
                    "angular_score_upper": "8126/8127", "angular_score_slack_at_least": "1/8127"}
    if math["status"] != "PASS" or any(gap[k] != value for k, value in expected_gap.items()):
        raise ValueError("Prism gap or angular estimate differs from the theorem")
    if (Fraction(gap["source_gap"]) * Fraction(gap["local_loss_cutoff"]) / 4 != Fraction(gap["relative_gap"])
            or Fraction(gap["angular_score_upper"]) + Fraction(gap["angular_score_slack_at_least"]) != 1):
        raise ValueError("Inconsistent exact prism certificate")
    if math["K6_witness"]["outer_product_span_dimension"] != 6:
        raise ValueError("Six-vector fixture mismatch")
    for lang in ("en","es"):
        md = (ROOT/f"01_manuscript/paper-iii-{lang}.md").read_text()
        if len(re.findall(r"\*\*(?:Theorem|Teorema) 7\.3\b",md)) != 1:
            raise ValueError("Gap theorem absent")
        if not all(value in md for value in (r"2^{\Theta(N)}", "1/585", "5/2924", "5/43", r"\frac{8126}{8127}")):
            raise ValueError("Stale mathematical statement")
    print(f"PASS: {len(files)} manifest entries, 12 reading files, 11 declarations, 11 CERTO replay records.")
if __name__ == "__main__":
    main()
