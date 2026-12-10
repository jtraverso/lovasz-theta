#!/usr/bin/env python3
"""Check the delivered review package without modifying its files.

Verifies frozen bytes and declaration manifests, bilingual mathematical
parity, equation identifiers, document links, and the distributed checksum
manifest. This is not a Lean compilation or a proof of the graph reductions.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[1]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def math_nodes(path):
    data = json.loads(subprocess.run([
        "pandoc", "--from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart", "--to=json"],
        input=path.read_text(), text=True, capture_output=True, check=True).stdout)
    result = []
    def walk(value):
        if isinstance(value, dict):
            if value.get("t") == "Math":
                result.append(value["c"][1])
            for item in value.values():
                walk(item)
        elif isinstance(value, list):
            for item in value:
                walk(item)
    walk(data)
    return result

def checksums(path, base):
    count = 0
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        expected, name = line.split(None, 1)
        name = name.lstrip(" *")
        actual = base / name
        assert actual.is_file(), "Missing checksum entry: " + name
        assert digest(actual) == expected, "Checksum mismatch: " + name
        count += 1
    return count

def main():
    checks = {}
    doi = "10.5281/zenodo.25058093"
    reservation = json.loads((ROOT / "02_validation/ZENODO-DOI-RESERVATION.json").read_text())
    assert reservation["status"] == "PASS" and reservation["doi"] == doi
    assert reservation["version"] == "1.0"
    assert doi in (ROOT / "CITATION.cff").read_text()
    checks["official_doi_reserved"] = doi
    checks["zenodo_registration_claimed"] = reservation["registered"]
    source = ROOT / "05_formalization/source"
    freeze = json.loads((source / "SOURCE-MANIFEST.json").read_text())
    for item in freeze["files"]:
        path = source / item["path"]
        assert digest(path) == item["sha256"], "Source changed: " + item["path"]
        assert path.stat().st_size == item["bytes"]
    inherited = freeze["inherited_mathematical_sources"]
    assert len(inherited) == 11
    for item in inherited:
        assert item["identical"] and digest(source / item["source"]) == item["sha256"]
    checks["unchanged_inherited_mathematical_sources"] = len(inherited)
    checks["manifested_reproducible_sources"] = len(freeze["files"])
    archive = ROOT / "05_formalization/psd-iv-formal-preprint-1.0.zip"
    provenance = json.loads((ROOT / "04_integrity/PROVENANCE.json").read_text())
    assert digest(archive) == provenance["current_formal_archive_sha256"]
    with zipfile.ZipFile(archive) as zipped:
        assert zipped.testzip() is None
        zipped_paths = set()
        for entry in zipped.infolist():
            if entry.is_dir():
                continue
            relative = Path(entry.filename).relative_to("psd-iv-formal-preprint-1.0")
            assert zipped.read(entry) == (source / relative).read_bytes(), "ZIP/source mismatch"
            zipped_paths.add(relative.as_posix())
        delivered_paths = {p.relative_to(source).as_posix() for p in source.rglob("*") if p.is_file()}
        assert zipped_paths == delivered_paths, "Formal archive membership mismatch"
        checks["formal_archive_entries"] = len(zipped.infolist())
    manifest = json.loads((source / "declaration-manifest.json").read_text())
    entries = manifest.get("declarations", manifest.get("entries"))
    assert entries is not None
    assert manifest["status"] == "PASS"
    assert len(entries) == 259
    assert sum(item["kind"] == "theorem" for item in entries) == 195
    axioms = sorted(set(a for item in entries for a in item["axioms"]))
    assert axioms == ["Classical.choice", "Quot.sound", "propext"]
    checks["audited_declarations"] = len(entries)
    checks["theorem_declarations"] = 195
    checks["axiom_union"] = axioms
    build = json.loads((source / "build-receipt.json").read_text())
    assert build["status"] == "PASS"
    assert build["all_project_modules_compiled_from_source"]
    assert build["project_artifact_cache_present_before_rebuild"] is False
    assert build["audited_declarations"] == len(entries)
    assert build["kind_counts"]["theorem"] == 195
    assert build["axiom_union"] == axioms
    for name, item in build["artifact_hashes"].items():
        assert digest(source / name) == item["sha256"], "Build evidence changed: " + name
    by_declaration = json.loads((source / "logs/axioms-by-declaration.json").read_text())
    for entry in entries:
        assert sorted(by_declaration[entry["name"]]) == sorted(entry["axioms"])
    checks["recorded_fresh_lean_build"] = build["status"]
    certo = ROOT / "03_reproducibility/certo"
    certificate_receipt = json.loads((certo / "CERTO-RECEIPT.json").read_text())
    assert certificate_receipt["status"] == "PASS"
    for entry in certificate_receipt["certificates"]:
        name = entry["name"]
        assert entry["status"] == "PASS" and entry["verify_exit_code"] == 0
        assert entry["verify"].startswith("valid\tcomplete")
        assert digest(certo / "specs" / (name + ".py")) == entry["spec_sha256"]
        assert digest(certo / "proofs" / (name + ".json")) == entry["certificate_sha256"]
    assert len(certificate_receipt["certificates"]) == 9
    checks["recorded_verified_certo_certificates"] = 9
    exports = json.loads((certo / "lean-export/EXPORT-RECEIPT.json").read_text())
    assert len(exports) == 3
    for item, name in zip(exports, ["HouseWeightedSos.lean", "C5FourEdge.lean", "C5FullSupport.lean"]):
        assert item["exit_code"] == 0
        assert digest(certo / "lean-export" / name) == item["output_sha256"]
        assert (certo / "lean-export" / name).read_bytes() == (source / "lean" / name).read_bytes()
    checks["certo_exports_identical_to_compiled_sources"] = 3
    for directory, stem in [("01_manuscript", "paper-iv-preprint-1.0"), ("05_formalization", "companion")]:
        en = ROOT / directory / (stem + "-en.md")
        es = ROOT / directory / (stem + "-es.md")
        men, mes = math_nodes(en), math_nodes(es)
        assert men == mes, "Bilingual mathematical mismatch: " + stem
        ten = re.findall(r"\\tag\{([^}]+)\}", en.read_text())
        tes = re.findall(r"\\tag\{([^}]+)\}", es.read_text())
        assert ten == tes and len(ten) == len(set(ten))
        checks[stem + "_identical_math_expressions"] = len(men)
        checks[stem + "_equation_tags"] = len(ten)
        for md in (en, es):
            text = md.read_text()
            assert doi in text, "Missing reserved publication DOI: " + md.name
            assert "github.com/jtraverso/lovasz-theta" in text
            assert not re.search(r"Preprint 1\.0[^\n]*(?:Private review|Revisi[oó]n privada)", text)
            assert not re.search(r"TODO|FIXME|PLACEHOLDER|TBD", text)
            assert "Juan Pablo Traverso Gianini" in text
            assert not re.search(r"https?://[^\s)\]>]*combinatorics-graph-theory-papers", text)
            assert not re.search(r"Conjecture [AB]\b|Conjetura [AB]\b|\\boxed\{", text)
            for suffix in (".pdf", ".tex"):
                assert md.with_suffix(suffix).is_file(), "Missing document format"
            layout = json.loads((ROOT / "02_validation/layout" / (md.stem + "-receipt.json")).read_text())
            assert layout["status"] == "PASS" and not layout["tex_issues"]
            assert digest(md) == layout["source_sha256"]
            assert digest(md.with_suffix(".tex")) == layout["tex_sha256"]
            assert digest(md.with_suffix(".pdf")) == layout["pdf_sha256"]
            for link in re.findall(r"\]\(([^)]+)\)", text):
                if re.match(r"(?:https?://|mailto:|#)", link):
                    continue
                assert (md.parent / link.split("#")[0]).exists(), "Broken relative link: " + link
    house = json.loads((ROOT / "02_validation/house-exact-verification.json").read_text())
    assert house["status"] == "PASS" and all(house["checks"].values())
    checks["exact_house_checks"] = len(house["checks"])
    current_manifest = ROOT / "04_integrity/SHA256SUMS.txt"
    if current_manifest.exists():
        checks["distributed_checksums"] = checksums(current_manifest, ROOT)
    else:
        checks["distributed_checksums"] = "not yet generated"
    print(json.dumps({"status": "PASS", "scope": "Artifact integrity and bilingual parity; no Lean recompilation", "checks": checks}, indent=2))

if __name__ == "__main__":
    main()
