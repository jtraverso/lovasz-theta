"""Create the immutable source inventory after every final gate is PASS.

This records a private source freeze. It does not modify a published tag,
create a release, or publish a DOI record.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import zipfile
from final_gate_state import require_fresh_final_gate, require_fresh_regularization

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
receipt_path = AUDIT / "FINAL-FREEZE-RECEIPT.json"
receipt = require_fresh_final_gate()
assert receipt["status"] == "PASS"
provenance = json.loads((AUDIT / "FINAL-SOURCE-PROVENANCE.json").read_text())
for row in provenance:
    assert hashlib.sha256((ROOT / row["source"]).read_bytes()).hexdigest() == row["source_sha256"], row["module"]
assert "## Current gate: PASS" in (ROOT / "CHECKPOINT.md").read_text()
corrections = require_fresh_regularization()
assert corrections["status"] == "FORMAL CLOSURE PASS; PRIVATE REGULARIZATION EDITION"
bilingual = json.loads((ROOT / "regularization/BILINGUAL-COMPARISON.json").read_text())
assert bilingual["status"] == "PASS"
for row in bilingual["files"].values():
    assert hashlib.sha256((ROOT / row["path"]).read_bytes()).hexdigest() == row["sha256"]
checkpoint_receipt = json.loads((AUDIT / "CHECKPOINT-CLOSURE-RECEIPT.json").read_text())
assert checkpoint_receipt["status"] == "PASS"
assert checkpoint_receipt["gate_receipt_sha256"] == hashlib.sha256(receipt_path.read_bytes()).hexdigest()
assert checkpoint_receipt["checkpoint_sha256"] == hashlib.sha256((ROOT / "CHECKPOINT.md").read_bytes()).hexdigest()
assert checkpoint_receipt["runtime_sha256"] == hashlib.sha256((ROOT / "RUNTIME.md").read_bytes()).hexdigest()
subprocess.run([sys.executable, str(AUDIT / "prepare_private_snapshot.py")], check=True)
files = json.loads((ROOT / "private-snapshot.json").read_text())
# These inventories describe the current snapshot and cannot contain themselves.
for name in ["WORKING-SNAPSHOT-MANIFEST.json", "FREEZE-MANIFEST.json"]:
    files.pop(name, None)
for row in provenance:
    assert row["source"] in files, row["source"]
manifest = {
    "status": "PASS — PRIVATE COMPLETE FORMALIZATION FREEZE",
    "edition": "Paper IV, bilingual formalization closure, 2026-12-11",
    "scope": "All proved statements and computational clauses of the regularized edition",
    "repository": "jtraverso/combinatorics-graph-theory-papers",
    "branch": "repair/paper-iv-complete-lean-20261210",
    "commit_binding": "The immutable Git commit containing this manifest identifies this freeze",
    "public_baseline_commit": "7ae469a93a9990c6697fcb7516320654beb049ec",
    "final_gate_receipt_sha256": hashlib.sha256(receipt_path.read_bytes()).hexdigest(),
    "historical_endpoints": 200,
    "additional_unique_endpoints": receipt["additional_unique_endpoints"],
    "unique_endpoints": receipt["unique_endpoints"],
    "strict_local_modules": receipt["local_modules"],
    "permitted_axioms": receipt["permitted_axioms"],
    "status_priority": "The final receipt and CHECKPOINT.md supersede preserved historical WIP snapshots",
    "files": {name: {"bytes": len(content.encode()), "sha256": hashlib.sha256(content.encode()).hexdigest()}
        for name, content in sorted(files.items())},
}
manifest_text = json.dumps(manifest, indent=2, ensure_ascii=False) + "\n"
(ROOT / "FREEZE-MANIFEST.json").write_text(manifest_text)
files["FREEZE-MANIFEST.json"] = manifest_text
working = {"status": "SUPERSEDED BY FREEZE-MANIFEST.json; COMPLETE FORMALIZATION PASS",
    "freeze_manifest_sha256": hashlib.sha256(manifest_text.encode()).hexdigest(),
    "scope": "Original historical audits are preserved; current source freeze is authoritative"}
files["WORKING-SNAPSHOT-MANIFEST.json"] = json.dumps(working, indent=2) + "\n"
(ROOT / "private-snapshot.json").write_text(json.dumps(files, ensure_ascii=False))

# Keep both upload representations synchronized with the verified dictionary.
parts = ROOT / "snapshot-parts"
parts.mkdir(exist_ok=True)
for old_part in parts.glob("*.json"):
    old_part.unlink()
chunk, chunk_size, part_count = {}, 0, 0
for name, content in files.items():
    if chunk and chunk_size + len(content) > 55000:
        (parts / f"{part_count}.json").write_text(json.dumps(chunk, ensure_ascii=False))
        part_count += 1
        chunk, chunk_size = {}, 0
    chunk[name] = content
    chunk_size += len(content)
if chunk:
    (parts / f"{part_count}.json").write_text(json.dumps(chunk, ensure_ascii=False))
    part_count += 1
(ROOT / "snapshot-info.json").write_text(json.dumps({"status": "PASS",
    "files": len(files), "parts": part_count,
    "bytes": sum(len(content.encode()) for content in files.values())}) + "\n")

archive = ROOT.parent / "paper-iv-complete-formalization-20261211.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as output:
    for name, content in sorted(files.items()):
        entry = zipfile.ZipInfo("formal-closure-20261210/" + name, date_time=(2026, 12, 11, 0, 0, 0))
        entry.compress_type = zipfile.ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        output.writestr(entry, content.encode())
archive_sha = hashlib.sha256(archive.read_bytes()).hexdigest()
info = {"status": "PASS", "files": len(files), "archive": str(archive),
    "archive_bytes": archive.stat().st_size, "archive_sha256": archive_sha,
    "freeze_manifest_sha256": hashlib.sha256(manifest_text.encode()).hexdigest()}
(ROOT.parent / "paper-iv-complete-formalization-20261211-receipt.json").write_text(json.dumps(info, indent=2) + "\n")
print(json.dumps(info))
