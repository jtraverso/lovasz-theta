"""Verify exact preservation of the 606 previously frozen named endpoints."""
from __future__ import annotations
import argparse, collections, hashlib, json
from pathlib import Path
from final_gate_state import require_fresh_final_gate

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "audit/baseline/FINAL-ENDPOINTS-606.json"
BASELINE_SHA256 = "9328fa5c6a2bc44cb0cb33fdaf84f10c02a76b919682fb8910b7abc2314fc462"

def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(write=True):
    require_fresh_final_gate()
    if digest(BASELINE) != BASELINE_SHA256: raise ValueError("historical 606-endpoint baseline changed")
    before = json.loads(BASELINE.read_text())
    current_path = ROOT / "audit/FINAL-ENDPOINTS.json"
    after = json.loads(current_path.read_text())
    old = {row["name"]: row for row in before}; new = {row["name"]: row for row in after}
    if len(before) != 606 or len(old) != 606: raise ValueError("baseline is not exactly 606 distinct endpoints")
    if len(new) != len(after): raise ValueError("duplicate current endpoint names")
    differences = []
    for name, row in old.items():
        if name not in new:
            differences.append({"name": name, "field": "missing"}); continue
        for field in ["type", "kind"]:
            if row[field] != new[name][field]: differences.append({"name": name, "field": field})
        if set(row["axioms"]) != set(new[name]["axioms"]):
            differences.append({"name": name, "field": "axioms"})
    if differences: raise ValueError(json.dumps({"changed_or_missing": differences}))
    added = [row for row in after if row["name"] not in old]
    result = {"status": "PASS", "baseline_endpoints": 606, "preserved_endpoints": 606,
              "current_endpoints": len(after), "added_endpoints": len(added),
              "added_kinds": dict(collections.Counter(r["kind"] for r in added)),
              "added_names": [r["name"] for r in added],
              "compared_fields": ["type", "kind", "axiom_set"], "differences": [],
              "baseline_sha256": BASELINE_SHA256, "current_endpoints_sha256": digest(current_path),
              "final_gate_sha256": digest(ROOT / "audit/FINAL-FREEZE-RECEIPT.json"),
              "verifier_sha256": digest(Path(__file__))}
    path = ROOT / "audit/OPTIMIZATION-COMPATIBILITY.json"
    if write: path.write_text(json.dumps(result, indent=2) + "\n")
    elif json.loads(path.read_text()) != result: raise ValueError("compatibility receipt is stale")
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        r = verify(write=not args.check)
        print(json.dumps({k: r[k] for k in ["status", "preserved_endpoints", "current_endpoints", "added_endpoints"]}))
    except (Exception, SystemExit) as exc:
        if not args.check:
            (ROOT / "audit/OPTIMIZATION-COMPATIBILITY.json").write_text(json.dumps({"status": "PENDING", "error": str(exc)[:5000]}, indent=2) + "\n")
        raise
