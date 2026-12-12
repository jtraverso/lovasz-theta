"""Bind named endpoint audits to current strict source/object receipts.

This is not a substitute for the complete import-provenance DAG or the
independent manuscript coverage review. It rejects stale audit receipts.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDITS = {
    "AlgorithmContinuationAudit": 23,
    "RationalOddSeparationAudit": 3,
    "MatchingSeparationAudit": 9,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_module(name):
    source = ROOT / "lean" / (name.replace(".", "/") + ".lean")
    obj = ROOT / "lean/.lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
    receipt = ROOT / "logs" / (name.replace(".", "-") + "-strict-direct-receipt.json")
    data = json.loads(receipt.read_text())
    assert data["status"] == "PASS", (name, "not PASS")
    assert data["source_unchanged_during_check"], (name, "unstable check")
    assert data["source_sha256"] == digest(source), (name, "source changed")
    assert data["olean_sha256"] == digest(obj), (name, "object changed")
    return {
        "module": name,
        "source_sha256": data["source_sha256"],
        "olean_sha256": data["olean_sha256"],
        "receipt": str(receipt.relative_to(ROOT)),
    }


audits = []
endpoints = []
modules = {}
for name, count in AUDITS.items():
    record = check_module(name)
    logfile = ROOT / "logs" / (name + "-strict-direct.log")
    rows = [json.loads(line.split(" ", 1)[1]) for line in logfile.read_text().splitlines()
            if line.startswith("IV_ENDPOINT_AUDIT_PASS ")]
    assert len(rows) == count, (name, "endpoint count", len(rows), count)
    assert len({row["name"] for row in rows}) == count, (name, "duplicate endpoint")
    for row in rows:
        assert set(row["axioms"]) <= ALLOWED, (row["name"], "unexpected axioms")
        modules[row["module"]] = check_module(row["module"])
    record.update(log=str(logfile.relative_to(ROOT)), log_sha256=digest(logfile),
                  endpoints=count)
    audits.append(record)
    endpoints.extend(rows)

output = {
    "status": "PASS for the listed current sources, objects and transitive endpoints",
    "scope": "Incremental algorithm correctness and operation counts; not complete binary runtime or publication freeze",
    "lean": "4.35.0-rc3",
    "mathlib": "c55e6e786f49471c72fbddbec5415808896aec1e",
    "allowed_axioms": sorted(ALLOWED),
    "audits": audits,
    "modules": sorted(modules.values(), key=lambda row: row["module"]),
    "endpoints": endpoints,
}
target = ROOT / "audit/ALGORITHM-CONTINUATION-RECEIPT.json"
target.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"status": "PASS", "modules": len(modules), "endpoints": len(endpoints)}))
