"""Bind official endpoint audit logs to the current source/artifact snapshot."""
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
PROJECT = ROOT / "lean"
OUTPUT = PROJECT / ".lake/build/lib/lean"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module_path(module, suffix, directory):
    return directory / (module.replace(".", "/") + suffix)


inventory_path = AUDIT / "continuation-audited-build-inventory.json"
provenance_path = AUDIT / "continuation-audited-provenance.json"
inventory = json.loads(inventory_path.read_text())
provenance = json.loads(provenance_path.read_text())
by_name = {row["module"]: row for row in inventory}
failures = []
if provenance["status"] != "PASS":
    failures.append("The current union provenance inventory is not PASS")
for row in inventory:
    for key, suffix, directory in [("source_sha256", ".lean", PROJECT),
            ("olean_sha256", ".olean", OUTPUT)]:
        path = module_path(row["module"], suffix, directory)
        if not path.exists() or digest(path) != row[key]:
            failures.append(f"Artifact changed after inventory: {row['module']} {suffix}")


def closure(root):
    result = set()
    def visit(module):
        if module in result:
            return
        result.add(module)
        for dependency in by_name[module]["imports"]:
            visit(dependency)
    visit(root)
    return sorted(result)


audits, endpoints = [], []
allowed = {"propext", "Classical.choice", "Quot.sound"}
for root in provenance["roots"]:
    source = module_path(root, ".lean", PROJECT)
    artifact = module_path(root, ".olean", OUTPUT)
    log_path = ROOT / "logs" / (root.replace(".", "-") + "-strict-direct.log")
    receipt_path = ROOT / "logs" / (root.replace(".", "-") + "-strict-direct-receipt.json")
    receipt = json.loads(receipt_path.read_text())
    names = re.findall(r"^audit_endpoint (\S+)", source.read_text(), re.M)
    rows = [json.loads(line.split("IV_ENDPOINT_AUDIT_PASS ", 1)[1])
        for line in log_path.read_text().splitlines() if line.startswith("IV_ENDPOINT_AUDIT_PASS ")]
    problems = []
    if receipt["status"] != "PASS" or receipt.get("exit_code") != 0:
        problems.append("Strict compilation did not pass")
    if digest(source) != receipt.get("source_sha256") or digest(artifact) != receipt.get("olean_sha256"):
        problems.append("Strict receipt does not match source/artifact")
    if [row["name"] for row in rows] != names:
        problems.append("Actual endpoint list differs from the explicit source list")
    axiom_union = sorted({name for row in rows for name in row["axioms"]})
    if not set(axiom_union) <= allowed:
        problems.append("Unexpected transitive axiom")
    modules = closure(root)
    fingerprint = [{"module": module, "source_sha256": by_name[module]["source_sha256"],
        "olean_sha256": by_name[module]["olean_sha256"]} for module in modules]
    closure_sha = hashlib.sha256(json.dumps(fingerprint, sort_keys=True).encode()).hexdigest()
    for row in rows:
        owner = by_name[row["module"]]
        endpoints.append({"audit": root, **row, "source_sha256": owner["source_sha256"],
            "olean_sha256": owner["olean_sha256"]})
    audit = {"module": root, "status": "PASS" if not problems else "FAIL",
        "source_sha256": digest(source), "olean_sha256": digest(artifact),
        "log": str(log_path.relative_to(ROOT)), "log_sha256": digest(log_path),
        "receipt": str(receipt_path.relative_to(ROOT)), "receipt_sha256": digest(receipt_path),
        "endpoint_count": len(rows), "endpoint_names": names, "axioms": axiom_union,
        "local_import_closure_count": len(modules), "local_import_closure_sha256": closure_sha,
        "errors": problems}
    audits.append(audit)
    failures.extend(f"{root}: {problem}" for problem in problems)

endpoint_path = AUDIT / "CONTINUATION-ENDPOINTS.json"
endpoint_path.write_text(json.dumps(endpoints, indent=2, ensure_ascii=False) + "\n")
summary = {"generated_utc": datetime.now(timezone.utc).isoformat(),
    "status": "PASS" if not failures else "FAIL", "audit_count": len(audits),
    "endpoint_count": len(endpoints), "distinct_endpoints": len({row['name'] for row in endpoints}),
    "local_source_modules": len(inventory), "axioms": sorted({ax for row in endpoints for ax in row["axioms"]}),
    "provenance": str(provenance_path.relative_to(ROOT)), "provenance_sha256": digest(provenance_path),
    "inventory": str(inventory_path.relative_to(ROOT)), "inventory_sha256": digest(inventory_path),
    "endpoints": str(endpoint_path.relative_to(ROOT)), "endpoints_sha256": digest(endpoint_path),
    "source_token_findings": provenance["source_token_findings"],
    "audits": audits, "failures": failures,
    "scope": "Official transitive axiom collection and exact printed types for the named endpoints, with source/artifact provenance for their local import closure.",
    "not_asserted": ["All declarations in the project are audited", "General binary-time graph optimization is complete", "An immutable complete release has been produced"]}
(AUDIT / "CONTINUATION-ENDPOINT-RECEIPT.json").write_text(json.dumps(summary, indent=2) + "\n")
report_path = AUDIT / "CONTINUATION-SEMANTIC-AUDIT.md"
if report_path.exists():
    report = report_path.read_text()
    start_marker = "<!-- CURRENT_ENDPOINT_SNAPSHOT_START -->"
    end_marker = "<!-- CURRENT_ENDPOINT_SNAPSHOT_END -->"
    block = (start_marker + "\n\n"
        + f"Current consolidated snapshot: **{summary['status']}**, "
        + f"{summary['audit_count']} audits, {summary['distinct_endpoints']} distinct endpoints, "
        + f"{summary['local_source_modules']} local source modules. "
        + f"Source/artifact evidence: {provenance['strict_bound']} strict receipts and "
        + f"{provenance['lake_bound']} matching Lake traces. "
        + f"Generated at {summary['generated_utc']}. "
        + "The machine-readable record is `audit/CONTINUATION-ENDPOINT-RECEIPT.json`.\n\n"
        + end_marker)
    if start_marker in report:
        begin = report.index(start_marker)
        end = report.index(end_marker, begin) + len(end_marker)
        report = report[:begin] + block + report[end:]
    else:
        report = report.replace("## Current machine status\n", "## Current machine status\n\n" + block + "\n", 1)
    report_path.write_text(report)
print(json.dumps({key: summary[key] for key in ["status", "audit_count", "endpoint_count",
    "distinct_endpoints", "local_source_modules", "axioms", "failures"]}), flush=True)
raise SystemExit(1 if failures else 0)
