"""Verify current kernel receipts, endpoint axioms, and complete local provenance.

Run only after `build_selected.py --jobs 1 PaperIVFinalAudit` succeeds. This
verifier never substitutes for Lean compilation. It rejects missing, stale,
incomplete, or dependency-unbound receipts and checks every named endpoint.
"""
import hashlib
import json
import re
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

from build_selected import graph, obj, src
from final_gate_state import CONFIGURATION, configuration_errors

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def code_only(text):
    """Remove nested comments and string literals before the source-token check."""
    output, index, depth = [], 0, 0
    while index < len(text):
        if depth:
            if text.startswith("/-", index):
                depth += 1
                index += 2
            elif text.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                output.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif text.startswith("/-", index):
            depth = 1
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text[index] == '"':
            index += 1
            while index < len(text):
                if text[index] == "\\":
                    index += 2
                elif text[index] == '"':
                    index += 1
                    break
                else:
                    output.append("\n" if text[index] == "\n" else " ")
                    index += 1
        else:
            output.append(text[index])
            index += 1
    return "".join(output)


inventory = json.loads((AUDIT / "final-endpoint-inventory.json").read_text())
closure = graph(["PaperIVFinalAudit"])
errors, modules = [], []
for module, dependencies in closure.items():
    receipt_path = ROOT / "logs" / (module.replace(".", "-") + "-strict-direct-receipt.json")
    receipt = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
    actual_dependencies = {name: digest(obj(name)) for name in dependencies}
    conditions = {
        "successful_compilation": receipt.get("status") == "PASS" and receipt.get("exit_code") == 0,
        "source_identity": receipt.get("source_sha256") == digest(src(module)),
        "object_identity": obj(module).is_file() and receipt.get("olean_sha256") == digest(obj(module)),
        "source_stable": receipt.get("source_unchanged_during_check") is True,
        "dependencies_stable": receipt.get("local_dependencies_unchanged_during_check") is True,
        "dependencies_bound": receipt.get("local_dependency_olean_sha256") == actual_dependencies,
    }
    for condition, passed in conditions.items():
        if not passed:
            errors.append({"module": module, "failed_condition": condition})
    code = code_only(src(module).read_text())
    for token in re.finditer(r"\b(?:sorry|admit|axiom)\b", code):
        errors.append({"module": module, "forbidden_token": token.group(),
            "line": code.count("\n", 0, token.start()) + 1})
    if re.search(r"set_option\s+(?:debug\.skipKernelTC|debug\.skipBorrowCheck)\s+true", code):
        errors.append({"module": module, "failed_condition": "kernel_check_bypass"})
    log = ROOT / receipt.get("log", "missing.log")
    if not log.is_file():
        errors.append({"module": module, "failed_condition": "compiler_log_exists"})
    modules.append({"module": module, "source": str(src(module).relative_to(ROOT)),
        "source_sha256": digest(src(module)), "olean_sha256": digest(obj(module)),
        "dependencies": actual_dependencies, "receipt": str(receipt_path.relative_to(ROOT)),
        "receipt_sha256": digest(receipt_path), "compiler_log_sha256": digest(log)})

# The aggregate audit is generated from the current explicit root lists.
for row in inventory["roots"]:
    if digest(ROOT / "lean" / f'{row["module"]}.lean') != row["source_sha256"]:
        errors.append({"root": row["module"], "failed_condition": "audit_list_identity"})
log_path = ROOT / "logs/PaperIVFinalAudit-strict-direct.log"
log = log_path.read_text() if log_path.is_file() else ""
endpoints = [json.loads(line.removeprefix("IV_ENDPOINT_AUDIT_PASS "))
    for line in log.splitlines() if line.startswith("IV_ENDPOINT_AUDIT_PASS ")]
expected = [row["name"] for row in inventory["endpoints"]]
if [row["name"] for row in endpoints] != expected:
    errors.append({"failed_condition": "exact_ordered_endpoint_inventory",
        "expected": len(expected), "observed": len(endpoints)})
for endpoint in endpoints:
    if not set(endpoint["axioms"]).issubset(PERMITTED):
        errors.append({"endpoint": endpoint["name"], "unexpected_axioms": endpoint["axioms"]})
if inventory["historical_count"] != 200 or len(set(inventory["historical_endpoints"])) != 200:
    errors.append({"failed_condition": "historical_200_preserved"})
historical = json.loads((AUDIT / "CONTINUATION-ENDPOINTS.json").read_text())
if {row["name"] for row in historical} != set(inventory["historical_endpoints"]):
    errors.append({"failed_condition": "historical_endpoint_identity"})

errors.extend(configuration_errors())
configuration_files = CONFIGURATION
configuration = {name: digest(ROOT / name) for name in configuration_files}
summary = {"status": "PASS" if not errors else "PENDING",
    "generated_utc": datetime.now(timezone.utc).isoformat(),
    "scope": "Explicit final manuscript endpoints and every local import in their dependency closure",
    "historical_endpoints": 200, "additional_unique_endpoints": inventory["additional_unique_count"],
    "unique_endpoints": len(endpoints), "endpoint_kinds": dict(Counter(row["kind"] for row in endpoints)),
    "local_modules": len(modules), "permitted_axioms": sorted(PERMITTED),
    "unexpected_axioms": [], "configuration": configuration, "errors": errors,
    "final_audit_source_sha256": digest(ROOT / "lean/PaperIVFinalAudit.lean"),
    "final_audit_log_sha256": digest(log_path),
    "endpoint_inventory_sha256": digest(AUDIT / "final-endpoint-inventory.json"),
    "historical_endpoint_snapshot_sha256": digest(AUDIT / "CONTINUATION-ENDPOINTS.json"),
    "reproduction": "python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit; python3 audit/verify_final_freeze.py"}
if errors:
    # A failed rerun must never leave an earlier PASS as the active receipt.
    (AUDIT / "FINAL-FREEZE-RECEIPT.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"status": "PENDING", "failures": len(errors), "first_failures": errors[:20]}))
    sys.exit(1)

(AUDIT / "FINAL-SOURCE-PROVENANCE.json").write_text(json.dumps(modules, indent=2) + "\n")
(AUDIT / "FINAL-ENDPOINTS.json").write_text(json.dumps(endpoints, indent=2) + "\n")
summary["provenance_sha256"] = digest(AUDIT / "FINAL-SOURCE-PROVENANCE.json")
summary["endpoints_sha256"] = digest(AUDIT / "FINAL-ENDPOINTS.json")
(AUDIT / "FINAL-FREEZE-RECEIPT.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps({key: summary[key] for key in ["status", "historical_endpoints", "additional_unique_endpoints",
    "unique_endpoints", "endpoint_kinds", "local_modules", "permitted_axioms"]}))
