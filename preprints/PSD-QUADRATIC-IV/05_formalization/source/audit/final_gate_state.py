"""Read-only freshness checks shared by all consumers of the final PASS."""
import hashlib
import json
import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.35.0-rc3"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
CONFIGURATION = ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def configuration_errors():
    errors = [{"failed_condition": "configuration_exists", "file": name}
        for name in CONFIGURATION if not (ROOT / name).is_file()]
    if errors:
        return errors
    if (ROOT / "lean/lean-toolchain").read_text().strip() != TOOLCHAIN:
        errors.append({"failed_condition": "pinned_lean_toolchain"})
    config = tomllib.loads((ROOT / "lean/lakefile.toml").read_text())
    mathlib = [row for row in config.get("require", []) if row.get("name") == "mathlib"]
    if len(mathlib) != 1 or mathlib[0].get("rev") != MATHLIB:
        errors.append({"failed_condition": "declared_mathlib_pin"})
    if "-DwarningAsError=true" not in config.get("moreLeanArgs", []):
        errors.append({"failed_condition": "warnings_as_errors"})
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    packages = manifest.get("packages", [])
    mathlib = [row for row in packages if row.get("name") == "mathlib"]
    if len(mathlib) != 1 or mathlib[0].get("rev") != MATHLIB:
        errors.append({"failed_condition": "resolved_mathlib_pin"})
    for package in packages:
        if package.get("type") != "git" or not re.fullmatch(r"[0-9a-f]{40}", package.get("rev", "")):
            errors.append({"failed_condition": "resolved_dependency_pin", "package": package.get("name")})
    return errors


def require_fresh_final_gate():
    receipt = json.loads((ROOT / "audit/FINAL-FREEZE-RECEIPT.json").read_text())
    errors = configuration_errors()
    if receipt.get("status") != "PASS":
        errors.append({"failed_condition": "final_gate_pass"})
    anchors = {
        "provenance_sha256": "audit/FINAL-SOURCE-PROVENANCE.json",
        "endpoints_sha256": "audit/FINAL-ENDPOINTS.json",
        "endpoint_inventory_sha256": "audit/final-endpoint-inventory.json",
        "historical_endpoint_snapshot_sha256": "audit/CONTINUATION-ENDPOINTS.json",
        "final_audit_source_sha256": "lean/PaperIVFinalAudit.lean",
        "final_audit_log_sha256": "logs/PaperIVFinalAudit-strict-direct.log",
    }
    for field, name in anchors.items():
        actual = digest(ROOT / name)
        if actual is None or receipt.get(field) != actual:
            errors.append({"failed_condition": "receipt_anchor_current", "file": name})
    for name in CONFIGURATION:
        actual = digest(ROOT / name)
        if actual is None or receipt.get("configuration", {}).get(name) != actual:
            errors.append({"failed_condition": "configuration_current", "file": name})
    if not errors:
        provenance = json.loads((ROOT / "audit/FINAL-SOURCE-PROVENANCE.json").read_text())
        output = ROOT / "lean/.lake/build/lib/lean"
        for row in provenance:
            module = row["module"]
            checks = {
                "source_sha256": ROOT / row["source"],
                "olean_sha256": output / (module.replace(".", "/") + ".olean"),
                "receipt_sha256": ROOT / row["receipt"],
                "compiler_log_sha256": ROOT / "logs" / (module.replace(".", "-") + "-strict-direct.log"),
            }
            for field, path in checks.items():
                actual = digest(path)
                if actual is None or actual != row[field]:
                    errors.append({"failed_condition": "module_artifact_current", "module": module,
                        "field": field})
            for dependency, expected in row["dependencies"].items():
                actual = digest(output / (dependency.replace(".", "/") + ".olean"))
                if actual is None or actual != expected:
                    errors.append({"failed_condition": "dependency_current", "module": module,
                        "dependency": dependency})
    if errors:
        raise SystemExit(json.dumps({"status": "PENDING", "failures": len(errors), "first_failures": errors[:20]}))
    return receipt


def require_fresh_regularization():
    """Bind the final manuscripts, companions and source guide to this gate."""
    path = ROOT / "regularization/MANUSCRIPT-CORRECTIONS.json"
    corrections = json.loads(path.read_text())
    errors = []
    if corrections.get("status") != "FORMAL CLOSURE PASS; PRIVATE REGULARIZATION EDITION":
        errors.append({"failed_condition": "regularization_pass"})
    if corrections.get("gate_receipt_sha256") != digest(ROOT / "audit/FINAL-FREEZE-RECEIPT.json"):
        errors.append({"failed_condition": "regularization_gate_current"})
    for language in ["en", "es"]:
        row = corrections.get("changes", {}).get(language, {})
        for field, hash_field in [("candidate", "sha256"), ("companion", "companion_sha256")]:
            actual = digest(ROOT / row.get(field, "missing-file"))
            if actual is None or row.get(hash_field) != actual:
                errors.append({"failed_condition": "regularized_file_current", "language": language,
                    "file_kind": field})
    actual = digest(ROOT / corrections.get("source_guide", "missing-file"))
    if actual is None or corrections.get("source_guide_sha256") != actual:
        errors.append({"failed_condition": "source_guide_current"})
    if errors:
        raise SystemExit(json.dumps({"status": "PENDING", "failures": len(errors), "first_failures": errors}))
    return corrections
