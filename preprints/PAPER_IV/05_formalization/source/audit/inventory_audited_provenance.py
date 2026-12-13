"""Current source/artifact provenance for the union of explicit endpoint audits.

This is a snapshot of the listed roots, not a release or binary-runtime gate.
Existing source-bound PASS receipts and matching Lake traces are reused.
Direct-import snapshots, when supplied by a receipt, must still match.
"""
import argparse
import hashlib
import json
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "lean"
OUTPUT = PROJECT / ".lake/build/lib/lean"
AUDIT = ROOT / "audit"

parser = argparse.ArgumentParser()
parser.add_argument("roots", nargs="*")
args = parser.parse_args()
roots = args.roots or json.loads((AUDIT / "continuation-audit-roots.json").read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def path(module, suffix, directory):
    return directory / (module.replace(".", "/") + suffix)


def code_only(text):
    """Strip nested Lean block comments, line comments and string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    out.extend("  ")
                    i += 2
                elif text[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


seen, order, imports, source_code = set(), [], {}, {}


def visit(module):
    if module in seen:
        return
    seen.add(module)
    source = path(module, ".lean", PROJECT)
    if not source.exists():
        raise SystemExit(f"Missing local source: {module}")
    code = code_only(source.read_text())
    source_code[module] = code
    names = []
    for line in re.findall(r"^(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code, re.M):
        names.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", line))
    imports[module] = [name for name in names if path(name, ".lean", PROJECT).exists()]
    for name in imports[module]:
        visit(name)
    order.append(module)


for root in roots:
    visit(root)

files = [p for m in order for p in [path(m, ".lean", PROJECT), path(m, ".olean", OUTPUT)] if p.exists()]
process = subprocess.run([str(ROOT / "runtime/lean-4.35.0-rc3-linux/bin/lean"), "--run",
    str(AUDIT / "CheckSourceHashes.lean"), *map(str, files)],
    text=True, capture_output=True, cwd=ROOT)
if process.returncode:
    raise SystemExit(process.stdout + process.stderr)
lake_hashes = {row["path"]: row["lake_hash"] for line in process.stdout.splitlines()
    if (row := json.loads(line))}
hashes = {m: {"source_sha256": digest(path(m, ".lean", PROJECT)),
    "olean_sha256": digest(path(m, ".olean", OUTPUT))} for m in order}

rows, scan_findings = [], []
for module in order:
    source = path(module, ".lean", PROJECT)
    artifact = path(module, ".olean", OUTPUT)
    trace_path = path(module, ".trace", OUTPUT)
    receipt_path = ROOT / "logs" / (module.replace(".", "-") + "-strict-direct-receipt.json")
    receipt = json.loads(receipt_path.read_text()) if receipt_path.exists() else {}
    current_imports = {name: hashes[name] for name in imports[module]}
    recorded_imports = receipt.get("local_imports")
    imports_match = (recorded_imports == current_imports) if recorded_imports is not None else None
    recorded_objects = receipt.get("local_dependency_olean_sha256")
    current_objects = {name: hashes[name]["olean_sha256"] for name in imports[module]}
    objects_match = (recorded_objects == current_objects) if recorded_objects is not None else None
    dependency_bound = ((imports_match is True or objects_match is True)
        and imports_match is not False and objects_match is not False
        and receipt.get("local_dependencies_unchanged_during_check") is not False)
    strict_bound = (receipt.get("status") == "PASS"
        and receipt.get("source_sha256") == hashes[module]["source_sha256"]
        and receipt.get("olean_sha256") == hashes[module]["olean_sha256"]
        and receipt.get("source_unchanged_during_check") is True
        and imports_match is not False and objects_match is not False
        and receipt.get("local_dependencies_unchanged_during_check") is not False)
    trace_check = {}
    if trace_path.exists():
        trace = json.loads(trace_path.read_text())
        expected_source = dict(trace["inputs"]).get(str(source.resolve()))
        expected_output = next((name.removesuffix(".olean") for name in trace["outputs"]["o"]
            if name.endswith(".olean")), None)
        trace_check = {"source": expected_source == lake_hashes[str(source)],
            "olean": artifact.exists() and expected_output == lake_hashes[str(artifact)]}
    lake_bound = trace_check.get("source", False) and trace_check.get("olean", False)
    for token in re.finditer(r"\b(?:sorry|admit|axiom)\b", source_code[module]):
        scan_findings.append({"module": module, "token": token.group(),
            "line": source_code[module].count("\n", 0, token.start()) + 1})
    rows.append({"module": module, "imports": imports[module], **hashes[module],
        "local_imports_current": current_imports,
        "strict_bound": strict_bound, "strict_receipt": str(receipt_path.relative_to(ROOT)) if receipt_path.exists() else None,
        "strict_receipt_sha256": digest(receipt_path), "strict_recorded_imports_match": imports_match,
        "strict_recorded_dependency_objects_match": objects_match,
        "strict_dependency_bound": strict_bound and dependency_bound,
        "lake_bound": lake_bound, "lake_trace": str(trace_path.relative_to(ROOT)) if trace_path.exists() else None,
        "lake_trace_sha256": digest(trace_path), "lake_check": trace_check})

unbound = [row["module"] for row in rows if not row["strict_bound"] and not row["lake_bound"]]
summary = {"generated_utc": datetime.now(timezone.utc).isoformat(), "roots": roots,
    "local_modules": len(rows), "strict_bound": sum(row["strict_bound"] for row in rows),
    "strict_dependency_bound": sum(row["strict_dependency_bound"] for row in rows),
    "lake_bound": sum(row["lake_bound"] for row in rows), "unbound": unbound,
    "source_token_findings": scan_findings,
    "status": "PASS" if not unbound and not scan_findings else "PENDING",
    "scope": "Listed audit roots and all their local source imports. Not a complete release or binary-time theorem.",
    "dependency_evidence": "Every current direct local import is hashed. Both legacy local_imports and local_dependency_olean_sha256 receipt formats are validated. strict_dependency_bound counts only matching dependency snapshots. Older receipts/Lake traces bind source and artifact without a newly observed historical import snapshot."}
(AUDIT / "continuation-audited-build-inventory.json").write_text(json.dumps(rows, indent=2) + "\n")
(AUDIT / "continuation-audited-provenance.json").write_text(json.dumps(summary, indent=2) + "\n")
(AUDIT / "continuation-audited-rebuild-order.json").write_text(json.dumps(unbound, indent=2) + "\n")
print(json.dumps({key: summary[key] for key in ["status", "local_modules", "strict_bound", "lake_bound", "unbound", "source_token_findings"]}), flush=True)
