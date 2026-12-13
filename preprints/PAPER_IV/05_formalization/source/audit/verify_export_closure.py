"""Fail-closed conjunction of the selected, exhaustive, and public-import gates.

No compilation is performed here. A missing catalog is materialized from its
verified binary parts, then every source, object, receipt, and log is checked.
"""
from __future__ import annotations
import argparse, hashlib, json, re
from pathlib import Path
from assemble_export_catalog import CATALOG, INDEX, assemble, validate_parts
from build_selected import graph, obj, src
from export_run import module_names, snapshot
from export_verify import verify as verify_catalog
from final_gate_state import CONFIGURATION, require_fresh_final_gate
from verify_optimization_compatibility import verify as verify_compatibility

ROOT = Path(__file__).resolve().parent.parent

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""): h.update(chunk)
    return h.hexdigest()

def require(condition, explanation):
    if not condition: raise ValueError(explanation)

def code_only(text):
    output, index, depth = [], 0, 0
    while index < len(text):
        if depth:
            if text.startswith("/-", index): depth += 1; index += 2
            elif text.startswith("-/", index): depth -= 1; index += 2
            else: output.append("\n" if text[index] == "\n" else " "); index += 1
        elif text.startswith("/-", index): depth = 1; index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index); index = len(text) if end < 0 else end
        elif text[index] == '"':
            index += 1
            while index < len(text):
                if text[index] == "\\": index += 2
                elif text[index] == '"': index += 1; break
                else: output.append("\n" if text[index] == "\n" else " "); index += 1
        else: output.append(text[index]); index += 1
    return "".join(output)

def strict_provenance(closure):
    rows = []
    for module, dependencies in closure.items():
        receipt_path = ROOT / "logs" / (module.replace(".", "-") + "-strict-direct-receipt.json")
        receipt = json.loads(receipt_path.read_text())
        require(receipt.get("status") == "PASS" and receipt.get("exit_code") == 0,
                f"strict compilation did not pass: {module}")
        source_sha = digest(src(module)); object_sha = digest(obj(module))
        dependency_hashes = {name: digest(obj(name)) for name in dependencies}
        require(receipt.get("source_sha256") == source_sha, f"stale source receipt: {module}")
        require(receipt.get("olean_sha256") == object_sha, f"stale object receipt: {module}")
        require(receipt.get("source_unchanged_during_check") is True and
                receipt.get("local_dependencies_unchanged_during_check") is True,
                f"unstable strict compilation: {module}")
        require(receipt.get("local_dependency_olean_sha256") == dependency_hashes,
                f"stale dependency receipt: {module}")
        log = ROOT / receipt["log"]
        require(log.resolve().is_relative_to(ROOT.resolve()), f"external compiler log: {module}")
        code = code_only(src(module).read_text())
        require(re.search(r"\b(?:sorry|admit|axiom)\b", code) is None, f"forbidden source token: {module}")
        require(re.search(r"set_option\s+(?:debug\.skipKernelTC|debug\.skipBorrowCheck)\s+true", code) is None,
                f"kernel-check bypass: {module}")
        artifact_paths = [obj(module), obj(module).with_suffix(".olean.private"),
                          obj(module).with_suffix(".olean.server"), obj(module).with_suffix(".ir")]
        rows.append({"module": module, "source": str(src(module).relative_to(ROOT)),
                     "source_sha256": source_sha, "olean_sha256": object_sha,
                     "artifacts": {str(p.relative_to(ROOT)): digest(p) for p in artifact_paths if p.is_file()},
                     "dependencies": dependency_hashes, "receipt": str(receipt_path.relative_to(ROOT)),
                     "receipt_sha256": digest(receipt_path), "compiler_log": str(log.relative_to(ROOT)),
                     "compiler_log_sha256": digest(log)})
    return rows

def check_classification(scope):
    included = set(module_names(scope)); excluded = scope["excluded"]
    excluded_map = {row["module"]: row for row in excluded}
    require(len(excluded_map) == len(excluded), "duplicate excluded module")
    require(not included.intersection(excluded_map), "module is both included and excluded")
    local = {str(p.relative_to(ROOT / "lean").with_suffix("")).replace("/", "."): p
             for p in (ROOT / "lean").rglob("*.lean")
             if not any(part.startswith(".") for part in p.relative_to(ROOT / "lean").parts)}
    require(set(local) == included.union(excluded_map),
            "unclassified or missing local Lean files: " + str(sorted(set(local).symmetric_difference(included.union(excluded_map)))))
    require(set(scope["sources"]) == included, "scope source map is not exhaustive")
    for module in included:
        require(digest(local[module]) == scope["sources"][module], f"stale scope source: {module}")
    for module, row in excluded_map.items():
        require(bool(row.get("reason")), f"excluded module has no justification: {module}")
        require(digest(local[module]) == row["source_sha256"], f"stale excluded source: {module}")
        code = code_only(local[module].read_text())
        require(re.search(r"(?m)^\s*(?:(?:private|public|protected|noncomputable)\s+)*(?:theorem|lemma)\s", code) is None,
                f"excluded source contains a theorem/lemma: {module}")
    return {"source_files": len(local), "scope_modules": len(included), "excluded": excluded}

def verify(write=True):
    selected = require_fresh_final_gate()
    compatibility = verify_compatibility(write=False)
    scope_path = ROOT / "audit/export/module-scope.json"
    scope = json.loads(scope_path.read_text())
    classification = check_classification(scope)
    closure = graph(["PaperIVExportImports", "PaperIVExportTools"])
    require(set(module_names(scope)).issubset(closure), "export scope contains uncompiled modules")
    provenance = strict_provenance(closure)
    public_graph = graph([scope.get("public_root", "PaperIV")])
    require(set(scope["public_modules"]) == set(public_graph), "public import scope changed")
    if not (ROOT / CATALOG).exists(): assemble(ROOT)
    parts = validate_parts(ROOT)
    require(parts["catalog"]["sha256"] == digest(ROOT / CATALOG), "parts do not reproduce current catalog")
    exported = json.loads((ROOT / "audit/export/kernel-export-receipt.json").read_text())
    require(parts["kernel_export_receipt_sha256"] == digest(ROOT / "audit/export/kernel-export-receipt.json"),
            "parts were prepared for a different kernel export")
    verified = verify_catalog(ROOT, scope_path, write=False)
    client_path = ROOT / "audit/export/public-client-receipt.json"
    client = json.loads(client_path.read_text())
    require(client.get("status") == "PASS" and client.get("exit_code") == 0, "public client did not pass")
    required_modules = set(module_names(scope) + scope.get("roots", ["PaperIVExportImports"]) +
                           ["PaperIVExportTools", scope.get("public_root", "PaperIV")])
    for name, receipt in [("kernel", exported), ("client", client)]:
        require(set(receipt["sources_and_objects"]) == required_modules, f"incomplete {name} module anchors")
        require(snapshot(ROOT, list(required_modules)) == receipt["sources_and_objects"], f"stale {name} source/object anchors")
        current = {"scope_sha256": scope_path,
                   "tool_source_sha256": ROOT / "lean/PaperIVExportTools.lean",
                   "tool_olean_sha256": obj("PaperIVExportTools"),
                   "driver_source_sha256": ROOT / "audit/export_run.py",
                   "lake_manifest_sha256": ROOT / "lean/lake-manifest.json",
                   "lean_binary_sha256": ROOT / "runtime/lean-4.35.0-rc3-linux/bin/lean",
                   "catalog_sha256": ROOT / CATALOG}
        for field, path in current.items():
            require(receipt.get(field) == digest(path), f"stale {name} anchor: {field}")
    require(client.get("log_sha256") == digest(ROOT / "audit/export/public-client.log"), "stale public client log")
    require(client.get("stderr_sha256") == digest(ROOT / "audit/export/public-client-stderr.log"), "stale public client diagnostics")
    require(exported.get("stderr_sha256") == digest(ROOT / "audit/export/kernel-export-stderr.log"), "stale kernel export diagnostics")
    require(client.get("public_name_sequence_sha256") == verified["public_name_sequence_sha256"],
            "public client did not check the complete ordered name sequence")
    for field in ["public_proofs", "public_theorems"]:
        require(client.get(field) == verified[field] and client["counts"].get(field) == verified[field],
                f"public client count mismatch: {field}")
    require(client["counts"].get("status") == "PASS", "missing Lean public client PASS marker")
    public_count = 0
    for line in (ROOT / "audit/export/all-proofs-index.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["visibility"] == "public":
            public_count += 1
            require(row["module"] in public_graph, f"public proof owner is absent from public root: {row['name']}")
    require(public_count == verified["public_proofs"], "public index coverage mismatch")
    provenance_path = ROOT / "audit/EXPORT-SOURCE-PROVENANCE.json"
    if write: provenance_path.write_text(json.dumps(provenance, indent=2) + "\n")
    else: require(json.loads(provenance_path.read_text()) == provenance, "saved export provenance is stale")
    result = {"status": "PASS", "scope": "Every classified local kernel declaration and every public proof import",
              "selected_endpoints": selected["unique_endpoints"], "preserved_endpoints": compatibility["preserved_endpoints"],
              "local_modules": len(closure), **classification,
              "declarations": verified["declarations"], "theorems": verified["theorems"],
              "proofs": verified["proofs"], "public_proofs": verified["public_proofs"],
              "private_proofs": verified["private_proofs"], "public_theorems": verified["public_theorems"],
              "permitted_axioms": verified["allowed_axioms"], "observed_axioms": verified["observed_axioms"],
              "configuration": {name: digest(ROOT / name) for name in CONFIGURATION},
              "anchors": {name: digest(ROOT / name) for name in [
                  "audit/FINAL-FREEZE-RECEIPT.json", "audit/OPTIMIZATION-COMPATIBILITY.json",
                  "audit/export/module-scope.json", "audit/export/kernel-export-receipt.json",
                  "audit/export/EXPORT-VERIFICATION.json", "audit/export/public-client-receipt.json",
                  "audit/EXPORT-SOURCE-PROVENANCE.json", INDEX,
                  "audit/export_run.py", "audit/export_verify.py", "audit/verify_export_closure.py",
                  "audit/assemble_export_catalog.py", "audit/prepare_catalog_parts.py"]},
              "catalog": parts["catalog"], "public_name_sequence_sha256": verified["public_name_sequence_sha256"]}
    target = ROOT / "audit/EXPORT-CLOSURE-RECEIPT.json"
    if write: target.write_text(json.dumps(result, indent=2) + "\n")
    else: require(json.loads(target.read_text()) == result, "saved export closure receipt is stale")
    return result

def require_fresh_export_gate():
    return verify(write=False)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        result = verify(write=not args.check)
        print(json.dumps({key: result[key] for key in ["status", "local_modules", "source_files", "declarations", "proofs", "public_proofs"]}))
    except (Exception, SystemExit) as exc:
        if not args.check:
            (ROOT / "audit/EXPORT-CLOSURE-RECEIPT.json").write_text(json.dumps({"status": "PENDING", "error": str(exc)[:5000]}, indent=2) + "\n")
        raise
