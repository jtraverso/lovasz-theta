"""Verify every selected manuscript endpoint through the single public import.

The exhaustive kernel census covers all local declarations. This additional
client binds the manuscript's 625 selected endpoints, including definitions,
to that census and imports only PaperIV plus read-only audit tooling.
"""
from __future__ import annotations
import argparse, collections, gzip, hashlib, json, subprocess
from pathlib import Path
from export_run import compiler_env
from final_gate_state import require_fresh_final_gate
from verify_export_closure import require_fresh_export_gate

ROOT = Path(__file__).resolve().parent.parent
DIRECTORY = ROOT / "audit/export"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def verify(check=False):
    selected = require_fresh_final_gate()
    exported = require_fresh_export_gate()
    endpoints_path = ROOT / "audit/FINAL-ENDPOINTS.json"
    endpoints = json.loads(endpoints_path.read_text())
    names = [row["name"] for row in endpoints]
    require(len(names) == len(set(names)) == selected["unique_endpoints"], "selected names are not unique")
    wanted = set(names)
    found = {}
    catalog = DIRECTORY / "kernel-declarations.jsonl.gz"
    with gzip.open(catalog, "rt", encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            if row.get("record") == "declaration" and row["name"] in wanted:
                require(row["name"] not in found, "duplicate selected catalog row")
                found[row["name"]] = row
    require(set(found) == wanted, "selected endpoints absent from exhaustive catalog: " + str(sorted(wanted - set(found))))
    public_modules = set(json.loads((DIRECTORY / "module-scope.json").read_text())["public_modules"])
    for endpoint in endpoints:
        row = found[endpoint["name"]]
        require(row["visibility"] == "public", "private manuscript endpoint: " + row["name"])
        require(row["module"] in public_modules, "manuscript endpoint owner absent from public import: " + row["name"])
        for field in ["kind", "module"]:
            require(row[field] == endpoint[field], "selected endpoint catalog mismatch: " + row["name"] + "/" + field)
        require(set(row["axioms"]) == set(endpoint["axioms"]), "selected endpoint axiom mismatch: " + row["name"])
    driver = DIRECTORY / "ManuscriptPublicClient.lean"
    source = "import PaperIV\nimport PaperIVEndpointAuditTools\n\nset_option maxHeartbeats 0\n" + "\n".join("audit_endpoint " + name for name in names) + "\n"
    log = DIRECTORY / "manuscript-public-client.log"
    lean = ROOT / "runtime/lean-4.35.0-rc3-linux/bin/lean"
    if check:
        require(driver.read_text() == source, "public client source is stale")
    else:
        driver.write_text(source)
        with log.open("w") as stream:
            process = subprocess.run([str(lean), "-j1", "-DwarningAsError=true", str(driver)],
                cwd=ROOT / "lean", env=compiler_env(ROOT), stdout=stream, stderr=subprocess.STDOUT)
        require(process.returncode == 0, "manuscript public client failed; inspect " + str(log.relative_to(ROOT)))
    observed = [json.loads(line.removeprefix("IV_ENDPOINT_AUDIT_PASS "))
                for line in log.read_text().splitlines() if line.startswith("IV_ENDPOINT_AUDIT_PASS ")]
    require(observed == endpoints, "single-public-import client differs from the complete ordered manuscript endpoint inventory")
    api_path = DIRECTORY / "MANUSCRIPT-EXPORTED-API.json"
    api = [{**endpoint, "public": True, "complete_kernel_type": found[endpoint["name"]]["type"],
            "source": "lean/" + endpoint["module"].replace(".", "/") + ".lean"} for endpoint in endpoints]
    if check:
        require(json.loads(api_path.read_text()) == api, "saved manuscript API index is stale")
    else:
        api_path.write_text(json.dumps(api, ensure_ascii=False, indent=2) + "\n")
        (DIRECTORY / "MANUSCRIPT-EXPORTED-API.md").write_text(
            "# Selected manuscript API\n\n"
            "Every endpoint below is present in the exhaustive kernel census and is checked by an independent client using `import PaperIV`. "
            "This is the selected manuscript interface inventory; the exhaustive proof index is `THEOREMS.md`.\n\n"
            "| Endpoint | Kind | Source |\n|---|---|---|\n" +
            "".join(f"| `{row['name']}` | {row['kind']} | [{row['module']}](../../{row['source']}) |\n" for row in api))
    result = {"status": "PASS", "public_import": "PaperIV", "endpoints": len(api),
              "kinds": dict(collections.Counter(row["kind"] for row in api)),
              "public_endpoints": len(api), "missing_or_private_endpoints": [],
              "catalog_declarations": exported["declarations"],
              "comparison": "Exact ordered endpoint names, types, kinds, modules, and transitive axiom sets after independent public import",
              "anchors": {str(p.relative_to(ROOT)): digest(p) for p in [
                  ROOT / "audit/FINAL-FREEZE-RECEIPT.json", ROOT / "audit/EXPORT-CLOSURE-RECEIPT.json",
                  endpoints_path, catalog, ROOT / "lean/PaperIV.lean", ROOT / "lean/PaperIVEndpointAuditTools.lean",
                  driver, log, api_path, DIRECTORY / "MANUSCRIPT-EXPORTED-API.md", Path(__file__)]}}
    receipt = ROOT / "audit/MANUSCRIPT-EXPORT-RECEIPT.json"
    if check:
        require(json.loads(receipt.read_text()) == result, "saved manuscript export receipt is stale")
    else:
        receipt.write_text(json.dumps(result, indent=2) + "\n")
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        result = verify(check=args.check)
        print(json.dumps({k: result[k] for k in ["status", "public_import", "endpoints", "kinds", "public_endpoints"]}))
    except (Exception, SystemExit) as exc:
        if not args.check:
            (ROOT / "audit/MANUSCRIPT-EXPORT-RECEIPT.json").write_text(json.dumps({"status": "PENDING", "error": str(exc)[:5000]}, indent=2) + "\n")
        raise
