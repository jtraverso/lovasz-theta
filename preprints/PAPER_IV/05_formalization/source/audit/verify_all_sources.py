"""Check strict compiler evidence for every local Lean source, including probes.

The mathematical export scope deliberately excludes diagnostics and its own
metaprogramming implementation. This separate gate still compiles and validates
every shipped local source module. Directory groups do not assert authorship.
"""
from __future__ import annotations
import argparse, collections, hashlib, json, tomllib
from pathlib import Path
from build_selected import graph
from final_gate_state import CONFIGURATION, configuration_errors
from verify_export_closure import strict_provenance

ROOT = Path(__file__).resolve().parent.parent

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(check=False):
    modules = sorted(str(p.relative_to(ROOT / "lean").with_suffix("")).replace("/", ".")
        for p in (ROOT / "lean").rglob("*.lean")
        if not any(s.startswith(".") for s in p.relative_to(ROOT / "lean").parts))
    closure = graph(modules)
    if set(closure) != set(modules):
        raise ValueError("all-source module discovery does not match its import closure")
    errors = configuration_errors()
    if errors:
        raise ValueError(json.dumps(errors))
    config = tomllib.loads((ROOT / "lean/lakefile.toml").read_text())
    registered = [root for lib in config["lean_lib"] for root in lib.get("roots", [lib["name"]])]
    missing = [m for m in modules if not any(m == r or m.startswith(r + ".") for r in registered)]
    if missing:
        raise ValueError("local source modules absent from Lake configuration: " + str(missing))
    provenance = strict_provenance(closure)
    provenance_path = ROOT / "audit/ALL-SOURCE-PROVENANCE.json"
    if check:
        if json.loads(provenance_path.read_text()) != provenance:
            raise ValueError("saved all-source provenance is stale")
    else:
        provenance_path.write_text(json.dumps(provenance, indent=2) + "\n")
    groups = collections.Counter(m.split(".", 1)[0] if "." in m else "[root]" for m in modules)
    result = {"status": "PASS", "scope": "Every local source module under lean/, including mathematical modules, support libraries, audit/export tools, and diagnostic probes",
              "local_source_modules": len(modules), "strict_passes": len(provenance),
              "unclassified_or_uncompiled_sources": [], "directory_groups": dict(groups),
              "directory_group_note": "Path groups distinguish source collections and do not claim common authorship or new mathematical results.",
              "lean_toolchain": (ROOT / "lean/lean-toolchain").read_text().strip(),
              "configuration": {name: digest(ROOT / name) for name in CONFIGURATION},
              "provenance_sha256": digest(provenance_path), "verifier_sha256": digest(Path(__file__)),
              "modules": modules,
              "reproduction": "python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit PaperIVExportImports PaperIVExportTools ApiProbe SeriesProbe CheckLocalClock CheckRationalComplexity PaperIVAuditTools; python3 audit/verify_all_sources.py"}
    target = ROOT / "audit/ALL-SOURCE-COMPILE-RECEIPT.json"
    if check:
        if json.loads(target.read_text()) != result:
            raise ValueError("saved all-source receipt is stale")
    else:
        target.write_text(json.dumps(result, indent=2) + "\n")
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        result = verify(check=args.check)
        print(json.dumps({key: result[key] for key in ["status", "local_source_modules", "strict_passes", "directory_groups"]}))
    except (Exception, SystemExit) as exc:
        if not args.check:
            (ROOT / "audit/ALL-SOURCE-COMPILE-RECEIPT.json").write_text(json.dumps({"status": "PENDING", "error": str(exc)[:5000]}, indent=2) + "\n")
        raise
