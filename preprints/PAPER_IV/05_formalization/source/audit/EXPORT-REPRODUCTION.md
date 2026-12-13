# Exhaustive declaration export

The selected endpoint audit and the exhaustive catalog answer different questions. The selected audit follows the manuscript's named mathematical conclusions. The catalog records every kernel declaration owned by the classified local modules, including reused libraries, generated helpers, private declarations, and proposition-valued declarations that are not introduced with `theorem`.

The catalog does not change visibility. `PaperIV` is the public import root. A separate Lean client imports that root and checks every public proof name, complete type, universe list, kind, owning module, and axiom set. Private helpers remain documented in the catalog with their existing visibility.

The exporter's tooling test receipt is a test of the tooling, not a proof that the full project has passed. Only the generated project receipts establish the latter.

## Reproduce the gates

Use the pinned Lean and Mathlib environment from `RUNTIME.md`. From the closure root:

```bash
python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit PaperIVExportImports PaperIVExportTools ApiProbe SeriesProbe CheckLocalClock CheckRationalComplexity PaperIVAuditTools
python3 audit/verify_all_sources.py
python3 audit/verify_final_freeze.py
python3 audit/verify_optimization_compatibility.py
python3 audit/export_run.py export
python3 audit/export_verify.py
python3 audit/export_run.py client
python3 audit/prepare_catalog_parts.py
python3 audit/verify_export_closure.py
python3 audit/verify_manuscript_exports.py
```

The scope configuration must be generated from the final source files before export. Changing a source, public root, scope, compiled object, or tooling file invalidates the corresponding receipt. Do not change the scope's metadata after a successful export without rerunning the affected gates.

The final combined verifier checks all strict build receipts and logs in the complete import graph, source and dependency hashes, every excluded file's identity, the exhaustive catalog, the complete public client result, and preservation of the 606 previously frozen endpoints. Missing or stale evidence causes failure. No test count is hard-coded into the export decision.

`ALL-SOURCE-COMPILE-RECEIPT.json` additionally covers every local Lean source,
including the diagnostic probes and audit/export implementation that are not
mathematical API modules. Their path groups distinguish source collections,
not authorship or new mathematical results. Obsolete exploratory `#check`
names were updated for the pinned Mathlib API; the exact changes are recorded
in `DIAGNOSTIC-COMPATIBILITY-CHANGES.json` and change no mathematical declaration.

The selected manuscript interface receives its own independent client. It
imports `PaperIV`, checks every selected endpoint (including definitions),
and compares the complete ordered endpoint output with `FINAL-ENDPOINTS.json`.
The result is `MANUSCRIPT-EXPORT-RECEIPT.json`; the human and machine indexes
are `export/MANUSCRIPT-EXPORTED-API.md` and `export/MANUSCRIPT-EXPORTED-API.json`.
Every selected endpoint must be public and present in the exhaustive catalog.

## Versioned catalog parts

`audit/export/kernel-declarations.jsonl.gz` is the complete local catalog. Git transport stores its exact compressed bytes in ordered parts of at most 8 MiB under `audit/export/catalog-parts/`, with the index `audit/export/catalog-parts.json`. The parts carry individual sizes and SHA-256 hashes; the index also records the complete catalog's size and SHA-256 hash.

On a fresh checkout, materialize the complete catalog with:

```bash
python3 audit/assemble_export_catalog.py
```

`verify_export_closure.py` performs this assembly automatically if the complete catalog is missing. Assembly validates every part, its order, and the complete byte sequence. It refuses to overwrite an existing catalog with a different hash. The versioned freeze manifest should list the parts and index as stored files, and the complete gzip separately as a materialized file.

This packaging does not change a type, a proof, the gzip byte sequence, or the mathematical verification. The complete catalog remains available locally after packaging.

## Public API convention

The existing project uses legacy Lean modules. Its public import is:

```lean
import PaperIV
```

Use the same legacy convention in clients; do not add the modern `module` header to a client of this legacy root. The public client verifies the actual names and types, while the catalog identifies private helpers without promoting them.
