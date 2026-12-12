# Paper IV 1.0.1 — final Lean gate, 12 December 2026

All eight current formal gates pass. The single public import is `import PaperIV`.
`FREEZE-GATE-SUMMARY-20261212.json` binds the current receipts and repair evidence by SHA-256.

| Gate | Verified result | Receipt |
|---|---|---|
| All local sources | 1,136 strict compiler receipts, current source/object/dependency bindings | `ALL-SOURCE-COMPILE-RECEIPT.json` |
| Selected manuscript interface | 625 endpoints: 541 theorems, 84 definitions; 1,017 dependency modules | `FINAL-FREEZE-RECEIPT.json` |
| Preserved baseline | All 606 old endpoint names, types, kinds, owners, and axiom sets unchanged; 19 added | `OPTIMIZATION-COMPATIBILITY.json` |
| Exhaustive census | 35,526 declarations in 1,129 classified modules | `export/kernel-export-receipt.json` |
| Catalog validation | 24,464 theorem declarations; 24,774 proof-valued declarations | `export/EXPORT-VERIFICATION.json` |
| Public proof client | All 18,513 public proof declarations, including 18,335 theorems, checked through `PaperIV` | `export/public-client-receipt.json` |
| Combined export closure | Full classification, hashes, catalog parts, and public name sequence | `EXPORT-CLOSURE-RECEIPT.json` |
| Selected endpoint client | All 625 selected endpoints public, with exact ordered endpoint identity and types | `MANUSCRIPT-EXPORT-RECEIPT.json` |

The permitted and observed union of transitive axioms is exactly `Classical.choice`, `Quot.sound`, and `propext`. No mathematical axiom, admitted proof, or kernel bypass was added. Strict compilation used `-j1 -DwarningAsError=true`. Existing receipts were reused only when source, object, and direct local dependency hashes still matched; changed sources and affected descendants were recompiled. The final build log is `FREEZE-STRICT-BUILD-20261212.log`.

## Scope and review artifacts

The public root has 1,079 local dependency modules. The census contains 6,261 private proof helpers in addition to the 18,513 public proofs. Private declarations are present with kernel names and visibility; every public proof and every selected manuscript endpoint has an independent public-import check.

Counts include support libraries, vendored sources, generated kernel declarations, and helpers. They are not counts of distinct manuscript statements or newly contributed results. Mathlib and other external packages are pinned dependencies outside this local census. Directory groups classify source collections without asserting common authorship. Manuscript claim coverage is documented by the separate manuscript mapping and semantic review.

The 19 additional selected endpoints consist of 16 theorems and 3 definitions for the improved candidate/denominator bounds and their transfer to messages and the optimizer output. The 606 previous selected interfaces are preserved.

Review files:

- `FINAL-ENDPOINTS.json`: all 625 selected interfaces.
- `export/MANUSCRIPT-EXPORTED-API.json` and `.md`: selected public interface index, complete kernel type text and source paths.
- `export/ManuscriptPublicClient.lean`: permanent independent selected-endpoint client.
- `export/THEOREMS.md` and `export/all-proofs-index.jsonl`: exhaustive proof index and visibility.
- `export/kernel-declarations.jsonl.gz`: complete declarations, types, universes, kinds, dependencies and axioms.
- `export/module-scope.json`: every source classification, including reasons for seven tooling/probe exclusions from the mathematical census.
- `ALL-SOURCE-PROVENANCE.json`, `FINAL-SOURCE-PROVENANCE.json`, and `EXPORT-SOURCE-PROVENANCE.json`: source/object/dependency/log bindings.

The full gzip is 5,729,256 bytes; SHA-256 is `286d473ba50e0fcb3704a6c4d73871a712caf86fcfb731cc58b3c87096350053`. The part index reproduces it byte exactly if a distribution ships parts only. Diagnostic census fixtures are not evidence for these real-project gates.

## Compatibility repairs

Seven OAI support modules needed eight missing direct import lines: `BinaryAlgorithm`, `ParamRoutine` (two imports), `Violation`, `ObjectivePenalty`, `ArgRoutine`, `DyadicEntropy`, and `Ascent`. All non-import lines, including theorem statements and proof bodies, remain identical to the recovered sources. `ALL-SOURCE-IMPORT-REPAIRS.json` lists the imports and preceding diagnostics; `ALL-SOURCE-IMPORT-REPAIR-VERIFICATION.json` records the unchanged-body comparison and hashes.

Three exploratory files (`ApiProbe`, `CheckLocalClock`, `CheckRationalComplexity`) contained unavailable `#check` identifiers in pinned Mathlib. Only those invalid diagnostic requests were removed, as recorded in `DIAGNOSTIC-COMPATIBILITY-CHANGES.json`. All four diagnostic roots, including unchanged `SeriesProbe`, and standalone `PaperIVAuditTools` compiled. The diagnostic roots were registered in Lake. `PaperIV` now has 44 direct imports after one became transitively redundant; its public closure remains unchanged at 1,079 modules. `FREEZE-LEAN-SOURCE-CHANGES-20261212.json` lists the twelve changed source/configuration files.

## Runtime and exact command order

Lean is `leanprover/lean4:v4.35.0-rc3`, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`; Linux compiler binary SHA-256 is `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`. Official archive SHA-256 is `1526de16c0496f16b46a168f26c990af4e3796505273c3342fec17d72d763997`. Mathlib is `c55e6e786f49471c72fbddbec5415808896aec1e`; every dependency is pinned in `lean/lake-manifest.json`.

Use Python 3.11 or later, the pinned toolchain at `runtime/lean-4.35.0-rc3-linux/`, and dependency sources/cache under `lean/.lake/packages/`. Put the pinned `bin` directory on `PATH` when obtaining the Mathlib cache. The absolute runtime/cache symlinks in this working copy are local conveniences and must not be shipped.

```bash
python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit PaperIVExportImports PaperIVExportTools ApiProbe SeriesProbe CheckLocalClock CheckRationalComplexity PaperIVAuditTools
python3 audit/export_run.py build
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

The explicit tool-build step binds that object before provenance snapshots. For a fresh rebuild use an isolated workspace without recovered local objects or receipts. If the source inventory changes, run `prepare_final_audit.py` and `prepare_public_exports.py` before compilation. Their shipped generated files are already current here.

Ship source, configuration, audit scripts, baseline endpoint snapshots, manifests, indexes, part files, and pertinent receipts/logs. Exclude `runtime/`, `lean/.lake/`, Python caches, lock files and temporary/partial files. Historical failed-attempt logs under `compatibility-repairs/` explain repairs; their failures are superseded by the final strict receipts. Historical recovery reports remain historical records. `finalize_optimized_freeze.py` is unnecessary for the public rebuild because its private manuscript inputs are outside this formal gate.
