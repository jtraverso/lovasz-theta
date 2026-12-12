# Reproducing the Paper IV 1.0.1 formal freeze

Lean: `leanprover/lean4:v4.35.0-rc3`.
Mathlib: `c55e6e786f49471c72fbddbec5415808896aec1e`.
All transitive packages are pinned in [lake-manifest.json](lean/lake-manifest.json).

## Compiling and importing the source

From this directory, with the pinned Lean toolchain installed:

```bash
cd lean
lake exe cache get
lake build +PaperIVFinalAudit +PaperIV +PaperIVExportImports
```

The project registers its local modules in `lakefile.toml` and enables
`-DwarningAsError=true`. The selected manuscript audit lists its endpoints explicitly
and rejects transitive axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

The public entry point is `import PaperIV`. Use the project's legacy module format:

```lean
import PaperIV

#check UnifiedPSD.BookValueScale.value_bits
#check UnifiedPSD.ConcreteGraphExecutionScale.trace_uniform_denominator_sharp
#check UnifiedPSD.ConcreteGraphExecutionScale.optimize_value_denominator_sharp
#check UnifiedPSD.BinaryGraphOptimizer.run_correct
```

The public client checks every public proposition-valued declaration listed by
the exported kernel environment. Private declarations remain documented in the
catalog with their original visibility.

## Reproducing the audit receipts

To use the archived receipt format, place the pinned toolchain under
`runtime/lean-4.35.0-rc3-linux/`. From this directory run:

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

For a clean rebuild of the complete release, run the following command from the
preprint package root:

```bash
python3 03_reproducibility/rebuild_formal.py --output-dir /path/to/new-build --get-cache
```

The helper checks the frozen source and dependency pins, creates an isolated
output tree, and follows the command order above. The supplied package is kept
unchanged. A reused dependency cache is distinct from local compiled project objects.

The verifiers check source hashes, compiled objects, direct dependencies, compiler
receipts, exact endpoint types, and permitted axioms. The original 200 selected
endpoints retain their own historical inventory. Generated proof objects can be
rebuilt from the frozen sources; their observed hashes are included in the receipts.

The selected audit and the exhaustive declaration census have different scopes.
Their exact counts and hashes appear in [the selected receipt](audit/FINAL-FREEZE-RECEIPT.json),
[the export verification](audit/export/EXPORT-VERIFICATION.json), and
[the public-import receipt](audit/export/public-client-receipt.json).

## Reading the complete catalog

The part index records the order, size, and hash of each archived binary part. To
reconstruct and verify the exact compressed declaration catalog, run:

```bash
python3 audit/assemble_export_catalog.py
```

The command reconstructs `audit/export/kernel-declarations.jsonl.gz`. The
[human-readable proof index](audit/export/THEOREMS.md) and
[machine-readable index](audit/export/all-proofs-index.jsonl) provide direct access
to theorem names and exact kernel types.

## Rebuilding the publication PDFs

The bilingual Markdown, series layout, figure sources, and rendering scripts are
included in the Paper IV preprint directory. From that directory, with Pandoc,
XeTeX, Latin Modern fonts, and Poppler installed, run:

```bash
python3 scripts/prepare_publication_tex.py
python3 scripts/render_publication.py
python3 scripts/render_visual_review.py
```

The first command initializes a local XeLaTeX format under `tmp/pdfs/`. The
renderer preserves mathematical expressions and equation tags and records source,
layout, figure, and PDF hashes. It turns companion links into absolute URLs at the
public source commit recorded in `release-links.json`.

The visual review script renders every page and writes contact sheets. A fresh
render leaves visual review pending until the new images have been inspected.
