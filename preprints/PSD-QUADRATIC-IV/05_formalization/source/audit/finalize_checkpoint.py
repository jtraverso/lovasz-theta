"""Replace the active checkpoint after the final proof and editorial gates pass."""
from pathlib import Path
import hashlib
import json
from final_gate_state import require_fresh_final_gate, require_fresh_regularization

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
receipt = require_fresh_final_gate()
corrections = require_fresh_regularization()
assert receipt["status"] == "PASS"
assert corrections["status"] == "FORMAL CLOSURE PASS; PRIVATE REGULARIZATION EDITION"
assert receipt["final_audit_source_sha256"] == hashlib.sha256(
    (ROOT / "lean/PaperIVFinalAudit.lean").read_bytes()).hexdigest()
checkpoint = ROOT / "CHECKPOINT.md"
historical = AUDIT / "HISTORICAL-CHECKPOINT-BEFORE-FREEZE-20261211.md"
if not historical.exists():
    historical.write_text(checkpoint.read_text())
checkpoint.write_text(f"""# Paper IV — complete formalization

## Current gate: PASS

The printed proved statements, their computational clauses, and the auxiliary
claims in the examples and appendices have passed the final Lean gate.
The scope is the bilingual formalization closure edition under `regularization/`.
Conjecture 7.1 and the research questions explicitly open in Section 7 remain open.

The strict aggregate audit checks {receipt['unique_endpoints']} distinct named endpoints across
{receipt['local_modules']} local source modules. The original 200 endpoint identities are preserved;
the {receipt['additional_unique_endpoints']} additional endpoints have their own inventory. These counts
describe named interfaces, including definitions and computational contracts,
not {receipt['unique_endpoints']} independent mathematical theorems.

Only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited
transitive axiom sets. The complete local source closure contains no `sorry`,
`admit`, or added `axiom` declaration outside comments and strings.

## Closed obligations

| Obligation | Verified endpoint or evidence |
|---|---|
| Recover the pinned environment | Lean 4.35.0-rc3; Mathlib c55e6e786f49471c72fbddbec5415808896aec1e |
| Recursive PSD block extraction | `GraphBlockExtraction.exists_block_psd_decomposition`, `exists_block_adapter` |
| Rationality and retention locality | `GraphRationalityInduced.universallyRational_iff_induced_blocks`; `GraphLocalityTheorems` |
| Signed book masks and rational local output | `ConcreteOptimizerAudit`, `BinaryBookLocalAudit` |
| Exact rational weighted matching | `BinaryConcreteMatching.run_correct`, `run_computes` |
| Graph-derived blocks, schedule, allocation and replay | `BinaryPreprocessingAudit`, `BinaryAllocationAudit`, `BinaryGlobalAllocationAudit` |
| Exact global optimizer and rational realizing squares | `BinaryGraphOptimizer.run_correct`, `checked_correct` |
| Polynomial binary running time | `BinaryGraphOptimizer.run_computes`, `run_tm2` |
| Uniform denominator and message heights | `ConcreteGraphScaleAudit`, `ConcreteGraphMessageHeightAudit`, `ConcreteGraphOutputHeightAudit` |
| Effective rational PSD descent | `RationalEffectiveDescentAudit` |
| Computed compact matching law | `RationalComputedSharpLaw.compute_correct` |
| All printed examples and additional assertions | `SupplementalManuscriptAudit`, `MixedBookSquareAudit`, `TriangleCycleFamilyAudit` |
| Bilingual proof alignment | `regularization/MANUSCRIPT-CORRECTIONS.json` and the companion files |
| Final current-source, dependency and axiom gate | `PaperIVFinalAudit`; `audit/FINAL-FREEZE-RECEIPT.json` |

The global machine takes only the graph and its signed rational weights. On
graphs whose blocks are books or triangle-free, it returns the exact rational
optimum, a rational matrix of squared coordinates, and a feasible block
assignment. The checked front end recognizes this class. A supported real PSD matrix occurs only as a
witness in correctness. No local solver, separator, decomposition, schedule,
real matrix, or input-dependent numerical height bound is supplied as an oracle.

For m original edges and input bit bound L, the dynamic-programming message denominator D
satisfies

```
0 < D <= 2^(64*(L+1)*(m+32*m^2))
den(message) divides D
```

The complete binary-time theorem includes numerator bounds, modified matching
weights, preprocessing, all local subprograms, and final output assembly. The
separate compact-law construction is effective at r=2 for rational supported
correlation matrix inputs in the block class of Corollary 5.3;
the manuscript does not claim polynomial time for that extraction.

## Evidence and immutable scope

- `audit/FINAL-FREEZE-RECEIPT.json`: aggregate result and configuration hashes.
- `audit/FINAL-ENDPOINTS.json`: exact kernel types and transitive axiom sets.
- `audit/FINAL-SOURCE-PROVENANCE.json`: every local source, object, direct import,
  compiler receipt and compiler log hash.
- `audit/final-endpoint-inventory.json`: historical identities and separate additions.
- `audit/FINAL-MANUSCRIPT-COVERAGE-20261211.md`: complete manuscript statement map.
- `FREEZE-MANIFEST.json`: immutable content inventory of the source freeze.

The English and Spanish public baseline manuscripts are preserved unchanged
under `audit/authoritative-manuscript-{{en,es}}.md`, with source commit
`7ae469a93a9990c6697fcb7516320654beb049ec`. The regularized edition precisely
states the nonnegative orthant in Lemma 2.5, uses the proved flow/cut argument
in Appendix D.1, labels the Table 1 bounds correctly, and updates the abstract,
Section 6 and both formal companions to the complete verified scope.

The private branch is `repair/paper-iv-complete-lean-20261210` in
`jtraverso/combinatorics-graph-theory-papers`. Its immutable final commit binds
the freeze manifest. Public tags, DOI records and the previous published
edition are not changed by this private formalization freeze.

## Reproduction and resumption

From this directory, with the recovered runtime and dependency cache:

```bash
python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit
python3 audit/verify_final_freeze.py
```

With a standard installation of the pinned Lean toolchain:

```bash
cd lean
lake exe cache get
lake build +PaperIVFinalAudit
```

Use one Lean compilation at a time in a memory-constrained environment.
The build reuses a receipt only when source, object and direct dependency
hashes still match. A saved object alone is never enough.

No formalization obligation remains open for this edition. The checkpoints
that predate this freeze are retained in
`audit/HISTORICAL-CHECKPOINT-BEFORE-FREEZE-20261211.md`; their historical OPEN
statuses do not describe the current gate.
""")
runtime = (ROOT / "RUNTIME.md").read_text()
runtime = runtime.split("```bash", 1)[0] + """```bash
cd lean
lake exe cache get
lake build +PaperIVFinalAudit
```

`PaperIVFinalAudit` imports the complete current audit closure. The source
configuration registers every required local module and compiles with
`-DwarningAsError=true`. The exact final receipt and endpoint inventory are
in `audit/FINAL-FREEZE-RECEIPT.json` and `audit/FINAL-ENDPOINTS.json`.

The archived direct-check receipts can be reproduced from the closure root:

```bash
python3 audit/build_selected.py --jobs 1 PaperIVFinalAudit
python3 audit/verify_final_freeze.py
```

The second route expects the pinned toolchain in
`runtime/lean-4.35.0-rc3-linux/`. All local source, object, dependency and log
hashes are checked. Existing valid receipts are reused; stale descendants
are rebuilt. The original 200 audited endpoint identities remain historical
and are distinct from the added closure endpoints.
"""
(ROOT / "RUNTIME.md").write_text(runtime)
closure_receipt = {"status": "PASS", "gate_receipt_sha256": hashlib.sha256(
    (AUDIT / "FINAL-FREEZE-RECEIPT.json").read_bytes()).hexdigest(),
    "checkpoint_sha256": hashlib.sha256(checkpoint.read_bytes()).hexdigest(),
    "runtime_sha256": hashlib.sha256((ROOT / "RUNTIME.md").read_bytes()).hexdigest()}
(AUDIT / "CHECKPOINT-CLOSURE-RECEIPT.json").write_text(json.dumps(closure_receipt, indent=2) + "\n")
print(json.dumps({"status": "PASS", "checkpoint": "CHECKPOINT.md", "runtime": "RUNTIME.md"}))
