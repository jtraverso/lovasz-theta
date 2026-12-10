# Final formal-source and certificate gate

**Paper IV · Preprint 1.0 · December 10, 2026**  
**Decision: PASS for source preservation, recorded Lean evidence, and the new Certo replay.**

The publication package retains the exact formal snapshot of private review commit `f0902fa31f29138f1a987f6a084b5801ded8ec7d`. The final editorial changes do not alter its mathematical source code or certificates. This report distinguishes a new verification run from the preserved output of an earlier clean Lean build.

## Final checks performed

| Check | Result | Evidence |
|---|---|---|
| Exact comparison against the baseline Git tree | PASS | 101 files agree in size and Git blob hash: 37 portable formal files, 62 Certo files, the verifier, and the formal ZIP. Directory membership also agrees. |
| Formal source manifest | PASS | All 27 source/configuration entries and all 11 inherited mathematical source files match their SHA-256 records. |
| Formal archive | PASS | All 37 archive entries equal the corresponding delivered files. The archive SHA-256 is `ff3b9acf03822c4f304e95cb9bf736cd6e79de5aeee31d6ef851ae8036cf157d`. |
| Preserved clean Lean build | RECORDED_PASS | The original build receipt and every log hash were rechecked. All 20 project modules have actual `Built` entries; the transcript ends in successful completion. |
| Declaration and axiom audit | PASS on preserved transcript | The transcript, per-declaration JSON, and declaration manifest agree exactly: 259 declarations, including 195 theorems. |
| Dependency pins | PASS on preserved evidence | The source lock agrees with all nine revisions in the successful build receipt, including the fixed Mathlib commit. |
| Certo replay in a new isolated copy | PASS, newly executed | All nine delivered certificates returned `valid complete`; specifications and certificates match their recorded hashes. |
| Generated Lean exports | PASS | The three Certo exports remain byte-identical to the sources covered by the successful Lean build. |
| Final preservation check | PASS | Every one of the 101 files remains unchanged after replay. |

The baseline project tree is `50ba9d92b8aacce1fbbcda051c109447854795ff`. The frozen source package, its build receipt, and its logs are sufficient to identify the exact sources to which the recorded build applies. The historical freeze at `e021d9a07d8877775e5d14f44e0266e578368bad` remains provenance; the current formal ZIP is the later, explicitly identified snapshot.

## What the Lean evidence establishes

The preserved build used Lean **4.35.0-rc3** and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. It started without compiled project artifacts, reused pinned dependency artifacts, rebuilt every project module, and treated warnings as errors. The transitive axiom union is exactly `propext`, `Classical.choice`, and `Quot.sound`. The inventory comprises 195 theorems, 60 definitions, two abbreviations, one instance and one structure.

The formal source has 18 mathematical modules, plus the aggregate and audit modules. The mathematical layers contain 220 inherited declarations, 36 declarations in four added author modules, and three direct Certo exports. The sources and logs remain unmodified, including historical execution paths recorded inside the original receipts.

The final local gate verifies this evidence rather than claiming another local Lean build. The temporary runtime that held the pinned compiler and dependency cache was replaced during this session. An additional successful local execution had been observed before that replacement, but its extra logs were not recovered and are not used as independent evidence here. The retained source-bound clean-build receipt remains the auditable basis. A new pinned-toolchain build is a separate GitHub CI gate before a public tag or release; its future outcome is not predeclared by this report.

## Mathematical boundary

`GraphAllocation.supported_common_budget_principle` constructs an actual supported PSD correlation matrix and a finite Poisson matching law from supplied local matrices, budgets and laws. The recursive extraction from an arbitrary graph matrix is outside this formal development. Proposition 2.7, Theorem 2.8, and the global reductions for the gem, house, pentagon and width-two family retain their manuscript proofs.

The Certo certificates concern the delivered algebraic identities and nonnegative polynomial expressions. The three exported identities are compiled in the recorded Lean build; the authored modules handle the stated domain inequalities and degenerate cases. Neither Certo nor the declaration count certifies the entire paper. There is no new native or alternative-kernel replay.

## Records

- [Final gate receipt](FORMAL-FINAL/FORMAL-FINAL-RECEIPT.json)
- [File-level comparison](FORMAL-FINAL/FORMAL-FINAL-INTEGRITY.json)
- [New Certo replay](FORMAL-FINAL/FORMAL-FINAL-CERTO.json)
- [Certo transcript](FORMAL-FINAL/certo-replay.stdout.log)
- [Baseline Git entries](FORMAL-FINAL-BASELINE.json)
- [Reproducible final-check script](verify_formal_final.py)
- [Preserved build receipt](../05_formalization/source/build-receipt.json)

The final-check script takes the package, baseline list, installed Certo executable and output directory as explicit arguments. It does not install software, run Lean, alter the frozen sources, or modify a remote repository.
