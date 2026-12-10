# Paper IV formal sources — private Preprint 1.0

This snapshot contains the finite allocation construction, its realization by supported positive semidefinite correlation matrices, the local square and book laws, and exact scalar certificates for the gem, the house, and the retention calculations.

The current development has **259 named declarations, including 195 theorems**. The 220 inherited declarations remain present. The additional mathematical modules contribute 36 declarations, including 29 theorems; three further theorems are the direct Lean exports of the verified Certo identities. The complete declaration list and transitive axiom closures are in `declaration-manifest.json`.

## Mathematical scope

`AllocationPrinciple.lean` proves the first moment of the actual categorical endpoint indicators, signed selection, heterogeneous power budgets, and composition of finite Poisson laws with the same budgets. The first-moment identity is proved; it is not an input assumption.

`GraphAllocation.lean` constructs the matrix belonging to each assignment by diagonal masking. It proves positive semidefiniteness, unit diagonal, the required graph zeros, the squared-coordinate identity, and its barycenter. Its `supported_common_budget_principle` gives both a feasible matrix for signed selection and a finite Poisson law with exact marginals and matching support. Its inputs are an explicit finite family of supported correlation matrices, vertex budgets, and local matching laws.

The extraction of that family from an arbitrary graph-supported matrix by recursive block splitting is **not formalized in this snapshot**. Neither unconditional universal-rationality locality nor the full graph-level retention theorem is asserted by the new Lean statements. The manuscript proves the recursive adapter and those graph-level results. The inherited `GramSplit` module proves an actual single-cut projection split.

`HouseCertificate.lean` replaces the multi-step scalar upper bound by one polynomial sum-of-squares identity. It also proves that equality in the scalar problem holds exactly at the stated three scalar parameters. This is not a uniqueness theorem for Gram realizations. The graph-to-scalar reduction for the house remains in the manuscript.

`RetentionCertificates.lean` checks the pentagon numerator identity, its zero-budget boundary case, the corner margin, the full-support identities and half-cube bound, and the width-two three-column inequality. It does not assert the complete graph or matching-law reductions from these inequalities.

`HouseWeightedSos.lean`, `C5FourEdge.lean`, and `C5FullSupport.lean` are the three exact Certo-generated Lean exports. Their layer is recorded separately as `certo_export`. Their proofs use only the standard `propext` and `Quot.sound` axioms; the complete current development uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

The toolchain is Lean **4.35.0-rc3**. Mathlib is fixed at `c55e6e786f49471c72fbddbec5415808896aec1e`, and `lean/lake-manifest.json` fixes the remaining dependencies. No toolchain, dependency cache, or compiled binary is included here.

From this directory, run:

```sh
python3 rebuild_formal.py --lake /path/to/lake --get-cache
```

Omit `--lake` when the correct `lake` is already on `PATH`. Omit `--get-cache` when the pinned dependency artifacts are already available. The script verifies source hashes, checks the Lean version and dependency revisions, builds every module with warnings treated as errors, repeats the declaration audit, and writes `verification-run/verification-receipt.json` plus its logs. It does not install Lean.

The equivalent direct build, after fetching the required Mathlib cache, is:

```sh
cd lean
lake build
lake env lean -DwarningAsError=true ReleaseAudit.lean
```

The default targets in `lakefile.toml` are `UnifiedPSD` and `PaperIVAddenda`. The second library declares every addendum and the current audit as roots. `cache-modules.json` records the selected Mathlib imports used by the helper, avoiding an unnecessary full-library cache download.

## Provenance and integrity

The eleven inherited mathematical source files are byte-identical to the formal freeze at commit `e021d9a07d8877775e5d14f44e0266e578368bad`. The historical freeze is unchanged. This is a new aggregate snapshot: its build configuration, audit, documentation, and additional modules are current, so no claim is made that all files of the older archive are identical.

`SOURCE-MANIFEST.json` identifies the reproducible source files. `build-receipt.json` and `logs/` record the current build and the reproduction check from a clean copy of this portable package. All project modules were compiled from their sources; pinned Mathlib dependency artifacts were reused. There was no new native or independent external kernel replay.
