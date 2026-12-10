# Formal compilation and scope audit

Paper IV · Private Preprint 1.0 · December 10, 2026

## Finding

**PASS for fresh compilation, portable reproduction, declaration inventory, and transitive axiom audit of the current formal snapshot.** All project modules were compiled from source. The portable reproduction began without compiled project artifacts and reused only the pinned dependency artifacts. This is new compilation evidence for the current snapshot.

The current source is [../05_formalization/source/](../05_formalization/source/). Its principal records are `SOURCE-MANIFEST.json`, `declaration-manifest.json`, and `build-receipt.json`. The portable reproduction receipt is `logs/portable-verification-receipt.json`; the build and axiom output are in `logs/build.log` and `logs/axiom-audit.log`.

The historical freeze at e021d9a remains unchanged. Its eleven mathematical source files are byte-identical in the current project. The present build configuration, audit, documentation, and seven additional mathematical modules form a new aggregate snapshot. The formal ZIP supplied with this package contains that current snapshot, rather than a nested copy of the historical archive.

## 1. Compilation and inventory

The pinned environment is Lean **4.35.0-rc3**. The Mathlib and other dependency revisions are fixed in `source/lean/lake-manifest.json`. The reproduced build checks the Lean version and dependency revisions and builds with warnings treated as errors. Its build and declaration-inspection stages returned exit code zero.

The project contains eighteen mathematical modules: eleven inherited modules, four new author modules, and three exact Certo exports. The aggregate import and audit bring the total to twenty Lean source files. The ordered declaration audit reports:

| Source layer | Named declarations | Theorems |
|---|---:|---:|
| Original eight-module companion | 155 | 117 |
| GemPolynomial | 12 | 8 |
| GemPositiveRoot | 11 | 11 |
| HouseScalar | 42 | 27 |
| HouseCertificate | 6 | 6 |
| RetentionCertificates | 13 | 12 |
| AllocationPrinciple | 8 | 5 |
| GraphAllocation | 9 | 6 |
| Certo exports | 3 | 3 |
| **Total** | **259** | **195** |

The remaining kinds are sixty definitions, two abbreviations, one structure, and one named instance. Each declaration's source, kind, layer, and transitive axioms are recorded in `declaration-manifest.json` and agree with the compiler audit.

The union of all transitive axiom closures is exactly `propext`, `Classical.choice`, and `Quot.sound`. The three exported Certo identities use only `propext` and `Quot.sound`. The mathematical source contains no admitted proofs, custom mathematical axioms, or executable `native_decide` calls.

## 2. Concrete allocation: what is now formalized

`AllocationPrinciple.lean` proves the exact first moment of the categorical endpoint indicators. That identity is derived from the finite independent distribution, not supplied as a premise. The module obtains signed deterministic selection and composes finite Poisson matching laws using the same vertex budgets. It also proves the budget inequality when different pieces have different real exponents at least two.

`GraphAllocation.lean` realizes every assignment by a matrix. For supplied supported correlation matrices and an assignment of at most one piece to each vertex, the constructed matrix is the sum of the diagonally masked local matrices and the identity on unassigned vertices. Lean proves positive semidefiniteness, unit diagonal, the graph's prescribed zeros, the squared-coordinate identity, and the exact barycenter.

The declaration `UnifiedPSD.GraphAllocation.supported_common_budget_principle` simultaneously supplies an actual feasible matrix for signed selection, a finite Poisson law with exact marginals, and matching support. For this combined declaration the supplied local marginals have the form $\rho_b(R_e^b)^2$; `AllocationPrinciple.allocatedPoissonLaw` separately handles general supplied local Poisson marginals.

The Poisson condition in the formal law is the exponential bound

$$
\mathbb E\prod_e(1+a_e\mathbf1_{e\in M})
\le\exp\left(\sum_e z_ea_e\right)\qquad(a_e\ge0).
$$

The required matrices, budgets, and local laws are explicit inputs. The recursive extraction of that family from an arbitrary graph-supported matrix is not formalized. In particular, neither universal-rationality locality nor the full graph retention theorem is assumed or asserted by these new Lean declarations. The inherited `GramSplit` module proves a genuine single-cut Gram split, which is a component of the recursive manuscript proof.

## 3. Scalar and coordinate endpoints

The gem modules prove the elimination identity, existence and uniqueness of the nonnegative polynomial root, its rational bracket, and irrationality of its scalar value. The lower bound is derived from the root equation and does not require maximality.

`HouseCertificate.lean` proves the direct weighted sum-of-squares identity for the house scalar gap. It covers every real scalar parameter $t$ and $p,q\in[0,1]$, treats the case $p+q+pq=0$, and proves that equality holds exactly at the displayed scalar parameters. The earlier `HouseScalar` module still supplies the attaining scalar value, irrationality, all five unit norms, the four nonedge orthogonalities, and the exact objective of the coordinate witness. Scalar uniqueness does not assert uniqueness of Gram realizations.

`RetentionCertificates.lean` proves the pentagon four-edge numerator identity and its nonnegative implication, including the zero-denominator boundary; the corner margin; the cyclic full-support identity and its nonnegative implication; the stronger half-cube bound; and the width-two three-column corner identity and inequality. All domain assumptions are explicit in the declarations.

These statements do not formalize the house diagonal-coupling and finite-branch reduction, the gem spectral reduction, the general capacity dual criterion, the pentagon graph classification of cases, or the continuous sparsification argument for $K_{2,m}$. Those arguments retain complete mathematical proofs in the manuscript.

## 4. Certo generation, replay, and Lean exports

The directory [../03_reproducibility/certo/](../03_reproducibility/certo/) records actual Certo generation and verification. The executable was **Certo 0.40.0**, commit **df0ec25**, using certificate schema **5**. All nine delivered specifications produced exact certificates and all nine replays returned `valid complete`.

The nine certificates cover the house gap identity and its sum-of-squares core; the pentagon corner margin, four-edge identity and nonnegative numerator; the pentagon full-support identity, half-cube inequality and sum-of-squares core; and the width-two three-column corner inequality. The initial inconclusive corner search is retained under `attempts/` and is excluded from the nine successful certificates.

The three exact generated Lean exports were compiled separately and again in the aggregate:

| Module | Exported declaration |
|---|---|
| HouseWeightedSos | `house_weighted_sos_identity_certificate` |
| C5FourEdge | `c5_four_edge_identity_certificate` |
| C5FullSupport | `c5_full_support_identity_certificate` |

Their source files are byte-identical to the Certo exports. The aggregate manifest labels them `certo_export`. The corresponding readable forms and real-domain inequalities are proved in `HouseCertificate` and `RetentionCertificates`. The supplementary SymPy checks have their own records and are not counted as Certo certificates or Lean proofs.

## 5. Reproduction and remaining scope

From `05_formalization/source/`, run:

```sh
python3 rebuild_formal.py --lake /path/to/lake --get-cache
```

The helper verifies the source files, confirms the dependency pins, rebuilds every project module, and repeats the complete declaration and axiom audit. It writes a new verification receipt and logs. A compatible toolchain is required; the helper does not install Lean. The portable rebuild recorded for this edition passed.

From the review package root, replay the delivered Certo certificates with:

```sh
python3 03_reproducibility/verify_certo.py --certo /path/to/certo
```

No new native replay or independent alternative-kernel replay was performed for the enlarged aggregate. The compilation and axiom audit are exactly the checks described above.

**Completed formal scope:** concrete finite allocation, actual supported matrix realization, signed selection, finite Poisson-law composition, heterogeneous budget arithmetic, the inherited local Gram and matching constructions, and the specified scalar and coordinate certificates.

**Remaining formalization:** the recursive graph adapter, the two unconditional graph-locality statements, the rational block-oracle algorithm, the general pair-capacity and continuous sparsification reductions, and the graph-optimum identifications for the gem and house. These are proved in the manuscript rather than admitted as Lean premises.

This report concerns the formal source and certificate evidence. Document layout, outer archive integrity, and the private review package's final inventory are recorded separately in [AUDIT.md](AUDIT.md) and `04_integrity/`. The version remains private Preprint 1.0.
