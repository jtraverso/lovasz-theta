# Paper IV — formal companion to Preprint 1.0.2

**Preprint 1.0.2 · December 19, 2026.**

**Formal freeze verified.** The selected audit, complete declaration export, and independent public-import client pass on the pinned sources. The receipts below identify their exact scope and artifacts.

This edition covers the proved statements of the bilingual manuscript, including the auxiliary structural assertions in Section 7. The nonnegative-orthant wording of Lemma 2.5 and the flow-and-cut proof in Appendix D.1 follow the verified closure edition. The historical public manuscript remains archived unchanged.

## Exact evidence

The selected audit checks **625 named endpoints** (**541 theorems**, **84 definitions**) in a dependency closure of **1017 local Lean modules**. The original **200** endpoints retain their historical identities; the additional **425** are recorded separately. These counts describe named interfaces and include reused material. They are not counts of independent new mathematical theorems.

The exhaustive kernel catalog contains **35526 declarations**, including **24464 declarations of theorem kind** and **24774 proposition-valued declarations**. Of the latter, **18513** are public and **6261** are private. The catalog includes full kernel types, universes, direct dependencies, transitive axioms, source-module ownership, and visibility. The export scope comprises 1129 local source modules, including reused libraries and generated helpers.

Every checked proof is safe and total. The permitted transitive axioms are exactly the subset of `propext`, `Classical.choice`, and `Quot.sound` recorded by its receipt. Source scans reject `sorry`, `admit`, and added `axiom` declarations. The receipts bind sources, compiled objects, direct dependencies, the compiler, and the pinned package versions.

Four modules, `BinaryOddMincut`, `BinaryTerminalMincut`, `BinaryRecursiveEval`, and `BinaryRecursiveInvariant`, adapt Lean code from [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`; upstream authors: OpenAI; Apache License 2.0). Each carries the upstream authorship and license notice in its source header.

- [Selected audit receipt](source/audit/FINAL-FREEZE-RECEIPT.json)
- [Exact selected endpoint types](source/audit/FINAL-ENDPOINTS.json)
- [Manuscript public-export receipt](source/audit/MANUSCRIPT-EXPORT-RECEIPT.json)
- [Complete manuscript API after public import](source/audit/export/MANUSCRIPT-EXPORTED-API.md)
- [Source and dependency provenance](source/audit/FINAL-SOURCE-PROVENANCE.json)
- [Full proof index](source/audit/export/THEOREMS.md)
- [Machine-readable proof index](source/audit/export/all-proofs-index.jsonl)
- [Complete kernel catalog: verified part index](source/audit/export/catalog-parts.json)
- [Exhaustive export verification](source/audit/export/EXPORT-VERIFICATION.json)
- [Independent public-import client](source/audit/export/public-client-receipt.json)
- [Reproduction guide](source/README.md)

## Public import and complete export

The public entry point is `import PaperIV`. An independent Lean client imports this module and checks the exact kernel type of every public proposition-valued declaration in the catalog. The catalog also records private declarations, whose original visibility is preserved. The complete list is read from the Lean environment; it is not inferred from a search for the words `theorem` or `lemma` in source text.

The complete catalog is stored in verified binary parts. From the closure directory, `python3 audit/assemble_export_catalog.py` reconstructs the exact compressed catalog and verifies its hash.

The source project uses Lean's legacy module format. A consumer should use the same format when importing `PaperIV`; it should not prepend the new `module` command. The exporter and the public client are separate tools. The Lean source files retain the proof terms; the catalog provides their exact declaration interfaces and audit metadata.

## Computational interpretation

`BinaryGraphOptimizer.run` acts on a finite binary word encoding the graph adjacency matrix and its signed rational edge weights. When every block is a book or triangle-free, `run_correct` identifies the returned optimum, rational squares, and feasible block assignment. The `checked` front end recognizes that class before returning a success tag. The real supported correlation matrix is an existential witness in the conclusion. The program does not construct that real realizing matrix.

`run_computes` supplies a concrete polynomial binary-machine implementation, and `run_tm2` transports that implementation to Mathlib's `Turing.TM2ComputableInPolyTime` class. The preprocessing, book routine, exact weighted matching, allocation, and reconstruction are all instantiated. The theorem has no local optimizer, separation oracle, schedule, numerical height bound, or real matrix as input. For Proposition 3.2, the book oracle also has its own proof in Mathlib's `Turing.TM2` model through the `PolyComputes` programs of openai/math: `BinaryBookPadded.run_computes` gives its polynomial-time computability, and `BinaryBookPadded.run_realized` shows that, on the binary encoding of rational book data, its output records one pair of the two-padded coordinates realized by a supported correlation matrix that attains the maximum of the book objective.

For the block class of Corollary 5.3, at $r=2$ and for a rational supported correlation matrix, the effective compact-law construction computes rational coefficient tables. Its input consists of rational matrix entries, not an arbitrary vector of squared entries. The companion verifies computability of this extraction without bounding its running time.

## Mathematical optimization and retained height bounds

The new scale estimate counts local values using an auxiliary hub parent. It leaves the actual parent in the dynamic program and the optimizer itself unchanged. For each block sent to the book routine, including $B_0=K_2$ when applicable, write $\ell_B=|V(B)|-2$ and $e_B=2\ell_B+1$. The candidate budget is

$$
C_B=4\left(1+\ell_B+\binom{\ell_B}{2}\right),
\qquad 2C_B=e_B^2+7.
$$

Let $T(G)=m+\sum_B C_B$, where the sum is over those book blocks and $m=|E(G)|$. The disjointness of block edge sets yields $2T(G)\le m^2+9m$. The common denominator is formed from input weights and the values in the auxiliary hub tables. Every actual precomputed local value belongs to this set, even though its selected vertex set may use a different parent.

The new audited interfaces are `BookValueScale.constants_card_sharp`, `GraphBlockEdgeBudget.book_edges_card`, `ConcreteGraphScale.candidateBudget_double_le`, `denominator_candidate_budget`, and `denominator_budget_sharp`. The latter estimate is transported to the actual execution by `ConcreteGraphExecutionScale.trace_uniform_denominator_sharp` and `optimize_value_denominator_sharp`. If every book block has at most $k$ edges, `candidateBudget_bounded_books` also gives $T(G)\le m+4km$.

The sharper denominator estimate is separate from the conservative numerator-height estimates already used by the binary implementation. Define

$$
H_{\mathrm{old}}=64(L+1)(m+32m^2)+m+L.
$$

For a reduced rational $q$, `BitsBound q h` means that both $|\operatorname{num}(q)|$ and $\operatorname{den}(q)$ are at most $2^h$. The existing statements `ConcreteGraphMessageHeight.trace_bits` and `modified_weight_bits` retain the exponents $H_{\mathrm{old}}$ and $H_{\mathrm{old}}+2$, respectively. These height bounds continue to support the binary-machine theorem, while the new estimate controls the common denominator more precisely. All 606 historical endpoint types and axiom sets are preserved.

## Statement map

The Lean companion verifies the proved mathematical statements of this paper, from supported PSD matrices and the canonical blocks of a finite simple graph to the locality, optimization, and retention conclusions. It includes the recursive block extraction, both directions of the locality theorems, the exact rational optimizer with a polynomial bound on binary running time, the irrational graph optima, the powered retention curves, and the auxiliary claims in the examples and appendices. Table 2 lists the main endpoints. Declaration names have prefix `UnifiedPSD.`.

**Table 2. Main results in the formal companion.**

| Mathematical result | Lean declaration or module | Formal statement |
|---|---|---|
| Allocation and composition | `GraphAllocation`; `MatchingGenerating`; `GraphPoissonAllocation`; `GraphHomogeneousAllocation` | Supported matrix realization, signed deterministic selection, exact matching marginals, and product and homogeneous bounds for the same finite law |
| Recursive PSD extraction | `GraphBlockExtraction.exists_block_psd_decomposition`; `exists_block_adapter` | Every supported correlation matrix supplies its PSD pieces and diagonal budgets on the canonical blocks, including singular and zero-budget cases |
| Rationality locality | `GraphRationalityInduced.universallyRational_iff_induced_blocks` | Proposition 2.7 for the actual induced blocks of any finite graph |
| Retention locality | `GraphLocalityTheorems.heterogeneous_retention_iff_induced`; `kappa_eq_min_induced_blocks` | Theorem 2.8 with independent block exponents and Corollary 2.9 |
| Book oracle and lift | `BookRationalOracle`; `BookRealOracle`; `BookElliptopeHull`; `BookSemidefiniteLift` | The exact signed support formula, rational attaining squares, the convex hull identity, and its quadratic-size semidefinite lift |
| Global rational optimization | `BinaryGraphOptimizer.run_correct`; `run_computes`; `run_tm2`; `checked_correct` | On graphs whose blocks are books or triangle-free, the concrete optimizer receives only the graph and its rational weights, computes an optimum and realizing rational squares, and has polynomial binary running time |
| Chordal boundary and irrational obstructions | `GraphChordalRationality.chordal_four_conditions`; `GraphGemRationality.phi_integer_witness`; `GraphHouse.phi_integer_witness` | The chordal classification and the exact weighted optima of the graph witnesses |
| Pair capacities and dual tests | `GraphPairCapacity.graph_poisson_iff_pair_capacities`; `PairPackingDual`; `PairDualBinary` | The complete finite criterion, attained duality, and the binary and mass tests |
| Square curve and threshold | `GraphC4.kappa_square_two`; `C4CurveTheorem`; `C4ThresholdEnclosure` | The sharp quadratic factor, the full powered curve, all maximizing regimes, and the rational enclosure of the contact threshold |
| Exact block families | `GraphPentagon`; `GraphK2m`; `RankTwoBlockRetention`; `GraphCliqueArithmetic` | The pentagon, width-two, matching-number-two, and clique-block conclusions |
| Local minima and concentration | `LocalMinimumTheorem`; `LocalMinimumRetention`; `PoissonChernoff` | The actual finite matching law, exact marginals, instance retention bounds, and the stated concentration inequality |
| Thresholds and global laws | `GraphFullThreshold`; `GraphClassThresholds`; `GraphCommonBlockTheorem` | Finiteness and attainment of retention thresholds and the sharp homogeneous laws on the assembled class |
| Effective compact law | `RationalComputedSharpLaw.compute_correct` | For the block class of Corollary 5.3 at $r=2$, computed rational local tables and a compact matching law from a rational supported correlation matrix |
| Auxiliary examples and discussion | `SupplementalManuscriptAudit`; `MixedBookSquareAudit`; `TriangleCycleFamilyAudit` | The printed examples, wheel structure, infimum bounds, and the universal triangle-cycle family, including its conditional consequence under Conjecture 7.1 |

On the recognized class of graphs with book or triangle-free blocks, the optimizer transports rational squared coordinates and a feasible assignment of vertices to blocks. A real supported PSD matrix appears as an existential witness in its correctness theorem. The `checked` front end verifies membership in this class before returning a success tag. The local book routine applies unchanged to selected induced subgraphs by setting all other objective weights to zero, so the same argument covers negative weights. The triangle-free routine is a concrete exact weighted-matching algorithm; it receives no optimization or separation oracle.

The arithmetic proof uses one positive integer denominator for all dynamic-programming messages. If $m$ is the number of edges and $L$ bounds the binary lengths of the original rational weights, the formal construction gives

$$
0<D\le 2^{64(L+1)T(G)}\le 2^{32(L+1)(m^2+9m)},
\qquad \operatorname{den}(M)\mid D
$$

for every intermediate dynamic-programming message $M$. Bounds for numerators, modified weights, internal matching computations, and output coordinates are proved separately. The final computational theorem is a bound on a binary Turing machine, with all local routines and graph preprocessing instantiated.

