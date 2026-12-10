# Paper IV · Preprint 1.0 · Final internal audit

**Decision: PASS for the mathematical, editorial and source-integrity gates below.**  
**Date: December 10, 2026.**  
**Publication state: release ready; the actual public commit and tag belong to the separate release receipt.**

This is the final review of *Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*. The version remains **Preprint 1.0**. The audited baseline is `f0902fa31f29138f1a987f6a084b5801ded8ec7d`. Final changes clarify hypotheses, expose the house certificate in the main argument, complete editorial cleanup and add the officially reserved DOI. The frozen mathematical source and its formal archive remain unchanged.

The DOI **10.5281/zenodo.25058093** is officially **reserved**, with a saved Zenodo draft. Registration and activation await publication of that deposit. Repository publication, fresh public CI, tagging and any Zenodo publication are separate events; this audit does not predeclare their outcomes.

## 1. Gate summary

| Gate | Result | Evidence and scope |
|---|---|---|
| Final mathematical corrections | PASS | No correction required in the reviewed identities or results. The requested edge-disjoint block hypotheses are explicit. |
| Gem and chordal boundary | CERT | Full written review of Appendix A and Theorem 3.5; 32 exact checks rerun against the final manuscript. |
| Square analytic curve and threshold | CERT | Complete analytic deduction of Theorem 4.7, including existence, uniqueness, continuity and boundary cases. |
| Rational threshold computation | PASS | Exact rational checker rerun; generated certificate equals the delivered certificate byte for byte. |
| Local-minimum law and clique constants | CERT | Proposition 5.2 and Corollaries 5.4–5.5 reviewed with their precise hypotheses and public primary dependency. |
| Explicit house witness | PASS | 21 exact radical and rational checks rerun in an isolated copy. |
| Certo certificates | PASS, new replay | All nine certificates returned `valid complete` in the final isolated-copy replay. |
| Lean build evidence | RECORDED_PASS | The source-bound clean build and portable audit are preserved and revalidated by hashes and transcript content. A new local build is not claimed by this final gate. |
| Frozen formal source integrity | PASS | 101 files agree with the exact baseline Git blobs; all 37 formal archive entries agree with their delivered sources. |
| Bilingual mathematics and equation preservation | PASS | 1,482 identical ordered expressions per manuscript, 66 per companion; all 84 numbered equations unchanged from baseline. |
| Four document builds and page geometry | PASS | 48/50 manuscript pages, 5/5 companion pages; no overfull boxes, undefined references or missing characters. |
| Final rendered review | PASS | All 108 pages inspected in contact sheets and 29 pages inspected enlarged. |
| DOI reservation | PASS | Official saved reservation, explicitly distinguished from an active public deposit. |

**CERT** identifies a checked written argument or an exact mathematical computation, as specified in its report. It does not label every argument as Lean-formalized. **RECORDED_PASS** identifies preserved, source-bound execution evidence; it is distinct from a newly executed build. Archive extraction and public CI have their own execution receipts and are completed as publication gates.

## 2. Mathematical review and final changes

The shared allocation construction remains the organizing principle. Section 2 derives signed selection and matching-law composition from the same vertex assignments and PSD budgets. Proposition 2.7 states universal-rationality locality as a consequence of the assignment identity in Paper III. Theorem 2.8 gives the product of blockwise admissible factor intervals with exponents at least two. The final statements of Lemma 2.6 and Theorem 2.8 explicitly require each edge to belong to one block; the more general composition theorem is unchanged.

The full gem review checks the spectral reduction of an arbitrary Gram representation, the zero-eigenvalue case, the singular Schur complement, the uniform upper bound, attainment, root uniqueness and the irrational-value argument. The scalar Corollary A.2 follows from the nonnegative polynomial root alone, without a maximality hypothesis. The chordal review checks the 2-tree argument, first nonbook insertion, induced obstructions, the K4 witness and transfer by zero weights. It uses the previously reviewed book oracle for the positive implication, without claiming a second full review of that oracle here. The final exact checker reports 32 PASS; the audited proof sections have unchanged hashes.

The retention review covers the full analytic proof of Theorem 4.7, not only its numerical formula. It checks the raw-image reduction, the smaller root, the reparameterization, the unique interior contact, the critical-point count and strict growth up to full retention. The rational checker certifies

$$
2.457914286470267<r_0(C_4)<2.457914286470268.
$$

Its series remainders and interval arithmetic are exact. The global conclusion also uses the analytic maximum argument; it is not inferred from numerical sampling.

The review of Proposition 5.2 verifies the exact exponential-race marginals, affine compression, conditional independence and read-two inequality, including zero-rate and zero-competition cases. Degree budgets enter only when deducing the uniform factor. The complete-graph constants were checked against the public `v1.0` manuscript of *Poisson bounds for marked matchings and the optimal retained mass*. Its stated common-test-mean hypothesis applies to the uniform marginals used here. Clique monotonicity and block locality then give Corollary 5.5.

The house identity remains exactly

$$
D(V-S)=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

It is now visible in Proposition 3.6 without changing its numbered occurrence (C.7). The degenerate case and attaining Gram configuration remain in Appendix C. The graph reduction is a written proof; scalar equality does not assert uniqueness of a Gram representation. The pentagon and width-two arguments retain their prior exact identities and complete case distinctions. Historical independent reviews are retained under `prior-review/`, with their numbering and scope identified.

Detailed evidence: [gem and chordal review](GEM-CHORDAL-REVIEW.md), [32 exact checks](GEM-CHORDAL-EXACT.json), [retention analytic review](RETENTION-ANALYTIC-REVIEW.md), [retention proof-section hashes](RETENTION-ANALYTIC-EVIDENCE.json), [threshold replay](RETENTION-C4-EXACT.json), and [house replay](HOUSE-FINAL-EXACT.json).

## 3. Formal source, Certo and the Lean boundary

| Mathematical source layer | Named declarations | Theorems |
|---|---:|---:|
| Eleven inherited mathematical modules | 220 | 163 |
| Four added author modules | 36 | 29 |
| Three direct Certo exports | 3 | 3 |
| **Aggregate** | **259** | **195** |

The source package has 37 files, including 20 Lean modules: 18 mathematical modules and two aggregate/audit modules. The manifest binds 27 source and configuration files. The exact transitive axiom union is `propext`, `Classical.choice` and `Quot.sound`.

The preserved build used Lean **4.35.0-rc3**, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`, and fixed revisions of its other dependencies. Its receipt records a clean project build, reuse of pinned dependency artifacts and warnings treated as errors. The final gate rechecks every associated log hash, all 20 `Built` entries and every declaration's axiom list. The successful baseline clean-build evidence is intact and applies to the exact delivered sources. This final integrity gate revalidates that execution evidence; public CI supplies a separate fresh-build gate before tagging.

The nine Certo specifications and certificates were replayed anew after recovery, in an isolated copy. All passed and all delivered bytes remained unchanged. The three generated Lean identity exports equal the files compiled in the preserved build. The original formal freeze `e021d9a` remains historical provenance; the present formal archive is the later `f0902fa` snapshot, whose SHA-256 is `ff3b9acf03822c4f304e95cb9bf736cd6e79de5aeee31d6ef851ae8036cf157d`.

`GraphAllocation.supported_common_budget_principle` builds a supported PSD matrix and a Poisson law from supplied local matrices, budgets and local laws. Recursive extraction from an arbitrary graph matrix is not formalized. Proposition 2.7, Theorem 2.8 and the global graph-to-scalar or graph-to-capacity reductions retain their written proofs. No new native or alternative-kernel replay is claimed.

Evidence: [final formal gate](FORMAL-FINAL-REVIEW.md), [machine-readable receipt](FORMAL-FINAL/FORMAL-FINAL-RECEIPT.json), [new Certo replay](FORMAL-FINAL/FORMAL-FINAL-CERTO.json), [file comparison](FORMAL-FINAL/FORMAL-FINAL-INTEGRITY.json), [preserved build receipt](../05_formalization/source/build-receipt.json), and [declaration manifest](../05_formalization/source/declaration-manifest.json).

## 4. Bilingual documents and final layout

| Document | Pages | Mathematical expressions | Numbered equations |
|---|---:|---:|---:|
| English manuscript | 48 | 1,482 | 84 |
| Spanish manuscript | 50 | 1,482 | 84 |
| English formal companion | 5 | 66 | 0 |
| Spanish formal companion | 5 | 66 | 0 |

The manuscripts have two figures and two tables. The bilingual ordered expression lists and paragraph-level mathematical contents agree. All numbered equation blocks remain identical to the baseline. Protected equations (2.5), (3.7), (4.12) and (B.3) contain no stray export asterisks. The old numbered retention remark is unnumbered, and §7.2 explicitly attributes the bipartite upper bound to C4.

The four final builds preserve every source expression in TeX. The figures use vector PDF inputs. Their logs report no overfull boxes, undefined commands, undefined references or missing characters. Page-boundary and replacement-character checks pass across all 108 pages.

The visual review inspected every page through contact sheets and 29 pages at enlarged resolution: ten English manuscript pages, nine Spanish manuscript pages and every page of both companions. It covers title metadata, the added hypotheses and house identity, the formal-scope table, companion links and bibliography. The contact review also covers both figures, captions and unchanged appendices. No clipping, overlap, missing glyph, displaced caption or accidental blank page was found in that coverage. Contact-sheet coverage is not represented as enlarged review of every page.

Current evidence: [editorial changes and metadata](PUBLIC-METADATA-DELTA.md), [rendered PDF review](PUBLIC-PDF-REVIEW.md), [bilingual check](editorial-checks.json), [companion check](COMPANION-REVIEW.json), [English visual receipt](PDF-VISUAL-EN.json), [Spanish visual receipt](PDF-VISUAL-ES.json), [geometry check](PDF-BOUNDARIES.json), and the four build receipts in `layout/`.

## 5. References, accessibility and publication state

The bibliography has twenty entries. The final revision removes residual locator notes in [5] and [11], uses the series' title/journal typography, and supplies the journal details in [18]. The Schmidt credit, original Howorka reference and public versioned dependencies remain. A scan of delivered Markdown, TeX, JSON, CFF and Python files found no active URL to the private repository. Historical commit identifiers and original execution paths remain provenance; reproducing the delivered package does not require private repository access.

The title metadata and `CITATION.cff` contain the official reserved DOI and the public repository destination `preprints/PSD-QUADRATIC-IV/` in `jtraverso/lovasz-theta`. The manuscript companion links are portable relative links. The distribution destination follows the series convention: `distributions/PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.zip`, containing `psd-quadratic-paper-iv-v1.0/`.

The [Zenodo reservation receipt](ZENODO-DOI-RESERVATION.json) records a saved official reservation and expressly does not claim registration or publication. The public commit, CI result, archive-extraction verification and tag are recorded in the separate publication/distribution receipts. This package-level audit is the release-ready input to those actions.

The remaining graph-rationality conjecture, the wheel case, the universal triangle-free threshold and the general recursive Lean adapter are open research directions. They are disclosed limitations of scope, not unresolved failures of the checks above. The earlier review response and audit are retained as historical records under `prior-review/F0902FA-*`; their private-review status and earlier expression counts do not describe this final edition.
