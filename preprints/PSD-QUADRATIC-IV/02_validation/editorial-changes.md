# Reorganization around block allocation

Date: December 10, 2026. Preprint 1.0 remains a private-review manuscript.

## Deliverables

- `manuscript-en.md`: reorganized English manuscript.
- `manuscript-es.md`: complete Spanish manuscript with the same structure, mathematics, and references.
- `crosswalk.json`: old-to-new equation, result, section, figure, and reference mapping, with a detailed assembly plan.
- `restructure_en.py`: reproducible assembly from the previous English edition and the separately audited C.3/D.2 replacements.
- `editorial-checks.json`: mechanical reference and equation comparisons.
- `prepare_translation_es.py` and `translations_extra_es.py`: assembly from the approved bilingual paragraph pairs, the new appendix translations, and the newly translated prose.

The previous `preprint-1.0/` package and its frozen sources were not edited.

## Organizing changes

The title is now *Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*. The abstract and introduction lead with the two uses of the same vertex budgets. The history of the series follows the main results. The original Sections 2 and 3 form one common section, and the signed block-assignment identity and its complete justification now precede both locality statements.

The house theorem and the obstruction figure belong to the rationality section. Only the live rationality conjecture, numbered Conjecture 7.1, remains in the questions. The obsolete Conjecture B label is removed. The two figures consequently exchange their ordinal numbers. The Chernoff consequence moves out of the introduction, with its full proof retained. All clique and local-minimum arguments remain in the article. The duplicated diagonal-coupling paragraph is replaced by a reference to the complete Lemma C.1.

The final seven main sections are Introduction; Block allocation and exact locality; Rational optimization and irrational obstructions; Exact Poisson laws at matching number at most two; Retention thresholds and global consequences; Formal companion; Further questions.

## Mathematical changes requiring attention

1. **Proposition 2.7: universal rationality is local by blocks.** The forward direction uses induced-subgraph heredity, including equality of the objective values under zero extension. The converse uses the finite block-assignment maximum, now equation (2.7), and the hereditary property within every block. The edgeless graph is explicit. This is presented as a consequence of the assignment identity from Paper III, not as an independently new decomposition. It asserts rational values; it does not infer rational optimizers or a polynomial-time algorithm from universal rationality alone.

2. **Corollary 5.3: the common application is enlarged.** The permitted blocks are books (including the bridge), pentagons, and complete bipartite graphs of width two. For every real exponent at least two, the factors are respectively one third, one, and the square curve; the bridge has factor one. Exactness follows from the blockwise region. Homogeneous bounds follow because all these blocks have matching number at most two. The exact optimization assertion remains quadratic. The compact rational description remains restricted to a supplied rational matrix and exponent two.

3. **Appendix C.3: one weighted sum-of-squares identity replaces the three-gap argument.** The identity is `D(V−S)=(Dt−B)^2+2q(p−y)^2+2p(q−y)^2`. The zero-denominator case and the explicit attaining configuration are retained. Old equations C.8 and C.9 are superseded by C.7; old C.10 and C.11 become C.8 and C.9. This reduces the total number of numbered equations from 86 to 84 without deleting a mathematical conclusion. After the reported successful compilation of `HouseCertificate.house_scalar_equality_iff`, the scalar equality case is included with its short proof: axes give values at most three; positive coefficients in the identity then force the two parameters to equal `y` and determine `t`. This is uniqueness within the scalar branch, not uniqueness of a Gram realization.

4. **Appendix D.2: exact nonnegative decompositions shorten the pentagon proof.** The four-edge test uses the identity for `xF` in nonnegative slack variables and treats every endpoint with `x=0`. The full-support test uses the cyclic sum identity when all adjacent sums are at most one half, retaining the complementary case. The raw-image restriction and the convexified-image counterexample are retained.

The independent mathematical reviewer reported PASS for Proposition 2.7 and Corollary 5.3. The C.3/D.2 replacements were supplied with exact Certo generation and verification receipts. New Lean claims are not introduced in the editorial copy; the formalization lead will integrate only the verified scope after compilation.

## Reference and wording changes

The verified author email and ORCID are included, together with MSC classifications and keywords. Paper III uses the DOI identifier recorded in its release metadata alongside its public versioned GitHub source. The identifier's activation as a Zenodo deposit is not claimed: the root agent's API check returned 404. Howorka is cited directly. Schmidt replaces the unpublished local-minimum note at reference 20: the book oracle credits the three-spin calculation, explains the reversal of coupling signs, and retains a derivation covering zero coefficients, ties, and rational reconstruction. References 8, 9, and 16–18 lose the requested trailing theorem-number annotations.

The Poisson paper retains its public versioned GitHub manuscript link. Its reserved DOI is not presented as an activated public deposit. Paper IV has no DOI or public-deposit claim. The requested wording changes in the rational-law paragraph, the complete-graph transition, and Appendix B.2 are included. The acknowledgments and AI declaration remain unchanged.

## Verification scope

The mechanical comparison identifies substantive changes to numbered equation bodies only in the enlarged block-factor formula, the house certificate, and the two simplified pentagon identities. Five boxed wrappers were removed, preserving their contents; all other retained numbered equations agree with the previous version after normalization of tags and presentation whitespace. Equation and result references resolve, the bibliography has twenty entries, and the manuscript contains no obsolete Conjecture A/B labels or editorial placeholders.

The complete English and Spanish texts have 671 corresponding paragraphs. The translation reuses 600 paragraphs from the approved translation and the independently prepared appendix pairs, with new prose translated separately and display mathematics copied literally. All mathematical spans, including inline expressions and equation tags, agree in the same order in both languages. Neither text retains a boxed wrapper. PDF layout is outside this text review and remains part of the root agent's build review.
