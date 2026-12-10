# Paper IV Preprint 1.0 — independent final text audit

Date: December 10, 2026. Scope: the assembled English manuscript and both current formal companions in `preprint-1.0/`. This report does not describe a Lean rebuild or a visual PDF inspection.

## Result

**PASS for the audited text. No blocking defect found.** Final PDF layout remains subject to visual inspection.

## Internal references and numbering

- The manuscript has 86 distinct numbered equations, with no duplicate tags. Every parenthesized equation reference detected resolves to an existing tag.
- The new main-text result is **Proposition 6.7**, and references in Corollary 6.8, §8.2, and Appendix D consistently use that type and number.
- Proposition 8.1 is consistently the house theorem; Appendix C explicitly proves it. Lemma C.1 and Proposition C.2 supply the support and branch reductions. All references to (C.1)–(C.11) and (D.1)–(D.9) resolve.
- The apparent reference to “Theorem 3.2” concerns source [12], not an incorrectly named internal Lemma 3.2. The remaining unnumbered matches “Theorem 1” and “Theorem 3” also belong to bibliography descriptions.

## Mathematical-status consistency

- Abstract, §6.6, Proposition 6.7, Table 1, and §8.2 agree that `kappa_r(C5)=1` for `r>=2` and `kappa_r(K_(2,m))=kappa_r(C4)` for `m>=2`.
- The corresponding full-retention thresholds are two and `r0(C4)`. Neither family is still described as unresolved.
- The universal triangle-free interval remains `r0(C4) <= rP <= 4`; it is explicitly left open.
- The raw-image qualification is explicit before Table 1. Appendix D supplies the convexified C5 counterexample, preventing an accidental extension to the convexified domain.
- The house has the exact value `20-12*sqrt(2)` throughout. Conjecture B is refuted, the right sandwich inclusion is strict, Conjecture A remains open, and the wheel remains open. No stale assertion of house rationality being unresolved remains.
- Minimal induced obstructions are asserted only for the long-house family, and only conditionally on Conjecture A.

## Formal boundary and companions

- Section 7 lists completed formal components and places the graph reductions, general LP, powered curve and further retention results in the manuscript's proof scope.
- No new C5 or K_(2,m) formalization is claimed. The house claim is the scalar maximum and explicit coordinate identities, not a formal graph-level optimum theorem.
- Every specific Lean declaration named in the manuscript (10 occurrences) and either current companion (19 occurrences each) is present in the frozen aggregate declaration manifest.
- The companion layer counts agree: 155+12+11+42=220 named declarations and 117+8+11+27=163 theorem declarations.
- Both companions give the same 42 mathematical spans and the same code spans, in the same order.
- Both current companions use the full author name **Juan Pablo Traverso Gianini**, Preprint 1.0, and December 10, 2026.
- The reproduction instructions consistently start in `source/lean`, build the original modules, return to `source`, then run the addendum builder. All three explicit source file paths checked exist.
- The provided frozen ZIP is present and has SHA-256 `5ba5ab7ef64e727e27370347034762e65cdd522e77f268ed2edae15ff3dc9218`, matching the recorded freeze.
- The companions distinguish the December 9 compilation from the December 10 source/log/hash review and explicitly say Lean was not rerun on December 10.

## Files and bibliography

- Both figure paths in the English manuscript exist in the package.
- Bibliography numbering remains 1–20 and current citations retain the original source destinations. No new DOI or public publication URL was invented for Paper IV.
- The current manuscript and companions distinguish this private review candidate from a public deposit.

## Limits of this audit

This is a textual consistency and file-reference review. It does not replace the separate mathematical audits, the frozen source audit, or visual inspection of the final PDFs. No manuscript, companion, or frozen source was modified during this audit.
