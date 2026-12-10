# Paper IV · Preprint 1.0 · Final editorial and publication metadata

December 10, 2026. **Status: PASS.**

The four documents are prepared for Preprint 1.0 with the officially reserved DOI **10.5281/zenodo.25058093**. DOI activation is not asserted by this preparation record. The coordinating task controls the deposit and public repository write.

## Publication metadata

Both manuscripts and both formal companions now carry the author's email and ORCID, the December 10 date, the reserved DOI, and the repository link to `https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV`. The existing MSC classifications and keywords were retained in the manuscripts and copied to the companion headers. Current private-review designations were removed. The historical source commit remains as provenance.

The manuscripts retain portable relative links to their respective companions and the included Lean source README. The PDF builder converts each companion Markdown target to its PDF while preserving the directory prefix. Both relative destinations exist in the package. The DOI and repository PDF annotations have the intended destination strings.

## Final editorial adjustments restored from the durable baseline

- The orphan Remark 5.7 is unnumbered in both languages; subsequent statement and equation numbers remain unchanged.
- Lemma 2.6 and Theorem 2.8 explicitly state that their graph blocks assign each edge to exactly one block. The complete general statement and proof of Theorem 2.2 remain byte-identical to the baseline.
- The proof of Proposition 3.6 displays the existing house sum-of-squares identity without a new number and handles the zero-budget case. The original numbered equation (C.7) is unchanged.
- Section 7.2 attributes the bipartite bound to the square and Theorem 4.6.
- The reference locator notes in [5] and [11] were removed from the bibliography and retained in the body. Article titles are upright and journal or proceedings names italic where appropriate.
- Reference [18] gives *Mathematical Programming* **210**(1) (2025), 761–792, DOI `10.1007/s10107-024-02178-w`, with the fixed arXiv version retained. These details were checked against the [Springer journal page](https://link.springer.com/article/10.1007/s10107-024-02178-w) and the [author's Stanford publication list](https://theory.stanford.edu/~jvondrak/publications).

After the executor reset, the sources were reconstructed from the durable package fixed at `f0902fa31f29138f1a987f6a084b5801ded8ec7d`; the immutable recovered package was preserved. `apply_final_metadata.py` records the complete reproducible source transformation.

## Preservation and audit

The manuscripts contain **1,482 ordered mathematical expressions each**, and their lists are identical. The companions contain **66 each**, also identical. The 676 manuscript paragraph blocks and 71 companion paragraph blocks agree between languages, with no mathematical mismatch by paragraph.

All **84 numbered equation blocks** are byte-identical to the baseline. The protected equations (2.5), (3.7), (4.12), and (B.3) have no stray Markdown asterisks. The formal-scope paragraph for Proposition 2.7 and Theorem 2.8 is unchanged. No Lean source or certificate was modified.

The four PDF builds and final rendered review passed. They have **48/50 manuscript pages** and **5/5 companion pages**. The builder's companion-only pagination rule keeps brief introductory sentences with their following display; this changes no source mathematics. `PUBLIC-PDF-REVIEW.json` records current hashes and exact visual coverage. This editorial record makes no claim of a new Lean compilation.
