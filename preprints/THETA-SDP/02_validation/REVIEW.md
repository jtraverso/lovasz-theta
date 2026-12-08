# Draft 0.9 — editorial review and release checklist

Current English Markdown: [manuscript](../01_manuscript/theta-sdp-note-en.md). This review supersedes the historical 0.1 validation note, which remains available in Git history.

- [x] Correct display-math delimiters for (3.5) and (6.9a).
- [x] All 68 equation tags occur in display math, in their original order; equation contents unchanged.
- [x] Remove draft-history phrasing and repeated defensive sentences; introduce PSD and use a Greek slack parameter.
- [x] Condense the explanation of the scope of formal verification in Appendix A; preserve the acknowledgment and AI disclosure.
- [x] All 137 distinct declarations in Table A.1 match `ThetaSDP/Audit.lean` at the certified source 9c2bcd720c509b1bf6e27fb1ae47b89ab9618e06. [Full CI PASS](https://github.com/jtraverso/lovasz-theta/actions/runs/48087301623); exactly propext, Classical.choice, Quot.sound.
- [x] Bibliography unchanged: 23 references. Acknowledgments unchanged.
- [x] Title in manuscript and repository's paper README: Robust positive semidefinite completion: compatible reserves and attained duality in Lean.
- [x] DOI reservation recorded: 10.5281/zenodo.24973117.
- [ ] Actual Pandoc/LaTeX rendering and PDF inspection at final release; the current check is structural, not a typesetting build.
- [ ] Inspect the Zenodo draft record and use the exact article title, author, and reserved DOI at deposit.
- [ ] Change version to Preprint 1.0 and label Reserved DOI as DOI when releasing; publish only after author approval.

The scope remains that stated in Appendix A: the general trace/max-norm identities and partial Hadamard criterion have mathematical proofs, but no independently audited Lean declarations. No new priority claim, release, DOI publication, or changes to the frozen Mycielski package.
