# Draft 0.10 — mathematical extension and release checklist

Current English Markdown: [manuscript](../01_manuscript/theta-sdp-note-en.md).

- [x] All 68 previously numbered equations retained verbatim; five additional numbered equations (73 total). All tags are in balanced display math.
- [x] Introduction and abstract foreground adaptive and reserved trace budgets, compatible reserves, and the separation and equality results.
- [x] Weighted chordal extension: use the all-negative request, the diagonal-center interval criterion on maximal cliques, and the classical chordal completion theorem (including the semidefinite boundary).
- [x] Identity with the real cone inclusion number of Nævdal–Woerdeman [23], Section 4; distinguish the established reserved invariant from the adaptive comparison.
- [x] Improve the sufficient Hadamard threshold to the next power of two, and derive the mod-four obstruction for at least three rows.
- [x] 137 distinct declarations still match `ThetaSDP/Audit.lean` and the exact historical axiom log. [Full CI PASS](https://github.com/jtraverso/lovasz-theta/actions/runs/48087301623) at 9c2bcd720c509b1bf6e27fb1ae47b89ab9618e06. Each declaration uses exactly propext, Classical.choice, Quot.sound.
- [x] Mathematical extensions identified in Appendix A; no changes to Lean source, dependencies, or workflows.
- [x] Bibliography (23 references), acknowledgments, AI disclosure, title, and reserved DOI 10.5281/zenodo.24973117 retained.
- [ ] Exhaustive originality review of the adaptive-versus-reserved comparison, including related cone inclusion and factorization norm literature.
- [ ] Actual Pandoc/LaTeX rendering and PDF inspection at final release.
- [ ] Inspect the Zenodo draft and verify its title and reserved DOI. Change to Preprint 1.0 and DOI only at publication, with author approval.

The new results are mathematical proofs using classical external results; no additional Lean certification is asserted. No build was run for this editorial and mathematical revision. The historical 137-declaration audit remains the formal scope.
