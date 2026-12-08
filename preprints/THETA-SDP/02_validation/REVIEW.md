# Draft 0.13 — Paper I preprint review checklist

- [x] Source pin 33586aeee4a7133917566e8211d2c3f6302a6051; [historical CI PASS](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891); 153/153 exact classical axiom sets, no sorryAx in the audited dependencies.
- [x] Clique completion and common-diagonal reserve via sparse PSD elimination; reciprocal constraints; complete-split upper and lower certificates.
- [x] Independent-side profile minimization and reciprocal coordinate change.
- [x] Cycle formula and general split profile reduction included with explicit mathematical proof and scope.
- [x] 77 unique sequentially numbered equations; 26 references; acknowledgments, AI disclosure and Table A.1 preserved.
- [x] Cycle attribution: Nævdal–Woerdeman [23, Theorem 4.4] applies for n >= 4, and [23, (16)] gives the conversion from the normalized cone inclusion number to the uniform diagonal. The manuscript's direct proof covers n >= 3.
- [x] Abstract, Appendix A, README and freeze manifest consistently distinguish the certified Lean scope from the remaining mathematical proofs.
- [x] Paper I only; no PSD–Edmonds development in the manuscript.
- [ ] Full mechanical formalization of the general matrix-norm and cone-inclusion identities, partial Hadamard criterion, arithmetic obstruction, cycle formula and auxiliary consequences is not claimed; see Appendix A. This is a scope limitation, not a prerequisite for a release with the declared partial-formalization scope.
- [ ] Exhaustive bibliographic priority review.
- [ ] Actual Pandoc/LaTeX rendering and inspection of the final PDF.
- [ ] Verify Zenodo draft/title and reserved DOI, obtain author approval, and promote to Preprint 1.0.

No new Lean build was run for this editorial revision. See [freeze manifest](../04_integrity/FREEZE.md). Reserved DOI: 10.5281/zenodo.24973117.
