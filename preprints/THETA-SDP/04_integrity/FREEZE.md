# Paper I · Source and edition manifest

*Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Juan Pablo Traverso Gianini. English preprint 1.0, December 8, 2026.

## Manuscript

[PDF](../01_manuscript/theta-sdp-preprint-1.0-en.pdf) · [Markdown](../01_manuscript/theta-sdp-note-en.md) · [Typeset source](../01_manuscript/theta-sdp-preprint-1.0-en.tex)

This edition follows [Draft 0.13](https://github.com/jtraverso/lovasz-theta/tree/f8e05185e66b4c4171a890851b0bf1ad4007de06/preprints/THETA-SDP). The original formal freeze is documented in [Draft 0.11](https://github.com/jtraverso/lovasz-theta/tree/4efaef019101ebe39bbe50a04e65be3333d09890/preprints/THETA-SDP). The source, PDF, and metadata pertain to Paper I.

## Formal source

- Verified Lean source at commit `33586aeee4a7133917566e8211d2c3f6302a6051`, tree `83d5c80118e7f6c56c73f802c1a8cf4834666f5f`.
- Lean 4.36.0 with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- [Successful verification run](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891) and [exact outputs](axiom-audit-153.txt). Each of the 153 distinct declarations has axiom set `[propext, Classical.choice, Quot.sound]`. Appendix A maps the mathematical statements to these declarations.
- The certified scope includes conic duality, compatible reserves, adaptive and reserved polarity, forest and two-hub budgets, simplicial elimination, the reciprocal clique criterion, independent-side scalar minimization, and complete-split bounds.
- The text supplies the general factorization-norm and cone-inclusion identities, the partial Hadamard criterion and divisibility obstruction, the cycle formula, and auxiliary optimization arguments. The chordal/perfect-elimination equivalence is referenced to the separate graph-class library.

## Edition integrity

The PDF contains 28 pages, 77 numbered equations, four tables, and 23 references. The DOI reserved for the separate Zenodo deposit is 10.5281/zenodo.24973117.

SHA-256 of the files in `01_manuscript/` follows.

- `theta-sdp-note-en.md` — `31aea27be8f6eb7122487dfd3253f2b7af655a8beae60207eeb783ced9d0f218`
- `theta-sdp-preprint-1.0-en.tex` — `91089cd2e14337f568e68ea962ac30eb988ba3df3cbbbb5d42d8f23b6cd9e0a7`
- `theta-sdp-preprint-1.0-en.pdf` — `bfeae726e8f9d42ede58da37c711805a256222a99cc3fd35836c34c20a0b17a0`
