# Paper I — certified source freeze

Title: Robust positive semidefinite completion: compatible reserves and attained duality in Lean
Manuscript: Draft 0.11, English Markdown. Author review / prepublication freeze.
Frozen Lean source: 9460d59b70e47223df9cefe4007eb7cf21932eff
Build: https://github.com/jtraverso/lovasz-theta/actions/runs/48109226887
Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Distinct audited declarations: 149. Every exact axiom set is [propext, Classical.choice, Quot.sound].
Exact historical output: axiom-audit-149.txt.
The freeze is the immutable source commit and the documentation commit that records it; no release or Zenodo deposit has been made.

## Formal scope
Core conic duality, compatible reserves, exact adaptive/reserved polarity, forest and two-hub thresholds, sparse PSD elimination, completion and weighted reserve with the simplicial elimination hypothesis, reciprocal clique criterion, and complete-split lower and upper certificates. The independent-side optimization module is pending integral verification and excluded from the certified pin.

## Mathematical scope outside the kernel audit
Classical equivalence of chordal and perfect-elimination hypotheses (the separately registered graph-class library uses a different toolchain); enumeration of maximal cliques for a split partition; full general nuclear/max-norm and cone-inclusion identities, partial Hadamard criterion and divisibility obstruction, and cycle budget formula. These are mathematical arguments in the manuscript, not additional independently verified declarations. No claim of exhaustive originality or full-paper mechanical verification.

## Release gate
Author approval, final bibliography originality review, actual Pandoc/LaTeX build and PDF inspection, verified Zenodo title/DOI, then version promotion. DOI 10.5281/zenodo.24973117 remains reserved.
