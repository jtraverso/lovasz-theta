# Paper I — certified source freeze and editorial review

Title: Robust positive semidefinite completion: compatible reserves and attained duality in Lean

Current manuscript: Draft 0.13, English Markdown (Preprint 1.0 review candidate).
Historical source-freeze manuscript: [Draft 0.11](https://github.com/jtraverso/lovasz-theta/tree/4efaef019101ebe39bbe50a04e65be3333d09890/preprints/THETA-SDP).
Editorial predecessor: [Draft 0.12](https://github.com/jtraverso/lovasz-theta/tree/fc3dc30e889df0e1696c19c3c51885ca06577690/preprints/THETA-SDP).
Frozen Lean source: 33586aeee4a7133917566e8211d2c3f6302a6051
Build: https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891
Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Distinct audited declarations: 153. Every exact axiom set is [propext, Classical.choice, Quot.sound].
Exact historical output: axiom-audit-153.txt.
The immutable source freeze and its original audit remain unchanged. Draft 0.13 is an editorial update, not a new formal freeze or a new build.

## Formal scope
Core conic duality, compatible reserves, exact adaptive/reserved polarity, forest and two-hub thresholds, sparse PSD elimination, completion and weighted reserve with the simplicial elimination hypothesis, reciprocal clique criterion, and complete-split lower and upper certificates. The independent-side scalar profile optimization and reciprocal change of variables are included.

## Mathematical scope outside the kernel audit
Classical equivalence of chordal and perfect-elimination hypotheses (the separately registered graph-class library uses a different toolchain); enumeration of maximal cliques for a split partition; full general nuclear/max-norm and cone-inclusion identities, partial Hadamard criterion and divisibility obstruction, cycle budget formula, and auxiliary optimization and minimum-existence consequences. These are mathematical arguments in the manuscript, not additional separately audited Lean declarations. The abstract and Appendix A explicitly delimit the verified scope. No claim of exhaustive originality or full-paper mechanical verification.

## Release gate
Author approval, final bibliography originality review, actual Pandoc/LaTeX build and PDF inspection, verified Zenodo title/DOI, then version promotion. DOI 10.5281/zenodo.24973117 remains reserved. No GitHub release or Zenodo deposit has been made as part of this revision.

## Source integrity

Certified source tree: 83d5c80118e7f6c56c73f802c1a8cf4834666f5f.
Historical full library build: 6994 jobs, success. The 153 exact printed axiom lists match all distinct queries in Audit.lean. The original documentation commit changes only Markdown and the audit log; subsequent editorial revisions change only Markdown. The historical 149-declaration audit is retained for provenance. No new Lean build or audit is claimed for Draft 0.13.
