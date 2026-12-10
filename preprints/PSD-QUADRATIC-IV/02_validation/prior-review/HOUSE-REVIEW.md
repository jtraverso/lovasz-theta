# Independent mathematical review of the house and retention addenda

Date: 2026-12-10. Review for the private Paper IV Preprint 1.0 candidate.

## House: CERT in the manuscript

The exact value for `(w14,w23,w12,w34,w15,w25)=(1,1,-1,0,2,2)` is
`20-12*sqrt(2)`. The proof controls arbitrary feasible representations,
not only a symmetric or stationary subfamily.

- The diagonal-coupling support lemma H6 is valid for every real diagonal
  coupling and both signs of the center coefficient. The nonexceptional
  eigenvalue argument uses two affine constraints on a simplex and compares
  the reconstructed pair directly with the global maximum. It does not
  assume the retained eigenvalue stays top after replacement.
- The exceptional eigenvalue case handles zero diagonal coupling entries.
  Perturbation of repeated diagonal entries is justified by a uniform
  Lipschitz bound on both compact maximization domains.
- H7 is valid including the degenerate endpoint `t=1`. The side/roof/extra
  pair classification gives two rational branches and one scalar branch.
- The rational branches equal 2 and 3 for the specified weights. The scalar
  branch is globally bounded using completion of the square, an exact
  fixed-product gap, and the final square identity. The case `p=q=0`
  is handled separately; no zero denominator is used.
- The explicit vectors have unit norms, all four nonedge correlations zero,
  and objective `20-12*sqrt(2)`. Irrationality and the strict bound above 3
  are immediate from `sqrt(2)`.

The complete manuscript proof is in `house-appendix-en.md` and its Spanish
translation. `verify_house_witness.py` independently passed 21 exact
SymPy arithmetic checks. This script checks identities and coordinates;
the general graph reduction is a prose proof. No Lean compilation or
new formalization is claimed in this review.

### Induced-obstruction correction

It is false that every 2-connected graph containing a triangle and not a
book is an induced-minimal obstruction: for example, K5 contains K4.
Under Conjecture A, the long houses obtained by gluing a triangle along
one edge of an induced C_k, k>=4, do form an infinite family of
induced-minimal obstructions. Deleting the roof leaves a triangle-free
cycle; deleting a cycle vertex leaves either a forest or a triangle with
attached paths, whose blocks are books or bridges. Proper induced
subgraphs inherit the block-class property. This remains conditional
for k>=5. The ordinary house k=4 is now an unconditional obstruction.

## Pentagon and K_(2,m): CERT in the manuscript

The recovered retention addendum gives correct proofs of
`kappa_r(C5)=1` and `kappa_r(K2m)=kappa_r(C4)` for r>=2, m>=2.

- The pair-capacity dual is exact by finite LP duality. Clamping dual
  variables above 1 is valid. On arrangement cells the objective is affine.
  A fractional cell vertex requires a nonbipartite active component;
  therefore a bipartite compatibility graph has only binary vertices,
  and a pentagonal one adds precisely the all-half vertex.
- Every binary pentagon test is proved. The three-edge case uses an
  induced P4 principal determinant. The four-edge case uses the two P4
  determinants, a containing rectangle, all four corner values, and the
  exceptional denominators b=1 or c=1. The full support case separates
  largest adjacent sum >=1/2 and <1/2; the latter inequality is valid for
  total mass >1. The all-half test uses the existing Paper II matching-
  polytope theorem for raw quadratic data.
- For K2m, the fixed-row objective has removable negative coefficients
  and is convex after removal. A maximizing vertex has at most two
  positive coordinates; row sparsification preserves all budgets.
  Disjoint supports and two-column supports are immediate; the only
  remaining three-column configuration is separately affine in the two
  private powered marginals. Its fourth corner uses x+y<=1, so one
  private marginal dominates its shared counterpart. All row totals
  remain at most one because p>=1 and t<=1.
- The reverse bound follows from an induced square extended by orthogonal
  vectors. The graph-level law is a single law obtained after all dual
  tests pass, not a separate law for each objective.
- The classification of nontrivial 2-connected triangle-free blocks with
  matching number <=2 as C5 or K2m is correct. The bipartite case follows
  from the vertex-cover form of the bipartite matching theorem; the
  nonbipartite case uses an odd cycle and a size-three matching obstruction.

The extension to all data satisfying the two-row budgets concerns their
coordinate powers, not the full convexified powered image. The explicit
P4 convex-combination counterexample prevents conflating the two domains.
The universal triangle-free interval is unchanged. These new retention
results are not included in the formal freeze e021d9a.

## Deliverables and limits

- `retention-section-en.md` / `retention-section-es.md`: Proposition 6.7,
  Corollary 6.8, and equations (6.10)--(6.11).
- `retention-appendix-en.md` / `retention-appendix-es.md`: complete Appendix D.
- `house-appendix-en.md` / `house-appendix-es.md`: complete Appendix C.
- The original frozen Lean source files were not changed.
- No remote repository mutation, publication, priority claim, or new
  native/external Lean replay was performed by this review.
