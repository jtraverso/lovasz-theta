# Mathematical review of the locality revision

2026-12-10. Reviewed against the revised English manuscript before final
typesetting. No changes to the earlier formal freeze are implied.

## Universal-rationality locality: PASS in prose

Proposition 2.7 is valid for every finite simple graph, not only the
positive class of books and triangle-free blocks. The proof uses:

1. For an induced subgraph H=G[S], extension of an objective by zero and
   direct-sum extension of Gram matrices give exactly Phi_H(w)=Phi_G(w~).
2. Every usual graph block is induced.
3. The allocation identity, already attributed to Paper III, expresses the
   global optimum as a finite maximum of sums of induced-block optima.

Thus UR is hereditary induced, necessity follows for each block, and
sufficiency is a finite maximum of rational sums. The edgeless case is
explicit. No polynomial-time algorithm or rational-optimizer statement is
deduced merely from UR; the separate local-oracle theorem supplies those
stronger conclusions in its stated class.

## Enlarged joint corollary: PASS in prose

The revised Corollary 5.3 correctly covers books (including B_0=K_2),
pentagons, and K_(2,m), m>=2. Its optimization claim remains quadratic.
Its retention claim holds for every real r>=2, with factors 1 on bridges
and C5, 1/3 on nontrivial books, and kappa_r(C4) on K_(2,m).

Every listed block has matching number at most two, so the local laws
satisfy the homogeneous inequalities by the capacity theorem. The
categorical composition preserves them globally, including nonuniform
factors. Optimality of each block factor and the product region follow
from the exact locality theorem. The compact rational description is
properly restricted to a rational correlation-matrix input at r=2.

## House: a shorter global certificate

Let h=sqrt(2), y=(3h-4)/2, V=20-12h, D=p+q+pq,
B=sqrt(pq(1-p)(1-q)), and S=3-pq-Dt^2+2Bt. The exact identity is

    D(V-S) = (Dt-B)^2 + 2q(p-y)^2 + 2p(q-y)^2.

It replaces the previous fixed-product comparison and diagonal
optimization. The global bound follows directly for D>0. If D=0 and
p,q>=0, then p=q=B=0 and S=3<V. All denominator boundaries are covered.

The scalar equality case is also closed mathematically. Under
p,q in [0,1] and arbitrary real t,

    S=V  iff  p=q=y and t=sqrt(2)-1.

Indeed, p=0 or q=0 would give S<=3. Thus p,q>0; vanishing of the
nonnegative terms forces p=q=y and Dt=B. Now B=y(1-y), D=y(2+y)>0,
and (2+y)(sqrt(2)-1)=1-y. The reverse direction is the existing explicit
scalar witness. This asserts uniqueness of scalar parameters only, not
uniqueness of a Gram realization. Lean status belongs to the new build
receipt maintained by the formal auditor.

## Pentagon simplifications: PASS with boundaries

For four cyclic edges, x=1-b-c and the two P4 slacks
u=x-a(1-c), v=x-d(1-b) give

    x F = uv + acv + bdu + ad(1-3bc).

The last factor is at least 1/4 by

    1-3bc = 1/4 + 3(b-c)^2/4 + 3(1-b-c)(1+b+c)/4.

The three x=0 cases are explicit in the replacement text and checked
symbolically: interior b,c<1 forces a=d=0; the two endpoints give F=d
or F=a. No division by x is made on that boundary.

For all five edges, the largest-adjacent-sum >=1/2 case uses the
four-edge bound. In the complementary case, the identity

    F = (m-1)^2 + sum z_i^2
        + sum (z_i+z_(i+1))(1/2-z_i-z_(i+1))

proves nonnegativity immediately and removes the total-mass subcases.
The equality boundary at adjacent sum 1/2 is included.

As a supplementary exact result, Certo certifies F>=0 on the larger
domain [0,1/2]^5 without adjacent-sum assumptions. Its 32 multiaffine
Bernstein coefficients are nonnegative. The manuscript retains the
shorter sum-of-squares/slack proof, whose formal scope is explicit.

## Certo and supplementary checks

- Nine real Certo certificates generated; nine `valid complete` replays.
- Three ideal certificates exported to Lean with source/hash manifests;
  export alone is not compilation.
- Twelve independent exact SymPy identity/boundary checks PASS, labeled
  separately from Certo and Lean.
- English/Spanish replacement paragraphs align; all 78 mathematical
  fragments are identical.

The graph-level reductions, LP duality, and real-exponent sparsification
retain their manuscript proofs. These algebra certificates do not replace
those arguments or claim to formalize all graph theorems.
