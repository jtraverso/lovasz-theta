# Formal companion to Paper IV

## Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID: 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
Preprint 1.0 · December 10, 2026  
[DOI: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) · [Repository](https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV)

**2020 Mathematics Subject Classification.** Primary 05C50, 90C22; Secondary 05C70, 60C05, 68V20.

**Keywords.** Sparse positive semidefinite matrices; block decomposition; rational optimization; matching laws; Poisson bounds; formal verification.

## 1. A common allocation principle

The formal development constructs one finite allocation and proves its two uses: selecting a supported correlation matrix for a signed quadratic objective, and composing matching laws with exact marginals and a Poisson product bound. Its inputs are a finite family of local matrices or laws and a budget at each vertex. The recursive decomposition that supplies these inputs from an arbitrary graph remains a manuscript argument.

Let $G$ be a finite simple graph on $V$, and let $R^b\in\mathcal R(G)$, indexed by a finite set $\mathcal I$, be supplied supported correlation matrices on the common vertex set: they are positive semidefinite, have diagonal one, and vanish on nonedges. For nonnegative numbers $\alpha_{vb}$ satisfying $\sum_b\alpha_{vb}\le1$, choose the labels $C_v$ independently, with

$$
\Pr(C_v=b)=\alpha_{vb},\qquad
\Pr(C_v=\varnothing)=1-\sum_b\alpha_{vb}.
$$

Write $D_b(C)=\operatorname{diag}(\mathbf1_{C_v=b})$ and $D_\varnothing(C)=\operatorname{diag}(\mathbf1_{C_v=\varnothing})$. Every assignment gives an actual supported correlation matrix

$$
\widehat R^{\,C}=D_\varnothing(C)+\sum_b D_b(C)R^bD_b(C)\in\mathcal R(G).
$$

Positive semidefiniteness follows from diagonal masking; the disjoint labels give diagonal one and preserve the prescribed zeros. For distinct $u,v$, the source derives the exact expectation

$$
\mathbb E\bigl(\widehat R^{\,C}_{uv}\bigr)^2
=\sum_b\alpha_{ub}\alpha_{vb}(R^b_{uv})^2.
$$

Consequently, for every real edge-weight vector, some assignment has objective at least the objective of this barycenter. The weights may have either sign.

The same labels compose supplied finite Poisson matching laws with local marginals $m^b_e$. Sample the local laws independently and retain an edge from piece $b$ precisely when both endpoints chose $b$. Every output is a matching, its marginal is

$$
\mu_{uv}=\sum_b\alpha_{ub}\alpha_{vb}m^b_{uv},
$$

and its law satisfies

$$
\mathbb E\prod_e(1+a_e\mathbf1_{e\in M})
\le\exp\left(\sum_e a_e\mu_e\right)\qquad(a_e\ge0).
$$

The finite probability weights, normalization, marginals, support, and product inequality are all constructed in Lean. For local laws with $m^b_e=\rho_b(R^b_e)^2$, the common matrix-and-law endpoint is `GraphAllocation.supported_common_budget_principle`; the separate declarations are `GraphAllocation.allocatedMatrix_supported`, `GraphAllocation.allocatedMatrix_barycenter`, `GraphAllocation.exists_supported_signed_selection`, and `AllocationPrinciple.allocatedPoissonLaw`. Declaration names in this companion have prefix `UnifiedPSD.`, except the generated Certo exports.

The budget arithmetic also permits different exponents on different pieces. If $d_{vb}\ge0$, $\sum_b d_{vb}\le1$, and $r_b\ge2$, then

$$
\alpha_{vb}=d_{vb}^{\,r_b/2}\ge0,
\qquad \sum_b\alpha_{vb}\le1.
$$

This is `AllocationPrinciple.heterogeneous_rpow_budget`. The scalar budget theorem and the supplied-matrix construction do not assume the graph locality identities they help prove.

## 2. Local Gram and matching constructions

The original modules supply the following components, all recompiled with this edition. Their mathematical sources are unchanged.

| Component | Representative declaration |
|---|---|
| Unit Gram split at one cut vertex | `GramSplit.exists_unit_gram_cut_split` |
| Selection from a finite barycenter | `DeterministicSelection.exists_linear_objective_ge_barycenter` |
| Finite Poisson composition and matching support | `MatchingGenerating.glueFinitePoissonLaw`; `MatchingGenerating.gluedState_matching` |
| Pair-capacity equivalence on the square | `PoissonRankTwo.c4_poisson_iff_capacity` |
| Square law with factor $7/8$ and a sharp Gram witness | `C4Gram.c4_gram_seven_eighths_poisson`; `C4Gram.c4_sharp_gram_witness` |
| Book law with factor $1/3$ for real $r\ge2$ | `BookPoisson.book_power_one_third_poisson` |

The new allocation modules connect these constructions through explicit endpoint indicators and the matrix realization in Section 1.

## 3. Two irrational scalar values

### The gem

Define

$$
P(\lambda)=2\lambda^4+9\lambda^3+6\lambda^2+4\lambda-8,
\qquad
H(\lambda)=2+\lambda-\lambda^2+\frac{2\lambda^3}{(\lambda+2)^2}.
$$

There is exactly one nonnegative root of $P$, and every such root satisfies

$$
\frac{13}{20}<\lambda<\frac23,
\qquad \frac94<H(\lambda)<\frac52,
\qquad H(\lambda)\notin\mathbb Q.
$$

The elimination identity gives $Q(H(\lambda))=0$ for

$$
Q(v)=4v^4+171v^3-1367v^2+3684v-3436.
$$

A rational root of $Q$ would have four times its value integral, which the displayed interval excludes. The lower bound follows directly from the equation for $P$ and the root bracket. The main declarations are `GemPolynomial.gem_polynomial_identity`, `GemPolynomial.gemQ_root_irrational`, `GemPositiveRoot.gemP_existsUnique_nonneg_root`, `GemPositiveRoot.gemP_nonneg_root_value_bracket`, and `GemPositiveRoot.gemH_irrational_of_nonneg_root`.

### The house

Put

$$
h=\sqrt2,\qquad y=\frac{3h-4}{2},\qquad
t_*=h-1,\qquad V=20-12h.
$$

For $0\le p,q\le1$ and $t\in\mathbb R$, write

$$
D=p+q+pq,\qquad B=\sqrt{pq(1-p)(1-q)},
\qquad S(t,p,q)=3-pq-Dt^2+2Bt.
$$

The new proof uses the single identity

$$
D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

When $D>0$, its right-hand side proves the upper bound. When $D=0$, the domain forces $p=q=0$ and $S=3<V$. The formal development proves attainment, irrationality, and the complete scalar equality case:

$$
S(t,p,q)\le V,\qquad
S(t,p,q)=V\iff(p,q,t)=(y,y,t_*),
\qquad V\notin\mathbb Q.
$$

These statements are `HouseCertificate.house_global_sos`, `HouseCertificate.house_scalar_maximum_from_sos`, and `HouseCertificate.house_scalar_equality_iff`, together with `HouseScalar.houseV_irrational`. The equality theorem concerns the three scalar parameters.

The unchanged `HouseScalar` module also checks the explicit five-vector witness in the manuscript: all five unit norms, the four nonedge orthogonalities, and the objective value for $w_{14}=w_{23}=1$, $w_{34}=0$, $w_{12}=-1$, $w_{15}=w_{25}=2$. The declarations are `house_coordinate_unit_norms`, `house_coordinate_nonedges`, and `house_coordinate_objective` in that module.

## 4. Pentagon and width-two certificates

The new `RetentionCertificates` module proves the finite polynomial inequalities used in the pentagon and $K_{2,m}$ arguments. For four consecutive pentagon coordinates $a,b,c,d\ge0$, set

$$
\begin{aligned}
x&=1-b-c,&u&=x-a(1-c),&v&=x-d(1-b),\\
F_4&=x-a(1-2c)-d(1-2b)+2ad.
\end{aligned}
$$

Under $x,u,v\ge0$, the source proves $F_4\ge0$ from

$$
xF_4=uv+acv+bdu+ad(1-3bc),\qquad
1-3bc\ge\frac14.
$$

The case $x=0$ is proved separately and is included in `c5_four_edge_nonneg`; no positive denominator is assumed in that theorem.

For cyclic indices modulo five and $m=\sum_i z_i$, the full-support slack has the identity

$$
\begin{aligned}
F_5&=1-m+2\sum_i z_i z_{i+2}\\
&=(m-1)^2+\sum_i z_i^2
+\sum_i(z_i+z_{i+1})\left(\frac12-z_i-z_{i+1}\right).
\end{aligned}
$$

It is nonnegative when $z_i\ge0$ and every adjacent sum is at most $1/2$. The declarations are `c5_full_support_sos` and `c5_full_support_nonneg`. A separate exact Bernstein expansion proves the stronger box statement $F_5\ge0$ whenever $0\le z_i\le1/2$, in `c5_half_cube_nonneg`.

For the three-column corner in the width-two argument, put $A=a+U$ and $B=b+V$. The identity

$$
1-A-B+2AB-2ab
=(1-A)(1-B)+(U-a)b+AV
$$

gives a nonnegative expression under the nonnegative coordinate and row-budget conditions $A,B\le1$ and $U\ge a$. The symmetric case exchanges the two rows. These are `k2m_three_column_identity` and `k2m_three_column_nonneg`.

## 5. Connection with the graph theorems

The manuscript supplies the recursive PSD block decomposition and the normalization that produce the local matrices and budgets. It then proves universal-rationality locality and exact Poisson-retention locality. Those recursive graph statements are outside the completed Lean development. The rational optimization algorithm, the general pair-capacity dual criterion, the powered square curve, the pentagon case classification, and the continuous sparsification for $K_{2,m}$ also retain their manuscript proofs. The gem's spectral reduction and the house's diagonal coupling and finite-branch reduction identify the graph optima from the scalar certificates above.

Thus the new matrix theorem formalizes the realization of a supplied allocation, while the graph arguments establish when those inputs represent the original problem. The scalar equality result for the house does not assert uniqueness of its Gram realization.

## Appendix. Sources and reproduction

The portable directory `source/` contains the complete Lean project, including the eleven unchanged mathematical modules of the earlier source snapshot and the new allocation and certificate modules. The snapshot is described by `source/SOURCE-MANIFEST.json`; the inspected declarations and build evidence are recorded in `source/declaration-manifest.json` and `source/build-receipt.json`. These files provide the source hashes and exact audit scope without requiring repository access.

| Source layer | Named declarations | Theorems |
|---|---:|---:|
| Earlier mathematical modules | 220 | 163 |
| New allocation and scalar modules | 36 | 29 |
| Certo-generated identities | 3 | 3 |
| Total | **259** | **195** |

The environment is Lean **4.35.0-rc3** with Mathlib revision **c55e6e786f49471c72fbddbec5415808896aec1e**. From this companion's directory, run

```sh
cd source
python3 rebuild_formal.py --lake /path/to/lake --get-cache
```

The script rebuilds all project modules and repeats the declaration and transitive-axiom inspection. The project can also be inspected directly in `source/lean/`. The aggregate compilation and declaration audit passed. The union of the transitive axiom closures is exactly the three standard logical axioms `propext`, `Classical.choice`, and `Quot.sound`; the accompanying source contains no admitted proofs or custom mathematical axioms.

The nine exact Certo certificates and their nine successful verification replays are in `../03_reproducibility/certo/`. The run used **Certo 0.40.0**, commit **df0ec25**, certificate schema **5**. `CERTO-RECEIPT.json` records the specifications, commands, hashes, and results. With a compatible executable, reproduce them from that directory using

```sh
python3 run_certo.py --certo /path/to/certo
```

The three generated ideal identities are also included as Lean modules `HouseWeightedSos`, `C5FourEdge`, and `C5FullSupport`. Their readable inequalities and domain conditions are proved in `HouseCertificate` and `RetentionCertificates`. Supplementary symbolic checks have separate records. None of these polynomial certificates substitutes for a graph reduction.

The historical source snapshot at commit `e021d9a07d8877775e5d14f44e0266e578368bad` remains a provenance reference. This edition provides a new portable snapshot and fresh compilation evidence. The manuscript and companion form the Preprint 1.0 package.
