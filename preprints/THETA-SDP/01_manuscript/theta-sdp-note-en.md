# Direct attained semidefinite duality and exact perturbation boxes for the Lovász theta number

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research note · Author-review draft 0.1 · December 8, 2026**  
**Repository:** https://github.com/jtraverso/lovasz-theta

## Abstract

For a finite nonempty graph, the trace-one semidefinite program defining the Lovász theta number has an attained dual optimum. This note gives a direct proof for an arbitrary real symmetric objective matrix and formalizes it in Lean. A perturbation of the scaled identity realizes a whole box of edge coordinates. Separating the resulting hypograph at its optimum gives a supporting functional with positive objective coefficient. Its edge coefficients determine a dual certificate at the exact primal value, without taking a limit of approximate dual certificates. A second result characterizes robust positive semidefiniteness for a scalar diagonal center and an arbitrary symmetric nonnegative entrywise envelope: testing the single lower-envelope matrix suffices. For a graph this gives an exact matrix criterion for the edge-coordinate box. The spectral interpretation gives radius $1/(n\rho(A_G))$ for a graph with an edge. The matrix criterion, attainment statements, and reusable separation and perturbation lemmas are verified in Lean 4.36.0; twenty-one selected declarations use only the three standard axioms. The contribution is a modular formal proof of classical semidefinite duality and its interval-matrix ingredients, with a downstream graph-theoretic application.

**2020 Mathematics Subject Classification.** Primary 90C22, 68V20. Secondary 05C50, 15A48.

**Keywords.** Lovász theta number, semidefinite programming, attained duality, interval matrices, Lean.

## 1. Introduction

The Lovász theta number [1] is an upper bound on the independence number and on the Shannon capacity of a graph. Its trace-one semidefinite representation and the associated dual program are standard; Rendl [3, Chapter 18] derives them using the strictly feasible matrix $I/n$. This note isolates a proof of dual attainment that is suitable for reuse in a proof assistant. It uses geometric separation [2, Sections 5.2–5.3] and a quantitative perturbation of the same matrix $I/n$.

Throughout, $G=(V,E)$ is a finite simple graph, $n=|V|\ge1$, and all matrices are real and indexed by $V$. Write $I$ for the identity, $J$ for the matrix of ones, and $\langle C,X\rangle=\sum_{i,j}C_{ij}X_{ij}$. Let $C$ be symmetric and put

$$
\begin{aligned}
\mathcal F(G)&=\{X\succeq0:\operatorname{tr}X=1,\quad
 X_{ij}=0\text{ for }ij\in E\},\\
p_C(G)&=\sup_{X\in\mathcal F(G)}\langle C,X\rangle .
\end{aligned}
\tag{1.1}
$$

For $C=J$, this is $\vartheta(G)$ in the trace-one convention.

**Theorem 1.1 (attained duality).** The supremum in (1.1) is a maximum, and

$$
p_C(G)=\min\{t\in\mathbb R:\ tI-C+Y\succeq0,\ 
 Y_{ij}=0\text{ if }ij\notin E\}.
\tag{1.2}
$$

The minimum is over $t$ and $Y$. A feasible $Y$ is symmetric, since $C$ and $tI-C+Y$ are symmetric. In particular, a certificate exists with $t=p_C(G)$.

The proof below makes the positivity of the multiplier of the objective explicit. For this purpose the perturbations are indexed by *all ordered pairs* of vertices, with only their symmetric edge averages constrained. There is no need to choose an orientation of the edges, construct a quotient by redundant coordinates, or use an abstract SDP solver in the formal proof.

The exact size of a perturbation box is related to the theory of symmetric interval matrices [4]. Section 2 gives a one-matrix criterion for the entire box. Section 3 uses a positive-radius sub-box to prove Theorem 1.1. Section 4 describes the formal architecture and the application that motivated it.

## 2. A single test for an interval of matrices

The following elementary fact is useful independently of graphs.

**Theorem 2.1 (diagonal-center interval criterion).** Let $W=W^T$ have entrywise nonnegative entries, and let $c\in\mathbb R$. The following conditions are equivalent:

$$
\begin{aligned}
&cI+Z\succeq0\quad\text{for every }Z=Z^T
                 \text{ with }|Z_{ij}|\le W_{ij},\\
&cI-W\succeq0.
\end{aligned}
\tag{2.1}
$$

**Proof.** Necessity follows by taking $Z=-W$. Conversely, for a real vector $v$, put $a_i=|v_i|$. Each summand satisfies

$$
Z_{ij}v_iv_j\ge -W_{ij}a_i a_j .
$$

Since $\sum_i v_i^2=\sum_i a_i^2$,

$$
v^T(cI+Z)v\ge a^T(cI-W)a\ge0 .
$$

Symmetry gives the desired positive semidefiniteness. $\square$

For a graph $G$, let $A_G$ be its adjacency matrix. For an array $u=(u_{ij})$, define the symmetric edge part by

$$
(S_G(u))_{ij}=
\begin{cases}
(u_{ij}+u_{ji})/2,&ij\in E,\\
0,&ij\notin E.
\end{cases}
\tag{2.2}
$$

In particular its diagonal is zero. If $\delta\ge0$ and $|u_{ij}|\le\delta$, then $|(S_G(u))_{ij}|\le\delta(A_G)_{ij}$. Conversely the array with every entry $-\delta$ gives $S_G(u)=-\delta A_G$. Theorem 2.1 therefore gives the following exact test.

**Corollary 2.2 (edge-coordinate box).** For $\delta\ge0$,

$$
\begin{split}
&\frac1n I+S_G(u)\succeq0\quad
     \text{for every }u\text{ with }|u_{ij}|\le\delta\\
&\hspace{25mm}\Longleftrightarrow\quad
     \frac1n I-\delta A_G\succeq0 .
\end{split}
\tag{2.3}
$$

Every matrix on the first line has trace one. The boundary in (2.3) is included.

A spectral interpretation of (2.3) is immediate. For a nonnegative symmetric matrix $A_G$, its largest eigenvalue equals its spectral radius: for every real vector $v$ the inequality $|v^TA_Gv|\le |v|^TA_G|v|$ and the Rayleigh bound give the claim by testing eigenvectors. If $G$ has an edge, the unit vector with equal positive entries at its two ends has Rayleigh quotient one, so $\rho(A_G)>0$. Thus the largest permissible radius in (2.3) is

$$
\delta_G=\frac{1}{n\rho(A_G)} .
\tag{2.4}
$$

For an edgeless graph every nonnegative radius is permissible. Formula (2.4) is the ordinary spectral consequence of the formal matrix equivalence (2.3); the eigenvalue reformulation is not a separate audited declaration in the current library.

For the duality proof it suffices to use $\delta=1/n^2$. Indeed, a symmetric $Z$ with $|Z_{ij}|\le\delta$ satisfies

$$
\left|v^TZv\right|
\le\delta\sum_{i,j}|v_iv_j|
\le\delta n\sum_i v_i^2,
\tag{2.5}
$$

where the last inequality follows by summing $2|v_iv_j|\le v_i^2+v_j^2$. It follows that the box $|u_{ij}|\le1/n^2$ is realized by the trace-one positive semidefinite matrices $I/n+S_G(u)$. This bound works uniformly, including graphs with no edges.

## 3. Duality at the optimum

### 3.1. Compactness and weak duality

A positive semidefinite $X$ has a real Gram factorization. Consequently

$$
 |X_{ij}|\le\frac{X_{ii}+X_{jj}}{2}\le1
$$

when $\operatorname{tr}X=1$. The trace-one positive semidefinite slice is closed and contained in the compact box of matrices with entries in $[-1,1]$. Its intersection with the edge constraints is compact. A matrix with one diagonal entry equal to one and all other entries zero belongs to $\mathcal F(G)$. Thus the continuous linear objective attains its maximum. On the entire trace-one slice it also has a finite minimum; fix any lower bound $L$ for that minimum.

For weak duality, suppose $S=tI-C+Y\succeq0$ and $Y$ is supported on the edges. If $X\in\mathcal F(G)$, then $\langle Y,X\rangle=0$. The Schur product theorem implies $S\odot X\succeq0$, so

$$
0\le\boldsymbol{1}^T(S\odot X)\boldsymbol{1}
=\langle S,X\rangle=t-\langle C,X\rangle .
\tag{3.1}
$$

In particular, $p_C(G)\le t$ for every dual feasible value.

### 3.2. A supporting functional with positive objective coefficient

Set $p=p_C(G)$ and consider the following convex subset of $\mathbb R^{V\times V}\times\mathbb R$:

$$
\mathcal H=\left\{(u,z):
\begin{array}{l}
\text{there exists }X\succeq0,\ \operatorname{tr}X=1,\\
X_{ij}=(u_{ij}+u_{ji})/2\text{ for }ij\in E,\\
z\le\langle C,X\rangle-L
\end{array}\right\}.
\tag{3.2}
$$

Convexity follows by mixing the matrices associated with two points of $\mathcal H$. By (2.5) and the choice of $L$, the set contains

$$
\{u:|u_{ij}|<1/n^2\}\times(-\infty,0).
\tag{3.3}
$$

This is a nonempty open set in the *full* coordinate space. Primal attainment gives $(0,p-L)\in\mathcal H$. This point is not interior, since every $(0,z)\in\mathcal H$ has $z\le p-L$ by (1.1).

**Lemma 3.1 (nondegenerate support).** There is a linear functional $f(u,z)=\ell(u)+\beta z$ with $\beta>0$ such that

$$
\ell(u)+\beta z\le\beta(p-L)
\qquad ((u,z)\in\mathcal H).
\tag{3.4}
$$

**Proof.** Geometric Hahn–Banach separation supplies a nonzero supporting linear functional at $(0,p-L)$, since $\mathcal H$ is convex with nonempty interior. The point $(0,p-L-1)$ belongs to $\mathcal H$, so comparison with it implies $\beta\ge0$.

If $\beta=0$, then $\ell(u)\le0$ for every projected coordinate array realized in $\mathcal H$. For any array $x$, a sufficiently small positive $a$ puts both $(ax,0)$ and $(-ax,0)$ in $\mathcal H$, by the closed box obtained from (2.5). Hence $\ell(x)=0$. This contradicts $f\ne0$. Therefore $\beta>0$. $\square$

The proof of Lemma 3.1 is abstract: it uses the nonempty interior, the downward point, and the existence of a positive multiple of every projected direction at a fixed level. It is independent of the graph and of the matrix objective.

### 3.3. From the functional to a matrix certificate

Let $E^{ij}$ denote the elementary coordinate array with its only nonzero entry, equal to one, at $(i,j)$. Define $B_{ij}=\ell(E^{ij})$ on the edges and $B_{ij}=0$ off the edges. For any trace-one positive semidefinite $X$, take $u_{ij}=X_{ij}$ on the edges and zero elsewhere. Since $X$ is symmetric, the point $(u,\langle C,X\rangle-L)$ belongs to $\mathcal H$. Substituting it into (3.4) and cancelling the shift gives

$$
\langle C,X\rangle+\frac{\langle B,X\rangle}{\beta}\le p .
\tag{3.5}
$$

Let

$$
Y=-\frac{B+B^T}{2\beta}.
\tag{3.6}
$$

The support of $Y$ is contained in the edges and $\langle Y,X\rangle=-\langle B,X\rangle/\beta$ for every symmetric $X$. It follows from (3.5) that

$$
\langle pI-C+Y,X\rangle\ge0
$$

on the full trace-one positive semidefinite slice. To conclude that $pI-C+Y\succeq0$, it suffices to test $X=vv^T/\sum_i v_i^2$ for each nonzero real vector $v$. Multiplying by $\sum_i v_i^2$ gives the required nonnegative quadratic form; the zero vector is immediate. The matrix is symmetric. Equation (3.6) is a dual certificate at the exact value $p$. Together with (3.1) and primal attainment this proves Theorem 1.1. $\square$

## 4. Formal architecture and scope

The formal development [10] uses Lean [5] and mathlib [6]. The proof depends on geometric Hahn–Banach separation, elementary compactness, matrix positivity and the Schur product theorem. It does not depend on a numerical SDP solver or a limit of approximate dual certificates. Its central components are the abstract nondegenerate-support lemma and the matrix perturbation lemma; these can be invoked without importing a graph-specific proof.

The motivation was the all-height generalized Mycielski formalization [8]. The original preprint used Jinshan Mu's *LovaszTheta* library [7]. That library first establishes a dual certificate at each $t>\vartheta(G)$, then uses a compact subsequence of the resulting matrices to reach the optimum. The argument here uses a supporting functional at the optimum instead. It is independently implemented using mathlib. The original attribution and immutable preprint remain unchanged.

The theta specialization of the new library was used in a separate Palomar package for the two statements asserting order and equality preservation under the generalized Mycielski construction. The downstream build and its seventy-six-declaration audit passed, as did the Palomar mechanical preflight at revision [f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9) ([verification](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942)). This is a distinct verification of the downstream package, not independent-kernel acceptance of all the extensions in this note.

Neither strong duality nor interval-matrix positivity is asserted to be new. The point is to expose a small reusable interface for the exact argument and to demonstrate its use in a separate formalized result. The explicit use of all ordered edge coordinates also avoids a choice of orientation or quotient in the formal definitions.

## Appendix A. Guide to the formal proof

All declarations in the table have namespace \(\texttt{ThetaSDP}\). The mathematical statement (1.2) is represented by \(\texttt{matrixOpt\_isLeast\_dual}\), together with \(\texttt{exists\_matrixOpt\_maximizer}\). The latter represents the maximum even when the objective takes negative values.

| Statement or ingredient | Lean declarations |
|---|---|
| Compact feasible slice | entry_mem_Icc, feasible_isCompact |
| Primal maximum | exists_matrixOpt_maximizer |
| Matrix perturbation | psd_diagonal_add_of_entry_bound |
| Nondegenerate support | support_positive_objective, exists_weighted_edge_support |
| Weak and attained duality | matrixOpt_le_of_dual_certificate, exists_matrix_dual_certificate, matrixOpt_isLeast_dual |
| Theta specialization | matrixOpt_allOnes, exists_dual_certificate |
| Interval and edge-box criteria | robust_diagonal_psd_iff, edge_box_psd_iff |

The exact source revision is [b59078552224526c06b5d43229495ab8034ca3c4](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4); its [CI run](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286) compiled the library with Lean 4.36.0 and the pinned mathlib revision in [6]. All twenty-one distinct declarations selected in Audit.lean have axiom output [propext, Classical.choice, Quot.sound]. The companion gives the complete declaration list and the commands for reproducing the check. The earlier Shannon-capacity formalization [9] is preserved separately; it is not a logical dependency of these results.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, preparing the Lean formalization, resolving module and build issues, and drafting the manuscript. Lean and mathlib were used for kernel verification; GitHub Actions ran the pinned build and axiom queries. The Palomar mechanical preflight verified the separately described downstream package. No numerical SDP solver or numerical certificate is used in the proofs in this note. The author remains responsible for the mathematical arguments, references, code and presentation and must review this draft before publication. No AI system is listed as an author.

## References

1. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985).
2. S. Boyd and L. Vandenberghe. *Convex Optimization*. Cambridge University Press, 2004, Sections 5.2–5.3. [Author's book site](https://web.stanford.edu/~boyd/cvxbook/).
3. F. Rendl. Semidefinite relaxations for integer programming. In M. Jünger et al. (eds.), *50 Years of Integer Programming 1958–2008*. Springer, 2010, Chapter 18. [DOI](https://doi.org/10.1007/978-3-540-68279-0_18).
4. J. Rohn. Positive definiteness and stability of interval matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 175–184. [DOI](https://doi.org/10.1137/S0895479891219216).
5. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).
6. The mathlib community. *mathlib*, Lean library, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Source](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
7. J. Mu. *LovaszTheta*. Lean library, revision `37019ecfa2c34ce22c8a9fe9f54e97efb01c71df`. [Source](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df).
8. J. P. Traverso Gianini. *The Lovász theta number of generalized Mycielski graphs*. Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.24749843).
9. J. P. Traverso Gianini. *Lovász's bound on the Shannon capacity*. Palomar Registry, entry PALOMAR-2026-10-21-000003, version 1. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1).
10. J. P. Traverso Gianini. *ThetaSDP*, Lean library. Certified revision [`b590785`](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4), 2026. [Kernel build and audit](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286).
