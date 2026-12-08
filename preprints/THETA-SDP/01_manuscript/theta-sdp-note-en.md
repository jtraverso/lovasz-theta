# Attained duality for the Lovász theta program, with a formal proof

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research note · Draft 0.4 · December 8, 2026**  
**Reserved DOI:** [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117)  
**Repository:** https://github.com/jtraverso/lovasz-theta

## Abstract

The Lovász theta number is the value of a semidefinite program whose dual minimum is attained. We give a direct proof for any real symmetric objective on the same graph-constrained feasible set and formalize it in Lean. The argument perturbs $I/n$ inside a box of edge coordinates, separates at the primal optimum, and obtains a dual certificate from the supporting functional without passing to a limit of approximate certificates. We also formalize a one-matrix test for positive semidefiniteness throughout an interval of matrices centered at $cI$, a special case of Rohn's criterion. For a graph with at least one edge, the largest radius of the box realized by this perturbation of $I/n$ is $1/(n\rho(A_G))$, where $A_G$ is its adjacency matrix. The proof uses elementary matrix inequalities and geometric Hahn–Banach separation.

**2020 Mathematics Subject Classification.** Primary 90C22, 68V20. Secondary 05C50, 15B48, 65G40.

**Keywords.** Lovász theta number, semidefinite programming, attained duality, interval matrices, Lean.

## 1. Introduction

Lovász [1, Theorem 4] expresses the theta number of a graph as the maximum of the sum of the entries of a positive semidefinite matrix with trace one and zeros on the edges. The dual formulation replaces these zero constraints by free coefficients on the edges, and Lovász proves that its minimum is attained [1, Theorem 3]. In his formulation, $\vartheta(G)$ is the minimum of the largest eigenvalue of a symmetric matrix $A$ with entries equal to one off the edges. Taking $Y=J-A$ gives the certificate $\vartheta(G)I-J+Y\succeq0$ at the attained value. For the primal-dual SDP pair, see also [3, Section 18.3.3]. Lovász's proof of Theorem 4 already uses separation of the convex hull of vectors of edge coordinates and objective values obtained from rank-one matrices.

We needed a formal proof of this classical certificate while studying the theta number of generalized Mycielski graphs [8], since the attained certificate supplies an optimal strict vector coloring (Section 4). Jinshan Mu's library [7] uses geometric Hahn–Banach separation and rank-one tests in `approx_dual` to obtain a certificate for every $t>\vartheta(G)$, and then takes a convergent subsequence of such certificates in `exists_dual_certificate`. For the formalization here, we wanted a direct argument that also works for an arbitrary symmetric objective. The classical route through Slater's condition gives dual attainment because $I/n$ is strictly feasible; see [2, Sections 5.2.3, 5.3.2, and 5.9.1] and [11, Section 2.4 and Chapter 4]. We separate at the optimum itself, using a box of edge perturbations to force a positive coefficient of the objective.

Throughout, $G=(V,E)$ is a finite simple graph with $n=|V|\ge1$. Write $ij\in E$ when $i$ and $j$ are adjacent, so $ii\notin E$. All matrices are real and indexed by $V$, and $X\succeq0$ means that $X$ is symmetric and $v^TXv\ge0$ for every real vector $v$. This is also the convention in mathlib. Let $I$ be the identity, $J$ the matrix of ones, and $\langle C,X\rangle=\sum_{i,j}C_{ij}X_{ij}$. For a symmetric matrix $C$, put

$$
\begin{aligned}
\mathcal F(G)&=\{X\succeq0:\operatorname{tr}X=1,\quad
 X_{ij}=0\text{ for }ij\in E\},\\
p_C(G)&=\sup_{X\in\mathcal F(G)}\langle C,X\rangle .
\end{aligned}
\tag{1.1}
$$

For $C=J$, this gives $p_J(G)=\vartheta(G)$.

**Theorem 1.1 (attained duality).** The supremum in (1.1) is a maximum, and

$$
p_C(G)=\min\{t\in\mathbb R:\ \exists Y,\ tI-C+Y\succeq0,\ 
 Y_{ij}=0\text{ if }ij\notin E\}.
\tag{1.2}
$$

Here the minimum runs over $t$ with a corresponding matrix $Y$. Every feasible $Y$ is automatically symmetric, since $C$ and $tI-C+Y$ are, and its diagonal vanishes because the graph has no loops. In particular, a dual certificate exists with $t=p_C(G)$.

To obtain it, we work with all ordered pairs of vertices, constraining only their symmetric averages on edges. This gives a full-dimensional space for the perturbations and avoids the need to choose an orientation of the edges or pass to a quotient by redundant coordinates. Section 2 gives a direct proof of the relevant specialization of Rohn's interval-matrix criterion [4]; Section 3 uses a small box of these perturbations to establish Theorem 1.1.

## 2. A single test for an interval of matrices

Rohn [4] characterizes positive semidefiniteness of the symmetric matrices in an interval with symmetric midpoint $M$ and entrywise nonnegative symmetric radius $W$. His criterion is that $v^TMv-|v|^TW|v|\ge0$ for every real vector $v$, where $|v|$ is taken coordinatewise; see also Theorem 1 of the author version of [12]. When $M=cI$, this condition simplifies to a test of one matrix. We use the following direct proof.

**Theorem 2.1 (scalar-center interval criterion).** Let $W=W^T$ have nonnegative entries, and let $c\in\mathbb R$. The following conditions are equivalent:

$$
\begin{aligned}
&cI+Z\succeq0\quad\text{for every }Z=Z^T
                 \text{ with }|Z_{ij}|\le W_{ij},\\
&cI-W\succeq0.
\end{aligned}
\tag{2.1}
$$

**Proof.** Necessity follows by taking $Z=-W$. Conversely, for a real vector $v$, put $a_i=|v_i|$. The bound on the entries gives

$$
Z_{ij}v_iv_j\ge-|Z_{ij}|\,|v_i|\,|v_j|
             \ge-W_{ij}a_i a_j.
$$

Since $v^Tv=a^Ta$, summing over $i$ and $j$ yields

$$
\begin{aligned}
v^T(cI+Z)v
&=c\sum_i v_i^2+\sum_{i,j}Z_{ij}v_iv_j\\
&\ge c\sum_i a_i^2-\sum_{i,j}W_{ij}a_i a_j\\
&=a^T(cI-W)a\ge0.
\end{aligned}
$$

As $cI+Z$ is symmetric, this proves the first condition. $\square$

The same argument works for any diagonal center $D$, since $v^TDv=|v|^TD|v|$. The scalar center in (2.1) suffices for the trace-one perturbation used here and is the form of the theorem in Lean.

For a graph $G$, let $A_G$ be its adjacency matrix. Given an array $u=(u_{ij})$ indexed by $V\times V$, define its symmetric edge part by

$$
(S_G(u))_{ij}=
\begin{cases}
(u_{ij}+u_{ji})/2,&ij\in E,\\
0,&ij\notin E.
\end{cases}
\tag{2.2}
$$

In particular, $S_G(u)$ has zero diagonal. If $\delta\ge0$ and $|u_{ij}|\le\delta$ for all $i,j$, then $|(S_G(u))_{ij}|\le\delta(A_G)_{ij}$. The constant array $u_{ij}=-\delta$ gives $S_G(u)=-\delta A_G$.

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

Every matrix on the first line has trace one.

**Proof.** Apply Theorem 2.1 with $c=1/n$ and $W=\delta A_G$ for sufficiency. For necessity, take the constant array $u_{ij}=-\delta$. The trace is one because the diagonal of $S_G(u)$ is zero. $\square$

Write $\rho(A_G)$ for the spectral radius of $A_G$. Since $A_G$ is symmetric and entrywise nonnegative, its largest eigenvalue $\lambda_{\max}(A_G)$ equals $\rho(A_G)$. Indeed, for any real eigenvector $v\ne0$ with eigenvalue $\lambda$,

$$
|\lambda|\,v^Tv=|v^TA_Gv|
\le |v|^TA_G|v|
\le \lambda_{\max}(A_G)\,v^Tv.
$$

If $G$ has an edge $ij$, the unit vector $(e_i+e_j)/\sqrt2$ has Rayleigh quotient one, so $\rho(A_G)\ge1$. The eigenvalues of $I/n-\delta A_G$ are $1/n-\delta\lambda$ as $\lambda$ ranges over the eigenvalues of $A_G$. Thus (2.3) holds exactly when $\delta\rho(A_G)\le1/n$, and the largest permissible radius is

$$
\delta_G=\frac{1}{n\rho(A_G)}.
\tag{2.4}
$$

Equality is allowed. If $G$ has no edges, all nonnegative radii are permissible. Formula (2.4) is the spectral translation of (2.3), which we state directly in matrix form in Lean. The radius is optimal for the specific lift $u\mapsto I/n+S_G(u)$, rather than for arbitrary matrix completions.

For comparison, take an eigenvector for $\rho(A_G)$ and a coordinate $i$ of maximum absolute value. Since $\rho(A_G)|v_i|\le\sum_{j:\,ij\in E}|v_j|\le\Delta(G)|v_i|$, we have $\rho(A_G)\le\Delta(G)\le n-1$, where $\Delta(G)$ is the maximum degree. Hence, for a graph with an edge,

$$
\delta_G\ge\frac{1}{n(n-1)}>\frac{1}{n^2}.
$$

For the duality proof, the simpler radius $\delta=1/n^2$ is enough. It follows directly from an estimate that requires no spectral theory. If $Z$ is symmetric and $|Z_{ij}|\le\delta$, then

$$
\begin{aligned}
|v^TZv|
&\le\delta\sum_{i,j}|v_iv_j|\\
&\le\frac{\delta}{2}\sum_{i,j}(v_i^2+v_j^2)
=\delta n\sum_i v_i^2.
\end{aligned}
\tag{2.5}
$$

The second inequality follows from $(|v_i|-|v_j|)^2\ge0$. Taking $\delta=1/n^2$ in (2.5) proves that $I/n+S_G(u)\succeq0$ for every array in this box. The construction realizes its prescribed symmetric averages on the edges with trace one, also when the graph is edgeless.

## 3. Duality at the optimum

### 3.1. Compactness and weak duality

**Proof of Theorem 1.1.** Write $X=R^TR$ for a real positive semidefinite matrix $X$. For each pair of indices,

$$
|X_{ij}|\le\sum_k|R_{ki}R_{kj}|
\le\frac12\sum_k(R_{ki}^2+R_{kj}^2)
=\frac{X_{ii}+X_{jj}}2.
$$

When $\operatorname{tr}X=1$, each diagonal entry lies in $[0,1]$, and hence $|X_{ij}|\le1$. The trace-one positive semidefinite slice is closed and contained in the compact box $[-1,1]^{V\times V}$. Intersecting it with the closed edge constraints gives the compact set $\mathcal F(G)$. This set is nonempty: for any $i\in V$, the matrix $e_ie_i^T$ has trace one, is positive semidefinite, and vanishes on all edges. Consequently the continuous linear objective attains its maximum. It also attains a finite minimum on the whole trace-one positive semidefinite slice; let $L$ be a lower bound for that minimum.

For weak duality, take $S=tI-C+Y\succeq0$ with $Y$ supported on the edges. If $X\in\mathcal F(G)$, then $\langle Y,X\rangle=0$ because each product $Y_{ij}X_{ij}$ vanishes, including on the diagonal. The Schur product theorem gives $S\odot X\succeq0$. Evaluating its quadratic form on the vector of ones,

$$
\begin{aligned}
0&\le\boldsymbol{1}^T(S\odot X)\boldsymbol{1}\\
 &=\langle S,X\rangle\\
 &=t\operatorname{tr}X-\langle C,X\rangle+\langle Y,X\rangle
 =t-\langle C,X\rangle .
\end{aligned}
\tag{3.1}
$$

Taking the maximum over $X\in\mathcal F(G)$ gives $p_C(G)\le t$ for every dual feasible value.

### 3.2. A supporting functional with positive objective coefficient

Set $p=p_C(G)$ and consider the subset of $\mathbb R^{V\times V}\times\mathbb R$ given by

$$
\mathcal H=\left\{(u,z):
\begin{array}{l}
\text{there exists }X\succeq0,\ \operatorname{tr}X=1,\\
X_{ij}=(u_{ij}+u_{ji})/2\text{ for }ij\in E,\\
z\le\langle C,X\rangle-L
\end{array}\right\}.
\tag{3.2}
$$

The set is convex. In fact, if $X_1$ and $X_2$ witness $(u_1,z_1)$ and $(u_2,z_2)$, then $\alpha X_1+(1-\alpha)X_2$ witnesses the corresponding convex combination for $0\le\alpha\le1$. All the constraints in (3.2) are preserved by this operation.

For every $u$ in the closed box of radius $1/n^2$, the matrix $I/n+S_G(u)$ supplies the required edge entries, by (2.5). Its objective is at least $L$, so $(u,0)$ and every $(u,z)$ with $z\le0$ belong to $\mathcal H$. In particular,

$$
\{u:|u_{ij}|<1/n^2\text{ for all }i,j\}
\times(-\infty,0)\subseteq\mathcal H.
\tag{3.3}
$$

This is a nonempty open set in the full coordinate space. On the other hand, if $(0,z)\in\mathcal H$, its witnessing matrix is in $\mathcal F(G)$, and therefore $z\le p-L$. A primal maximizer gives $(0,p-L)\in\mathcal H$. Every neighborhood of this point contains $(0,p-L+\varepsilon)$ for some $\varepsilon>0$, which cannot belong to $\mathcal H$. Thus $(0,p-L)$ is not interior.

The following lemma isolates the part of the separation argument that does not depend on graphs.

**Lemma 3.1 (nondegenerate support).** Let $U$ be a real normed vector space and let $\mathcal S\subseteq U\times\mathbb R$ be convex with nonempty interior. Suppose $(0,q)\notin\operatorname{int}\mathcal S$, $(0,q-1)\in\mathcal S$, and for every $x\in U$ there is an $a>0$ with $(ax,0)\in\mathcal S$. Then there is a continuous linear functional $f(x,z)=\ell(x)+\beta z$ with $\beta>0$ such that

$$
\ell(x)+\beta z\le\beta q
\qquad ((x,z)\in\mathcal S).
\tag{3.4}
$$

**Proof of Lemma 3.1.** By geometric Hahn–Banach separation in a real normed space, there is a nonzero continuous linear functional $f$ with $f(x,z)<f(0,q)$ on $\operatorname{int}\mathcal S$. A convex set with nonempty interior is contained in the closure of its interior: if $y$ is interior and $s\in\mathcal S$, then $(1-\alpha)s+\alpha y$ is interior for $0<\alpha\le1$ and tends to $s$ as $\alpha\downarrow0$. Continuity therefore extends the weak inequality $f(x,z)\le f(0,q)$ to all of $\mathcal S$. This is the supporting-point separation theorem `geometric_hahn_banach_of_nonempty_interior_point` in mathlib [6]. Let $\ell(x)=f(x,0)$ and $\beta=f(0,1)$; linearity gives the decomposition in (3.4).

Evaluating at $(0,q-1)$ gives $\beta(q-1)\le\beta q$, so $\beta\ge0$. If $\beta=0$, then $\ell(x)\le0$ on the projection of $\mathcal S$. Given $x\in U$, choose positive $a,b$ such that $(ax,0)$ and $(-bx,0)$ belong to $\mathcal S$. We obtain $a\ell(x)\le0$ and $-b\ell(x)\le0$, which force $\ell(x)=0$. This holds for every $x$, contradicting $f\ne0$. Hence $\beta>0$. $\square$

Returning to Theorem 1.1, apply Lemma 3.1 to $\mathcal S=\mathcal H$ and $q=p-L$. The point $(0,p-L-1)$ is witnessed by a primal maximizer. For any array $x$, a sufficiently small positive multiple $ax$ lies in the box in (3.3), and $(ax,0)\in\mathcal H$ by the closed-box argument above. We obtain

$$
\ell(u)+\beta z\le\beta(p-L)
\qquad ((u,z)\in\mathcal H),\qquad \beta>0.
$$

### 3.3. From the functional to a matrix certificate

Let $E^{ij}$ be the coordinate matrix with its only nonzero entry, equal to one, at $(i,j)$. Define $B_{ij}=\ell(E^{ij})$ on the edges and $B_{ij}=0$ elsewhere. Take any trace-one positive semidefinite matrix $X$, without imposing the edge zero constraints, and set $u_{ij}=X_{ij}$ on the edges and $u_{ij}=0$ elsewhere. Because $X$ is symmetric, $(u,\langle C,X\rangle-L)\in\mathcal H$. Expanding $u$ in the coordinate basis gives

$$
\ell(u)=\sum_{i,j}\ell(E^{ij})u_{ij}=\langle B,X\rangle .
$$

The supporting inequality therefore reads

$$
\langle B,X\rangle+\beta(\langle C,X\rangle-L)
\le\beta(p-L).
$$

Canceling the common term $-\beta L$ and dividing by $\beta>0$ yields

$$
\langle C,X\rangle+\frac{\langle B,X\rangle}{\beta}\le p .
\tag{3.5}
$$

Let

$$
Y=-\frac{B+B^T}{2\beta}.
\tag{3.6}
$$

Both $B$ and $B^T$ vanish off the edges. Thus $Y$ is symmetric and supported on the edges, and for every symmetric $X$ we have $\langle B^T,X\rangle=\langle B,X\rangle$. It follows that $\langle Y,X\rangle=-\langle B,X\rangle/\beta$, so (3.5) implies

$$
\langle pI-C+Y,X\rangle
=p-\langle C,X\rangle-\frac{\langle B,X\rangle}{\beta}
\ge0
$$

throughout the trace-one positive semidefinite slice.

It remains to show that the symmetric matrix $S=pI-C+Y$ is itself positive semidefinite. For a nonzero real vector $v$, take $X=vv^T/(v^Tv)$. This matrix is positive semidefinite and has trace one, so

$$
0\le\langle S,X\rangle=\frac{v^TSv}{v^Tv}.
$$

Multiplying by $v^Tv>0$ gives $v^TSv\ge0$, which also holds at $v=0$. Thus $S\succeq0$. Equation (3.6) gives the dual certificate at the exact value $p=p_C(G)$. Weak duality (3.1) excludes every smaller dual feasible value, completing the proof of Theorem 1.1. $\square$

## 4. Application and formalization

Karger, Motwani, and Sudan [13] identify the strict vector chromatic number of a graph with the Lovász theta number of its complement. We recall the certificate that gives an optimal coloring. Let $G$ have an edge and write $t=\vartheta(\overline G)$, with $\overline G$ denoting its complement. Since $\vartheta(\overline G)\ge\omega(G)\ge2$ by Lovász's independence bound [1, Lemma 3], $t>1$. Applying Theorem 1.1 with $C=J$ to $\overline G$ gives

$$
Z=tI-J+Y\succeq0,\qquad Y_{ij}=0\text{ if }ij\notin E(\overline G).
$$

On the diagonal, $Z_{ii}=t-1$; on an edge of $G$, $Z_{ij}=-1$. The matrix $Z/(t-1)$ is therefore the Gram matrix of unit vectors whose inner product on each edge of $G$ is $-1/(t-1)$. Conversely, if $Q$ is the Gram matrix of a strict vector $k$-coloring with $k>1$, put $Y=(k-1)Q-kI+J$. Its diagonal and its entries on edges of $G$ vanish, and $kI-J+Y=(k-1)Q\succeq0$. Weak duality for $\overline G$ gives $t\le k$. Thus the minimum strict vector coloring parameter is attained at $t$. It is this optimal coloring that enters the compression argument of [8]; the two directions appear in `MycielskiTheta.theta_strict_vectors` and `MycielskiTheta.theta_le_of_strict_vectors`.

The proof uses the standard separation and matrix results in mathlib [6], but its organization matters for reuse. The estimate (2.5) applies to arbitrary symmetric perturbations, Lemma 3.1 is independent of matrices, and the final rank-one test characterizes positive semidefiniteness by pairing with trace-one positive semidefinite matrices. Together these lemmas give a route to dual attainment for any symmetric objective on the same graph-constrained feasible set.

The formal development [10] includes the specialization $C=J$, the general matrix objective, and the interval criterion. We used the theta specialization to formalize order and equality preservation for generalized Mycielski graphs. Strong duality and Rohn's criterion are classical; the note packages their direct proofs as reusable Lean declarations and illustrates how they fit together in a graph-theoretic application.

## Appendix A. Formal verification in Lean

The source [10] is written in Lean 4.36.0 [5], with [mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The separation theorem used in Lemma 3.1 is in [`Mathlib/Analysis/LocallyConvex/Separation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192). All declarations in Table A.1 are in the namespace `ThetaSDP`; we write the full name of `ThetaSDP.exists_dual_certificate` to distinguish it from Mu's declaration of the same name. Theorem 1.1 is formalized by `exists_matrixOpt_maximizer` and `matrixOpt_isLeast_dual`; their statements allow an arbitrary symmetric objective, including objectives with negative entries. The interval theorem and its graph specialization are `robust_diagonal_psd_iff` and `edge_box_psd_iff`. The latter is stated for a general scalar center $cI$; taking $c=1/n$ gives (2.3). Formula (2.4) is the spectral consequence proved in Section 2, and the observation about a general diagonal center is not needed by the Lean development.

For each declaration listed below, $\mathcal A$ denotes the output of `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The table lists all twenty-one declarations checked by `ThetaSDP/Audit.lean`.

| Statement or ingredient | Lean declarations | Axioms |
|---|---|---|
| Entry bound and compactness | `entry_mem_Icc`, `feasible_isCompact` | $\mathcal A$ |
| Theta primal attainment | `exists_theta_maximizer` | $\mathcal A$ |
| Theta upper certificate | `theta_le_of_majorant` | $\mathcal A$ |
| Abstract support lemma | `support_positive_objective` | $\mathcal A$ |
| Perturbation estimate | `psd_diagonal_add_of_entry_bound` | $\mathcal A$ |
| Theta edge hypograph | `box_mem_hypograph`, `exists_edge_support` | $\mathcal A$ |
| Rank-one test | `psd_of_nonneg_on_trace_one` | $\mathcal A$ |
| Theta dual attainment | `ThetaSDP.exists_dual_certificate` | $\mathcal A$ |
| All-ones matrix and theta bounds | `posSemidef_allOnes`, `objective_allOnes`, `theta_le_card` | $\mathcal A$ |
| General primal attainment and separation | `exists_matrixOpt_maximizer`, `exists_weighted_edge_support` | $\mathcal A$ |
| General duality | `matrixOpt_le_of_dual_certificate`, `exists_matrix_dual_certificate`, `matrixOpt_isLeast_dual` | $\mathcal A$ |
| Theta specialization | `matrixOpt_allOnes` | $\mathcal A$ |
| Interval and edge-box criteria | `robust_diagonal_psd_iff`, `edge_box_psd_iff` | $\mathcal A$ |

*Table A.1. Declarations and their axiom dependencies.*

To reproduce the verification with the toolchain pinned in `lean-toolchain`, run the following commands:

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git
cd lovasz-theta
git checkout b59078552224526c06b5d43229495ab8034ca3c4
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The build and the twenty-one axiom queries completed successfully in the [public verification run](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286). The formalization of Lovász's orthonormal bound and the capacity of the pentagon [9] is available at an earlier revision of the same repository.

For the application in Section 4, the Mycielski package at [revision f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9) imports the theta specialization from the library-only revision [a5cacd7](https://github.com/jtraverso/lovasz-theta/tree/a5cacd79836e585003ecd54e814c4436cb5282cf). Its [verification run](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942) checked seventy-six declarations and passed Palomar's preliminary mechanical verification (comparison of the independently stated order and equality theorems and checking by independent kernels). The general objective and interval-matrix extensions in this note are verified by Lean in [10].

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, the Lean formalization, and the preparation and revision of this manuscript. Claude Opus 5.5 (Anthropic) assisted with checking the mathematical results and reviewing the manuscript. Lean and mathlib were used to verify the results listed in Appendix A. The author remains responsible for the mathematical arguments, references, code, and presentation. No AI system is listed as an author.

## References

1. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985).

2. S. Boyd and L. Vandenberghe. *Convex Optimization*. Cambridge University Press, 2004. [DOI](https://doi.org/10.1017/CBO9780511804441) · [Book](https://web.stanford.edu/~boyd/cvxbook/).

3. F. Rendl. Semidefinite relaxations for integer programming. In M. Jünger et al. (eds.), *50 Years of Integer Programming 1958–2008*. Springer, 2010, 687–726. [DOI](https://doi.org/10.1007/978-3-540-68279-0_18) · [Author version](https://homepages.cwi.nl/~monique/ow-seminar-sdp/files/rendl_chapter.pdf).

4. J. Rohn. Positive definiteness and stability of interval matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 175–184. [DOI](https://doi.org/10.1137/S0895479891219216).

5. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, LNCS 12699, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

6. The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

7. J. Mu. *LovaszTheta*. Lean library, revision 37019ecfa2c34ce22c8a9fe9f54e97efb01c71df. [Duality.lean](https://github.com/jinshanmu/LovaszTheta/blob/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df/Lean/LovaszTheta/Duality.lean#L129-L277).

8. J. P. Traverso Gianini. *The Lovász theta number of generalized Mycielski graphs*. Preprint 1.0, 2026. [Preprint and source archive](https://github.com/jtraverso/generalized-mycielski-theta/releases/tag/v1.0).

9. J. P. Traverso Gianini. *Lovász's bound on the Shannon capacity*. Lean formalization, 2026. [Source](https://github.com/jtraverso/lovasz-theta/tree/2d506b5abca378d9133b5e3f1264a5316843c9a7).

10. J. P. Traverso Gianini. *ThetaSDP*. Lean library, 2026. [Source revision b59078552224526c06b5d43229495ab8034ca3c4](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4).

11. A. Ben-Tal and A. Nemirovski. *Lectures on Modern Convex Optimization: Analysis, Algorithms, and Engineering Applications*. MPS-SIAM Series on Optimization, SIAM, 2001. [DOI](https://doi.org/10.1137/1.9780898718829).

12. M. Hladík. Positive semidefiniteness and positive definiteness of a linear parametric interval matrix. In M. Ceberio and V. Kreinovich (eds.), *Constraint Programming and Decision Making: Theory and Applications*, Studies in Systems, Decision and Control, vol. 100, Springer, Cham, 2018, 77–88. [DOI](https://doi.org/10.1007/978-3-319-61753-4_11) · [Author version](https://arxiv.org/abs/1704.05782).

13. D. R. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45**(2) (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Author version](https://arxiv.org/abs/cs/9812008).
