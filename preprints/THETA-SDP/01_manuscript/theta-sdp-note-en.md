# Robust positive semidefinite completion: compatible reserves and attained duality in Lean

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research article · Draft 0.13 (Preprint 1.0 review candidate) · December 8, 2026**  
**Reserved DOI:** [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117)  
**Repository:** https://github.com/jtraverso/lovasz-theta

## Abstract

For a finite graph, consider symmetric partial matrices with prescribed edge entries in $[-1,1]$ and free nonedge entries. We compare two trace budgets for positive semidefinite (PSD) completion: the diagonal may either depend on the request or be fixed before it is known. Separation gives exact dual characterizations of both problems. Compatible star completions yield a common diagonal whose cost is a sum of Euclidean row norms, sharpening fractional vertex-cover bounds on dual certificates for the Lovász theta program. The budgets agree on chordal graphs and cycles. A reciprocal-coordinate convex program gives an exact formula on split graphs with all cross edges. On $K_{2,m}$ ($m\ge2$), by contrast, the two budgets differ precisely when $m$ is odd. On complete bipartite graphs the reserved budget is a scaled cone inclusion number of Nævdal and Woerdeman. For $p\ge2$ and $q\ge2^{\lceil\log_2 p\rceil}$, equality of the two budgets for $K_{p,q}$ is equivalent to the existence of a $p$ by $q$ sign matrix with orthogonal rows. The Lean development verifies the dual characterizations, compatible constructions, forest equality, completion under simplicial elimination, reciprocal clique constraints, the complete-split budget bounds, and exact two-hub separation; it also provides conic Slater duality at a finite primal supremum and its applications to theta and Max-Cut. The general matrix-norm and cone-inclusion identities, the partial Hadamard criterion and divisibility obstruction, and the cycle formula are proved mathematically rather than separately formalized in Lean.

**2020 Mathematics Subject Classification.** Primary 90C22, 68V20. Secondary 90C25, 05C50, 15B48, 65G40.

**Keywords.** Positive semidefinite completion, robust trace budgets, sparse PSD cones, conic duality, Lovász theta number, fractional covers, Lean.

## 1. Introduction

Let $G$ be a finite simple graph. Suppose a real number in $[-1,1]$ is prescribed on every edge, symmetrically, and all other entries of a matrix may be chosen to obtain a positive semidefinite (PSD) completion. How much trace suffices for every such request? There are two natural versions of the question: in the adaptive problem the diagonal can depend on the requested entries, whereas in the reserved problem one diagonal must work for all requests. Denote the corresponding optimal trace budgets by $B_{\mathrm{ad}}(G)$ and $B_{\mathrm{res}}(G)$.

The first main result is an exact dual expression for the adaptive budget (Theorem 10.1):

$$
B_{\mathrm{ad}}(G)=\max\{\|Y\|_1:I+Y\succeq0,\ 
Y_{ij}=0\text{ if }ij\notin E_G\},
$$

where $\|Y\|_1=\sum_{i,j}|Y_{ij}|$ counts both orientations. The common-diagonal condition of Theorem 10.2 instead tests supported PSD matrices with arbitrary diagonals. Thus the order of the choices is reflected directly in the dual constraints.

The second main result constructs common diagonals by adding compatible local PSD patches (Theorem 9.1). In a triangle-free graph, an allocation of each edge between its endpoints, with $\alpha_{ij}+\alpha_{ji}=1$ and $\alpha_{ij}\ge0$, gives the bound

$$
B_{\mathrm{res}}(G)\le
2\sum_i\left(\sum_{j\in N(i)}\alpha_{ij}^2\right)^{1/2}.
$$

Minimizing the right side is a second-order cone program. The same allocations bound sparse PSD corrections and improve the fractional vertex-cover estimates of Section 8.

Finally, the two budgets coincide for chordal graphs (Corollary 11.2), but equality fails in general. On $K_{2,m}$, for $m\ge2$, Theorem 11.5 gives

$$
\begin{aligned}
B_{\mathrm{ad}}(K_{2,m})&=2\sqrt{2\lfloor m/2\rfloor}
+2\sqrt{2\lceil m/2\rceil},\\
B_{\mathrm{res}}(K_{2,m})&=4\sqrt m.
\end{aligned}
$$

The gap is strict exactly when $m$ is odd. Section 11.3 relates the reserved budget on complete bipartite graphs to the cone inclusion numbers of Nævdal and Woerdeman [23, Section 4] and to the max-norm of the cross block. The adaptive budget involves the nuclear norm instead. For $q\ge 2^{\lceil\log_2 p\rceil}$, $p\ge2$, equality on $K_{p,q}$ is equivalent to the existence of $p$ orthogonal sign rows of length $q$.

The classical completion and sparse PSD cones [19, 20, 23], together with the trace- and max-norm factorizations [22], provide the setting for these comparisons. We use a direct separation argument and explicit common-diagonal constructions to study the change in the optimal budget when the diagonal is reserved in advance.

The problem grew out of formalizing graph optimization in Lean. Lovász [1, Theorem 4] expresses the theta number of a graph as the maximum of the sum of the entries of a positive semidefinite matrix with trace one and zeros on the edges. Its dual replaces the edge constraints by free coefficients, and the dual minimum is attained by [1, Theorem 3]. Lovász's proof of Theorem 4 uses separation in a space whose coordinates are edge products and an objective value, all obtained from rank-one matrices. The same semidefinite program appears in [3, Section 18.3.3 (Section 3.3 in the author version)].

We needed a formal proof of the attained certificate while studying the theta number of generalized Mycielski graphs [8], where the certificate supplies an optimal strict vector coloring. Jinshan Mu's library [7] uses geometric Hahn–Banach separation and rank-one tests in `approx_dual` to construct a certificate for each $t>\vartheta(G)$, and then takes a convergent subsequence of the corresponding matrices in `exists_dual_certificate`. We instead separate at the optimum, using a neighborhood of feasible perturbations to ensure that the coefficient of the objective is positive.

There is nothing specific to graphs about this last step. The trace-one program has the strictly feasible matrix $I/n$, and the Max-Cut relaxation has the strictly feasible matrix $I$. In either case, small perturbations of the equality constraints can be realized while keeping the objective bounded below. This is the usual geometric argument behind Slater's condition [2, Sections 5.2.3, 5.3.2, and 5.9.1; 11, Section 2.4]. We first isolate that argument in a conic form and then derive the matrix theorem used in both applications.

All matrices below are real. For a finite nonempty index set $V$ of cardinality $n$, let $\mathbb S^V$ denote the space of symmetric matrices indexed by $V$. We use the pairing $\langle C,X\rangle=\sum_{i,j\in V}C_{ij}X_{ij}$, which agrees with $\operatorname{tr}(CX)$ on symmetric matrices. Throughout, $X\succeq0$ means that $X$ is symmetric and $v^TXv\ge0$ for all $v$; $X\succ0$ requires strict inequality for every nonzero $v$.

Let $I_0$ be a finite set of equality indices, let $D_i\in\mathbb S^V$ for $i\in I_0$, and let $C\in\mathbb S^V$. Define

$$
\mathcal A(X)_i=\langle D_i,X\rangle,\qquad
\mathcal A^*(y)=\sum_{i\in I_0}y_iD_i.
\tag{1.1}
$$

**Theorem 1.1 (attained semidefinite duality).** Suppose $\mathcal F=\{X\in\mathbb S^V:X\succeq0,\ \mathcal A(X)=b\}$ contains a matrix $X_0\succ0$ and the supremum of the objective over $\mathcal F$ is finite. Then

$$
\sup_{X\in\mathcal F}\langle C,X\rangle
=
\min_{\substack{y\in\mathbb R^{I_0}\\
                    \mathcal A^*(y)-C\succeq0}}
\sum_{i\in I_0}y_i b_i.
\tag{1.2}
$$

The dual minimum is attained. If $\mathcal F$ is compact, the primal supremum is also a maximum. No linear independence of the matrices $D_i$ is required.

This is a classical consequence of conic duality under Slater's condition. Qatlib [15] formalizes dual attainment for complex Hermitian SDPs under primal Slater feasibility and a finite primal supremum. Chen [16] treats convex conic inequality programs under generalized Slater, with linearly independent affine equality rows. The conic theorem below works over a real normed primal space with a finite-dimensional space of equality coordinates, and permits redundant equality rows. Neither linear map needs to be assumed continuous on the whole primal space. The compact feasible sections in the two graph applications also give primal attainment. We work directly with mathlib matrices and keep both orientations of each edge in the theta program.

Section 2 proves the conic result, Section 3 passes to symmetric matrices, and Sections 4 and 5 apply the same theorem to the theta program and Max-Cut. Sections 6–8 study perturbation budgets and quantitative certificates. Sections 9–11 develop the robust completion problem, including chordal and complete bipartite graphs, and Section 12 discusses further directions. Appendix A identifies the Lean declarations.

## 2. Separation at the primal supremum

Let $M$ and $F$ be real vector spaces, with $F$ normed, and let $K\subseteq M$ be convex and closed under multiplication by nonnegative scalars. Let $T:M\to F$ and $c:M\to\mathbb R$ be linear. For a right-hand side $b\in F$, suppose the feasible section is nonempty and

$$
p=\sup\{c(X):X\in K,\ T(X)=b\}
\tag{2.1}
$$

is finite. Thus for every $\eta>0$ a feasible $X$ has $c(X)>p-\eta$, and every feasible objective value is at most $p$. The cone contains zero, since it is nonempty and is closed under scaling by zero.

### 2.1. A supporting functional with positive objective coefficient

**Lemma 2.1 (nondegenerate support).** Let $\mathcal S\subseteq F\times\mathbb R$ be convex with nonempty interior. Suppose $(0,q)\notin\operatorname{int}\mathcal S$, $(0,q-1)\in\mathcal S$, and for each $u\in F$ there is an $a>0$ with $(au,0)\in\mathcal S$. There is a continuous linear functional

$$
f(u,z)=\ell(u)+\beta z,\qquad \beta>0,
\quad
\ell(u)+\beta z\le\beta q\quad ((u,z)\in\mathcal S).
\tag{2.2}
$$

**Proof.** Geometric Hahn–Banach separation in a real normed space gives a nonzero continuous linear functional $f$ strictly separating the open convex set $\operatorname{int}\mathcal S$ from the point $(0,q)$. Every point of $\mathcal S$ belongs to the closure of its interior. Indeed, if $s\in\mathcal S$ and $v$ is interior, choose a ball of radius $r>0$ about $v$ contained in $\mathcal S$. For $0<a\le1$, convexity puts the ball of radius $ar$ about $(1-a)s+av$ in $\mathcal S$, and these centers tend to $s$ as $a$ tends to zero. Continuity therefore gives $f(u,z)\le f(0,q)$ on $\mathcal S$. In mathlib [6], this is the supporting-point theorem `geometric_hahn_banach_of_nonempty_interior_point`.

Set $\ell(u)=f(u,0)$ and $\beta=f(0,1)$. Linearity gives $f(u,z)=\ell(u)+\beta z$. Evaluating at $(0,q-1)$ yields $\beta(q-1)\le\beta q$, so $\beta\ge0$. If $\beta=0$, then $\ell(u)\le0$ whenever $(u,z)\in\mathcal S$ for some $z$. Apply the hypothesis to both $u$ and $-u$, obtaining positive numbers $a$ and $a'$ such that $(au,0),(-a'u,0)\in\mathcal S$. It follows that $a\ell(u)\le0$ and $-a'\ell(u)\le0$, whence $\ell(u)=0$. This holds for every $u$, contradicting $f\ne0$. Thus $\beta>0$. $\square$

### 2.2. A local lift and the dual functional

Assume there are $\varepsilon>0$ and $L\in\mathbb R$ such that

$$
\|u\|<\varepsilon
\ \Longrightarrow\
\exists X\in K:\quad T(X)=b+u,\quad c(X)\ge L .
\tag{2.3}
$$

This hypothesis concerns a neighborhood of the right-hand side. It does not require compactness of the perturbed sections or a bound on their optimal values.

**Theorem 2.2 (duality from a local lift).** Under (2.1) and (2.3), there is a linear functional $y:F\to\mathbb R$ such that

$$
y(b)=p,\qquad c(X)\le y(T(X))\quad(X\in K).
\tag{2.4}
$$

In particular, the dual minimum is attained.

**Proof.** Consider the shifted hypograph

$$
\mathcal H=\{(u,z):\exists X\in K,\ 
 T(X)=b+u,\ z\le c(X)-L\}.
\tag{2.5}
$$

If $X$ and $X'$ witness two points of $\mathcal H$, then their convex combination witnesses the corresponding combination of the points, since $T$ and $c$ are linear. Thus $\mathcal H$ is convex. By (2.3) it contains the open set $B(0,\varepsilon)\times(-\infty,0)$. If $(0,z)\in\mathcal H$, the witnessing $X$ is feasible for (2.1), and $z\le c(X)-L\le p-L$. Choose a feasible $X$ with objective greater than $p-1$. It witnesses $(0,p-L-1)\in\mathcal H$. The point $(0,p-L)$ is not interior, whether or not it belongs to $\mathcal H$: arbitrarily close points directly above it have second coordinate greater than $p-L$.

For each $u\in F$ choose $a>0$ sufficiently small that $\|au\|<\varepsilon$. The local lift implies $(au,0)\in\mathcal H$. Lemma 2.1 now gives a supporting functional with $\beta>0$ at $(0,p-L)$. For any $X\in K$, the point $(T(X)-b,c(X)-L)$ is in $\mathcal H$, so

$$
\ell(T(X)-b)+\beta(c(X)-L)\le\beta(p-L).
$$

Canceling the common term $-\beta L$, dividing by $\beta$, and setting $y=-\ell/\beta$ gives

$$
c(X)-y(T(X))\le p-y(b)\qquad(X\in K).
\tag{2.6}
$$

For any $r\ge0$, $rX\in K$. By linearity (2.6) implies $r(c(X)-y(T(X)))\le p-y(b)$. If the expression in parentheses were positive, the left side would exceed the fixed right side for large enough $r$. Therefore $c(X)\le y(T(X))$ on $K$.

Taking $X=0$ in (2.6) yields $y(b)\le p$. For every feasible $X$, the inequality just proved gives $c(X)\le y(b)$. Taking the supremum gives the reverse inequality $p\le y(b)$, proving (2.4). For any other dual feasible $y'$ the same argument gives $y'(b)\ge p$, so $y$ minimizes the dual objective. No primal maximizer is needed. $\square$

### 2.3. Slater's condition and redundant equalities

**Theorem 2.3 (conic Slater duality).** Suppose $M$ and $F$ are real normed spaces, with $F$ finite-dimensional. Let $K$, $T$, and $c$ be as above. If there is a point $X_0\in\operatorname{int}K$ with $T(X_0)=b$ and the supremum (2.1) is finite, then there exists a linear functional $y:F\to\mathbb R$ such that

$$
y(b)=p,\qquad c(X)\le y(T(X))\quad(X\in K).
\tag{2.7}
$$

If $M$ is finite-dimensional and the feasible section is compact, there is in addition a primal maximizer $X_*$ with $c(X_*)=y(b)$.

**Proof.** First suppose $T$ is onto. Choose a basis $(e_i)$ of $F$ and choose $v_i\in M$ with $T(v_i)=e_i$. The linear map $P:F\to M$ determined by $P(e_i)=v_i$ satisfies $T\circ P=\operatorname{id}_F$. It is continuous because its domain is finite-dimensional. The composition $c\circ P$ is continuous for the same reason, even if $c$ is not assumed continuous on $M$.

Put $L=c(X_0)-1$. The set

$$
\{u:X_0+P(u)\in\operatorname{int}K,\quad c(X_0)+(c\circ P)(u)>L\}
$$

is open and contains zero. Hence it contains some ball $B(0,\varepsilon)$. For $u$ in the ball, $X=X_0+P(u)$ belongs to $K$, satisfies $T(X)=b+u$, and has $c(X)>L$. This is precisely (2.3), so Theorem 2.2 supplies the dual functional.

If $T$ is not onto, let $R=\operatorname{range}T\subseteq F$. Since $b=T(X_0)$, we may regard $T$ as an onto map into the finite-dimensional normed space $R$, with the same feasible section and objective supremum. The first part of the proof supplies a linear functional $y_R$ on $R$. Extend a basis of $R$ to a basis of $F$ and extend $y_R$ by zero on the added vectors. For the resulting $y$, both $y(b)$ and $y(T(X))$ agree with the corresponding values of $y_R$. This proves (2.7).

When the primal space is finite-dimensional, $c$ is continuous. If the feasible section is compact, the maximum is attained there by the extreme value theorem. $\square$

The local-lift argument needs neither closedness of the cone nor compactness of any perturbed section. The finite-dimensionality of the equality coordinates is used to choose a continuous section of $T$ and to obtain a continuous objective on that section. The restriction to the range is important: a full box of right-hand-side perturbations need not exist in the original coordinates if some equality rows are redundant.

## 3. Passing to semidefinite programs

### 3.1. A neighborhood of a positive definite matrix

The positive semidefinite cone has interior in the space of symmetric matrices, not in the space of all real matrices. We use the entrywise maximum norm on $\mathbb S^V$. For a symmetric perturbation $Z$ with $|Z_{ij}|\le\delta$ and $\delta\ge0$,

$$
\begin{aligned}
|v^TZv|
&\le\delta\sum_{i,j}|v_iv_j|\\
&\le\frac{\delta}{2}\sum_{i,j}(v_i^2+v_j^2)
=\delta n\sum_i v_i^2 .
\end{aligned}
\tag{3.1}
$$

The second inequality follows from $(|v_i|-|v_j|)^2\ge0$.

If $X_0\succ0$, let $\eta>0$ be its least eigenvalue. The spectral theorem gives $X_0-\eta I\succeq0$. Whenever $Z$ is symmetric and $\|Z\|_\infty<\eta/n$, (3.1) gives

$$
v^T(\eta I+Z)v\ge
(\eta-n\|Z\|_\infty)\sum_i v_i^2\ge0.
$$

It follows that $X_0+Z=(X_0-\eta I)+(\eta I+Z)$ is positive semidefinite. Thus $X_0$ is interior to the cone relative to $\mathbb S^V$. The formal proof uses the positive scalar spectral margin and the elementary perturbation estimate (3.1).

### 3.2. The matrix dual certificate

**Proof of Theorem 1.1.** The cone $K=\{X\in\mathbb S^V:X\succeq0\}$ is convex, contains zero, and is closed under multiplication by nonnegative scalars. By Section 3.1 the hypothesis $X_0\succ0$ places the feasible point in its interior. Theorem 2.3 with $T=\mathcal A$ and $c(X)=\langle C,X\rangle$ gives a linear functional on $\mathbb R^{I_0}$ with value $p$ at $b$, where $p$ is the primal supremum. Evaluating the functional on the coordinate basis identifies it with a vector $y$. Its value on $u$ is $\sum_i y_i u_i$, so (2.7) reads

$$
\begin{aligned}
\sum_i y_i b_i&=p,\\
\langle\mathcal A^*(y)-C,X\rangle&\ge0
\qquad (X\succeq0).
\end{aligned}
\tag{3.2}
$$

Write $S=\mathcal A^*(y)-C$. This matrix is symmetric because each $D_i$ and $C$ is symmetric. Testing (3.2) on $vv^T$ gives $v^TSv\ge0$, hence $S\succeq0$. Equivalently, it is enough to test the normalized rank-one matrices $vv^T/(v^Tv)$ for $v\ne0$, each of which has trace one. This is the form of the rank-one test used by the Lean library.

For weak duality, suppose $\widetilde X\in\mathcal F$ and $\widetilde y$ satisfies $\widetilde S=\mathcal A^*(\widetilde y)-C\succeq0$. The Schur product theorem gives $\widetilde S\odot\widetilde X\succeq0$. Evaluating its quadratic form on the vector of ones yields

$$
\begin{aligned}
0&\le\boldsymbol 1^T(\widetilde S\odot\widetilde X)\boldsymbol 1\\
 &=\langle\widetilde S,\widetilde X\rangle\\
 &=\sum_i\widetilde y_i b_i-\langle C,\widetilde X\rangle.
\end{aligned}
\tag{3.3}
$$

Thus every primal feasible value is bounded above by every dual feasible value. The equality and feasibility in (3.2) prove dual attainment at the primal supremum. If the section is compact, primal attainment follows as in Theorem 2.3. $\square$

For example, consider the supremum of $-X_{11}$ over real symmetric $2\times2$ positive semidefinite matrices with $X_{12}=1$. The matrix with diagonal entries two and off-diagonal entries one is strictly feasible. For any $a>0$, the matrix with diagonal entries $a$ and $1/a$ and off-diagonal entries one is feasible. The supremum is zero, but $X_{11}=0$ would force $X_{12}=0$ by positive semidefiniteness. The dual multiplier zero gives a feasible slack with diagonal $(1,0)$ and objective zero. This illustrates why finite supremum and primal attainment are different hypotheses.

We will use a compactness observation for both graph programs. If $X\succeq0$ and $X=R^TR$ is a real Gram factorization, then

$$
|X_{ij}|
\le\sum_k|R_{ki}R_{kj}|
\le\frac12\sum_k(R_{ki}^2+R_{kj}^2)
=\frac{X_{ii}+X_{jj}}2 .
\tag{3.4}
$$

The Cauchy–Schwarz inequality applied to the same Gram factorization also gives

$$
|X_{ij}|^2\le X_{ii}X_{jj},\qquad
|X_{ij}|\le\sqrt{X_{ii}X_{jj}}\le\frac{X_{ii}+X_{jj}}2.
\tag{3.5}
$$

For the last inequality, square both sides and use $(X_{ii}-X_{jj})^2\ge0$. All diagonal entries are nonnegative. In particular, the trace-one positive semidefinite slice has entries in $[-1,1]$ and is closed, hence compact. The cone is closed because symmetry and the inequalities $v^TXv\ge0$ are closed conditions.

## 4. The Lovász theta program

### 4.1. All ordered pairs as equality rows

Let $G=(V,E_G)$ be a finite simple graph with at least one vertex; we write $ij\in E_G$ when $i$ and $j$ are adjacent. For symmetric $C$ put

$$
\begin{aligned}
\mathcal F(G)&=\{X\succeq0:\operatorname{tr}X=1,\ 
                      X_{ij}=0\text{ for }ij\in E_G\},\\
p_C(G)&=\max_{X\in\mathcal F(G)}\langle C,X\rangle.
\end{aligned}
\tag{4.1}
$$

The maximum exists by (3.4), the closed edge constraints, and feasibility of $I/n$. For $C=J$, the matrix of ones, this is the usual $\vartheta(G)$.

**Corollary 4.1 (graph duality).** For every real symmetric objective $C$,

$$
p_C(G)=
\min\{t\in\mathbb R:\exists Y,\ tI-C+Y\succeq0,\ 
                  Y_{ij}=0\text{ if }ij\notin E_G\}.
\tag{4.2}
$$

The minimum is attained.

**Proof.** Use the index set $\{*\}\sqcup(V\times V)$ for the equality rows. Let $E^{ij}$ have its only nonzero entry, equal to one, at $(i,j)$, and set

$$
D_*=I,\quad b_*=1,\qquad
D_{ij}=
\begin{cases}
(E^{ij}+E^{ji})/2,&ij\in E_G,\\
0,&ij\notin E_G,
\end{cases}
\quad b_{ij}=0.
\tag{4.3}
$$

For symmetric $X$, $\langle D_{ij},X\rangle=X_{ij}$ on an edge and is zero otherwise. Thus $\mathcal A(X)=b$ is precisely the trace and edge constraints of (4.1). The system keeps both orientations of every edge, and its nonedge rows are zero. Theorem 1.1 applies without removing any of these rows: $\mathcal F(G)$ is compact and $I/n\succ0$ is feasible.

For the attained multiplier $y$, let $t=y_*$ and $Y=\sum_{i,j}y_{ij}D_{ij}$. Every summand of $Y$ is supported on the edges. The dual slack is $tI-C+Y$, and the dual objective $\sum_r y_r b_r$ is $t$. Equation (1.2) therefore gives $t=p_C(G)$ with the required certificate. Conversely, if $X\in\mathcal F(G)$ and $tI-C+Y\succeq0$ with $Y$ supported on the edges, then $\langle Y,X\rangle=0$. The Schur product argument of (3.3) gives $\langle C,X\rangle\le t$. This proves (4.2). $\square$

For $C=J$, (4.2) is Lovász's attained dual [1, Theorem 3]. In his formulation $\vartheta(G)$ is the minimum of the largest eigenvalue of a symmetric matrix $A$ with $A_{ij}=1$ off the edges, including the diagonal. Taking $Y=J-A$ gives the certificate in (4.2) at the optimum.

### 4.2. Why the attained certificate is useful for Mycielski graphs

Karger, Motwani, and Sudan [13] identify the strict vector chromatic number with the Lovász theta number of the complement. Let $G$ have an edge, and put $t=\vartheta(\overline G)$. By [1, Lemma 3], $t\ge\alpha(\overline G)=\omega(G)\ge2$. Apply Corollary 4.1 to $\overline G$ with objective $J$ to get

$$
Z=tI-J+Y\succeq0,\qquad Y_{ij}=0\ \text{if }ij\notin E_{\overline G}.
\tag{4.4}
$$

The diagonal of $Z$ equals $t-1$, since the graph has no loops. On an edge of $G$, which is a nonedge of its complement, $Z_{ij}=-1$. A Gram factorization of $Z/(t-1)$ therefore gives unit vectors whose inner products on the edges of $G$ all equal $-1/(t-1)$.

Conversely, let $Q$ be the Gram matrix of a strict vector $k$-coloring with $k>1$. Then $Q\succeq0$, $Q_{ii}=1$, and $Q_{ij}=-1/(k-1)$ on the edges of $G$. Put $Y=(k-1)Q-kI+J$. Its diagonal and its entries on the edges of $G$ vanish, so it is supported on $E_{\overline G}$. Since $kI-J+Y=(k-1)Q\succeq0$, weak duality for $\overline G$ yields $t\le k$. Hence the minimum coloring parameter is attained at $t$. This is the strict vector coloring that enters the compression argument for generalized Mycielski graphs in [8].

## 5. The Max-Cut relaxation

For a finite nonempty set $V$, the elliptope is the set of positive semidefinite matrices with diagonal one. Given a real symmetric objective $C$, consider

$$
q_C=\max\{\langle C,X\rangle:X\succeq0,\ X_{ii}=1\ (i\in V)\}.
\tag{5.1}
$$

**Corollary 5.1 (diagonal duality).** For every real symmetric $C$,

$$
q_C=\min\left\{\sum_{i\in V}y_i:
                    \operatorname{diag}(y)-C\succeq0\right\},
\tag{5.2}
$$

with attainment on both sides.

**Proof.** The elliptope is closed. By (3.4), every entry lies in $[-1,1]$, so the set is compact. Equivalently, one may first scale each feasible matrix by $1/n$ to use the trace-one bound. The identity matrix is strictly feasible. Take the equality rows $D_i=E^{ii}$ and $b_i=1$; their pairing with $X$ gives $X_{ii}$, and their adjoint sum is $\operatorname{diag}(y)$. Theorem 1.1 gives an attained primal optimizer and a dual vector with $\operatorname{diag}(y)-C\succeq0$ and $\sum_i y_i=q_C$. $\square$

In particular, let $W=(w_{ij})$ be a symmetric matrix of nonnegative edge weights, with zero entries for missing edges. Its weighted Laplacian is $\mathcal L_W=\operatorname{diag}(\sum_j w_{ij})-W$. For a sign vector $s\in\{-1,1\}^V$,

$$
\left\langle\frac14\mathcal L_W,ss^T\right\rangle
=\frac14\sum_{i,j}w_{ij}(1-s_i s_j)
=\sum_{\substack{\{i,j\}\subseteq V\\s_i\ne s_j}}w_{ij}.
\tag{5.3}
$$

The last sum is over unordered pairs. Each crossing edge contributes twice to the preceding ordered-pair sum, with $1-s_i s_j=2$ each time. A diagonal weight makes no contribution. Thus dropping the sign-vector restriction and retaining $X\succeq0$ and $X_{ii}=1$ gives the Goemans–Williamson relaxation [14]. Corollary 5.1 proves

$$
\max_{\substack{X\succeq0\\X_{ii}=1}}
\left\langle\frac14 \mathcal L_W,X\right\rangle
=
\min_{\operatorname{diag}(y)-\mathcal L_W/4\succeq0}\sum_i y_i,
\tag{5.4}
$$

and the two optimizers exist. The Lean theorem holds for arbitrary symmetric real $W$; nonnegative edge weights are used here for the usual Max-Cut interpretation. Randomized rounding and its approximation ratio are outside the scope of this article.

For example, take the triangle with unit edge weights. Here $\mathcal L_W=3I-J$, and

$$
X=\frac32 I-\frac12J,\qquad y_i=\frac34\quad(i\in V)
$$

give a feasible primal and dual pair. The eigenvalues of $X$ are $0,3/2,3/2$, its diagonal is one, and the dual slack is $J/4\succeq0$. Since $\langle J,X\rangle=0$, the primal value is $(3/4)\operatorname{tr}X=9/4=\sum_i y_i$. The relaxation has value $9/4$, whereas the largest cut has weight two. This example illustrates the use of a matching pair of certificates without requiring a rounding algorithm.

The two graph programs use different equality maps, but the same matrix Slater theorem. Table 1 summarizes the hypotheses and the form of the resulting dual slack.

| Program | Strictly feasible matrix | Equality rows | Dual slack |
|---|---|---|---|
| Theta, arbitrary symmetric objective $C$ | $I/n$ | Trace and all ordered edge coordinates | $tI-C+Y$ |
| Elliptope, arbitrary symmetric objective $C$ | $I$ | Diagonal coordinates | $\operatorname{diag}(y)-C$ |
| Weighted Max-Cut relaxation | $I$ | Diagonal coordinates | $\operatorname{diag}(y)-\mathcal L_W/4$ |

*Table 1. The same attained matrix duality theorem applied to the trace-one and unit-diagonal sections.*

## 6. Quantitative perturbation bounds

The neighborhood used to prove dual attainment also gives information about the size of the dual variables. This is a familiar role of the multipliers in perturbation and sensitivity analysis [2, Section 5.6]. Here we derive a bound directly from a coordinate box, then compute the largest admissible radius of the particular graph perturbation we use.

### 6.1. A box bounds the multipliers

**Theorem 6.1 (multiplier bound).** Let $T:M\to\mathbb R^{I_0}$ and $c:M\to\mathbb R$ be linear, with $I_0$ finite, and let $K\subseteq M$. Suppose $\delta>0$ and that for every $u$ with $|u_i|\le\delta$ there is an $X\in K$ with

$$
T(X)=b+u,\qquad c(X)\ge L.
\tag{6.1}
$$

If a vector $y$ satisfies $c(X)\le\sum_i y_i T(X)_i$ for all $X\in K$ and $\sum_i y_i b_i=p$, then

$$
\|y\|_1=\sum_i|y_i|\le\frac{p-L}{\delta}.
\tag{6.2}
$$

**Proof.** Take $u_i=-\delta$ for $y_i\ge0$ and $u_i=\delta$ otherwise. Then $y_i u_i=-\delta|y_i|$. A witness $X$ from (6.1) satisfies

$$
L\le c(X)\le\sum_i y_i(b_i+u_i)
=p-\delta\sum_i|y_i|.
$$

Rearranging and using $\delta>0$ proves (6.2). $\square$

In particular, if $p$ is the primal optimum, the bound applies to every optimal multiplier. With redundant equality rows, a full box as in (6.1) generally cannot be realized in the original coordinate space. One can use coordinates on the range instead; there need not be a bound on all extensions of a multiplier outside that range.

The same calculation bounds the normalized coefficient of the supporting functional in Lemma 2.1. Suppose the coordinate box of radius $\delta$ at height zero lies in $\mathcal S$ and $f(u,0)=\ell(u)\le f(0,q)=\beta q$ there. Write $\ell(u)=\sum_i a_i u_i$ and choose $u_i=\delta$ if $a_i\ge0$ and $u_i=-\delta$ otherwise. Then $\delta\sum_i|a_i|\le\beta q$, so $\sum_i|a_i/\beta|\le q/\delta$. Both formulations are useful: one bounds the functional produced by separation, and the other starts with an arbitrary dual certificate.

### 6.2. A single test for an interval of matrices

Rohn [4] characterizes positive semidefiniteness of all symmetric matrices in an interval with symmetric midpoint $M_0$ and symmetric entrywise nonnegative radius $W$. His criterion is $v^TM_0v-|v|^TW|v|\ge0$ for every real vector $v$; see also Theorem 1 of the author version of [12]. For a diagonal midpoint $D$, this is a test of one matrix.

**Theorem 6.2 (diagonal-center interval criterion).** Let $D$ be real diagonal and let $W=W^T$ have nonnegative entries. Then

$$
\begin{aligned}
&D+Z\succeq0\quad\text{for all }Z=Z^T,\ |Z_{ij}|\le W_{ij}\\
&\hspace{20mm}\Longleftrightarrow\quad D-W\succeq0.
\end{aligned}
\tag{6.3}
$$

**Proof.** Necessity follows by taking $Z=-W$. For sufficiency, put $a_i=|v_i|$ for a real vector $v$. We have $Z_{ij}v_iv_j\ge-W_{ij}a_i a_j$ and $v^TDv=a^TDa$, since $D$ is diagonal. Hence

$$
v^T(D+Z)v\ge a^TDa-\sum_{i,j}W_{ij}a_i a_j
=a^T(D-W)a\ge0.
$$

Symmetry gives $D+Z\succeq0$. $\square$

The scalar center $D=c_0 I$ is a special case.

For a nonnegative symmetric matrix $A_0$, write $\rho(A_0)=\max_i|\lambda_i(A_0)|$ for its spectral radius. For $d\ge0$, the spectral theorem says that $c_0 I-dA_0\succeq0$ if and only if $d\lambda_i(A_0)\le c_0$ for each $i$. If the matrix is positive semidefinite, Theorem 6.2 with $D=c_0I$ and $W=dA_0$ permits the perturbation $Z=dA_0$ as well. Thus $c_0I+dA_0\succeq0$, which implies $-d\lambda_i(A_0)\le c_0$. Taking both inequalities over all eigenvalues gives $d\rho(A_0)\le c_0$. Conversely, this bound implies $d\lambda_i(A_0)\le c_0$ for all $i$, giving

$$
c_0I-dA_0\succeq0
\quad\Longleftrightarrow\quad
d\rho(A_0)\le c_0 .
\tag{6.4}
$$

This proof of the spectral criterion uses the interval result directly, rather than a separate Perron eigenvector argument.

### 6.3. The radius of the graph perturbation

Write $A_G$ for the adjacency matrix of $G$. For an array $u=(u_{ij})$ indexed by all ordered pairs, define

$$
(S_G(u))_{ij}=
\begin{cases}
(u_{ij}+u_{ji})/2,&ij\in E_G,\\
0,&ij\notin E_G.
\end{cases}
\tag{6.5}
$$

This is symmetric and has zero diagonal. The matrix $I/n+S_G(u)$ always has trace one. The use of all ordered pairs avoids choosing an orientation of the edges. If $|u_{ij}|\le\delta$ for all $i,j$, then $|S_G(u)_{ij}|\le\delta(A_G)_{ij}$. The constant array $u_{ij}=-\delta$ gives $S_G(u)=-\delta A_G$.

**Corollary 6.3 (exact graph perturbation radius).** For $\delta\ge0$,

$$
\begin{split}
&\frac1nI+S_G(u)\succeq0\quad
 \text{for every }u\text{ with }|u_{ij}|\le\delta\\
&\hspace{10mm}\Longleftrightarrow\quad
\frac1nI-\delta A_G\succeq0
\quad\Longleftrightarrow\quad
\delta\rho(A_G)\le\frac1n .
\end{split}
\tag{6.6}
$$

If $G$ has an edge, the largest admissible radius is

$$
\delta_G=\frac{1}{n\rho(A_G)}.
\tag{6.7}
$$

**Proof.** Necessity in the first equivalence follows from the constant array just described, and sufficiency is Theorem 6.2. The second equivalence is (6.4). If $G$ has an edge, $A_G\ne0$. Since a real symmetric matrix is diagonalizable, not all its eigenvalues can be zero. Thus $\rho(A_G)>0$, and division gives (6.7), with equality included. If $G$ has no edges, $S_G(u)=0$ for every $u$, so every nonnegative radius is admissible. $\square$

The radius in (6.7) is optimal for the specified lift $u\mapsto I/n+S_G(u)$, rather than for arbitrary trace-one positive semidefinite completions. For comparison, choose an eigenvalue of $A_G$ of absolute value $\rho(A_G)$ and a corresponding nonzero eigenvector $v$. If $|v_i|$ is a largest absolute coordinate, the eigenvector equation gives $\rho(A_G)|v_i|\le\sum_{j:ij\in E_G}|v_j|\le\Delta(G)|v_i|$. Hence $\rho(A_G)\le\Delta(G)\le n-1$. For a graph with an edge this yields

$$
\delta_G\ge\frac1{n(n-1)}>\frac1{n^2}.
$$

The smaller radius $1/n^2$ is sufficient for a direct proof of graph duality without spectral theory, by (3.1). The original graph-specific proof using this radius is described in Appendix A.

### 6.4. Local and global bounds on edge corrections

Let $C$ be symmetric and suppose $S=tI-C+Y\succeq0$ with $Y$ supported on $E_G$. Since $S$ and $C$ are symmetric, so is $Y$. Let $m=|E_G|$ be the number of unordered edges, and write $\|Y\|_1=\sum_{i,j}|Y_{ij}|$ for the sum over ordered entries, not the induced matrix norm.

**Theorem 6.4 (local box bound).** Suppose $\delta>0$ and $\delta\rho(A_G)\le1/n$. For every array $u$ with $|u_{ij}|\le\delta$, put $X(u)=I/n+S_G(u)$. If $\langle C,X(u)\rangle\ge L$ throughout this box, then every supported correction at the feasible dual value $t$ satisfies

$$
\|Y\|_1\le\frac{t-L}{\delta}.
\tag{6.8}
$$

**Proof.** Choose $u_{ij}=-\delta$ when $Y_{ij}\ge0$ and $u_{ij}=\delta$ otherwise. The array is symmetric and satisfies the box constraints. By (6.6), $X=X(u)\succeq0$, with trace one. For an edge $ij$ we have $X_{ij}=u_{ij}$, so $Y_{ij}X_{ij}=-\delta|Y_{ij}|$; off the edges the same identity holds because $Y_{ij}=0$. Hence $\langle Y,X\rangle=-\delta\|Y\|_1$.

The Schur product argument gives

$$
0\le\langle S,X\rangle
=t-\langle C,X\rangle-\delta\|Y\|_1
\le t-L-\delta\|Y\|_1.
$$

Division by $\delta$ gives (6.8). $\square$

The lower bound in Theorem 6.4 is needed only on the explicit family of perturbations. A convenient choice, by expanding the pairing and using $|S_G(u)_{ij}|\le\delta$ on edges, is

$$
L=\frac{\operatorname{tr}C}{n}
-\delta\sum_{(i,j):\,ij\in E_G}|C_{ij}|.
$$

In contrast, a lower bound on the entire trace-one positive semidefinite slice also permits an elementary argument.

**Proposition 6.5 (entrywise bounds).** On every edge $ij$,

$$
|Y_{ij}|\le |C_{ij}|+t-\frac{C_{ii}+C_{jj}}2 .
\tag{6.9}
$$

If, in addition, $L$ is a global lower bound, meaning $\langle C,X\rangle\ge L$ for all $X\succeq0$ with $\operatorname{tr}X=1$, then

$$
|Y_{ij}|\le t-L\quad(ij\in E_G),\qquad
\|Y\|_1\le2m(t-L).
\tag{6.10}
$$

**Proof.** The absence of loops gives $S_{ii}=t-C_{ii}$, and on an edge $S_{ij}=Y_{ij}-C_{ij}$. Applying (3.4) to $S$ gives

$$
|Y_{ij}-C_{ij}|\le
t-\frac{C_{ii}+C_{jj}}2,
$$

and the triangle inequality proves (6.9). In fact, the geometric-mean estimate in (3.5) gives the sharper pointwise inequality

$$
|Y_{ij}|\le |C_{ij}|+\sqrt{(t-C_{ii})(t-C_{jj})}.
\tag{6.11}
$$

Both diagonal slack entries are nonnegative, so the arithmetic–geometric mean inequality compares this bound directly with (6.9).

For the global bound, test the hypothesis on $X=vv^T/(v^Tv)$ for every nonzero $v$. It gives $v^T(C-LI)v\ge0$, so $C-LI\succeq0$. Adding this matrix to the dual slack gives

$$
S+(C-LI)=(t-L)I+Y\succeq0.
$$

The diagonal of this matrix is constant, equal to $t-L$, and its entries on edges equal those of $Y$. In particular, $t-L\ge0$. Applying (3.4) again yields $|Y_{ij}|\le t-L$ on each edge. The entries off the edges vanish, and each of the $m$ edges contributes two ordered entries, proving (6.10). $\square$

**Proposition 6.6 (comparison with the spectral estimate).** Every finite nonempty graph satisfies

$$
2m\le n\rho(A_G),
\tag{6.12}
$$

with equality if and only if the graph is regular. Consequently, when $L$ is a global lower bound, the estimate (6.10) is no worse than the estimate (6.8) at the largest radius (6.7).

**Proof.** By (6.4), $P=\rho(A_G)I-A_G\succeq0$. Evaluating its quadratic form on the vector of ones gives

$$
0\le\boldsymbol 1^TP\boldsymbol 1
=n\rho(A_G)-\sum_{i,j}(A_G)_{ij}
=n\rho(A_G)-2m.
$$

If equality holds, a Gram factorization $P=R^TR$ gives $R\boldsymbol 1=0$, and hence $P\boldsymbol 1=0$. Therefore $A_G\boldsymbol 1=\rho(A_G)\boldsymbol 1$, which says that every vertex has the same degree. Conversely, if the common degree is $d$, then $2m=nd$ and the maximum-degree bound in Section 6.3 gives $\rho(A_G)\le d$. Equation (6.12) gives the reverse inequality. This proves the characterization.

For a graph with an edge, substitute $\delta=\delta_G$ in (6.8) to obtain $n\rho(A_G)(t-L)$. Since $t-L\ge0$, (6.12) gives the comparison. If the graph is edgeless, $Y=0$. $\square$

**Corollary 6.7 (theta certificate bound).** Every finite nonempty graph has an attained dual certificate, and every such certificate satisfies

$$
\vartheta(G)I-J+Y\succeq0,\qquad
Y_{ij}=0\quad(ij\notin E_G),\qquad
\|Y\|_1\le2m\vartheta(G).
\tag{6.13}
$$

**Proof.** Corollary 4.1 supplies an attained certificate for $C=J$ at $t=\vartheta(G)$. For every $X\succeq0$, $\langle J,X\rangle=\boldsymbol 1^TX\boldsymbol 1\ge0$, so (6.10) applies with $L=0$. Alternatively, (6.9) gives $|Y_{ij}|\le1+\vartheta(G)-1=\vartheta(G)$ on the edges. Summing gives the same result for every optimal correction. $\square$

For the usual theta objective, the elementary estimate is thus at least as strong as $n\rho(A_G)\vartheta(G)$, and is strictly stronger for nonregular graphs, since $\vartheta(G)\ge1$ by a feasible single-vertex diagonal matrix. For example, the star $K_{1,3}$ gives factors $6$ and $4\sqrt3$, respectively. The sharpness of (6.7) concerns the specified perturbation lift.

The distinction between local and global lower bounds matters for other objectives. For example, on the complete graph with $n\ge2$ and $C=\operatorname{diag}(1,0,\ldots,0)$, the primal value is one and the best global lower bound is zero. Throughout the perturbation box the diagonal is $1/n$, so the local lower bound is $1/n$. At $\delta_G=1/[n(n-1)]$ the local estimate is $(n-1)^2$, compared with the global uniform bound $n(n-1)$.

## 7. Reserving the diagonal before perturbation

The scalar center $I/n$ treats every vertex alike, even when their degrees are very different. We can instead allocate the trace according to the entries that will need to change. It is important to distinguish two problems: keeping every entry outside the perturbation support fixed, and allowing those entries to participate in the completion.

### 7.1. An exact weighted trace budget

Let $W$ be a symmetric entrywise nonnegative matrix, and put $s(W)=\sum_{i,j}W_{ij}$. A reserve is a specified nonnegative diagonal $\operatorname{diag}(r)$ which must remain below every perturbed matrix in the positive semidefinite order.

**Theorem 7.1 (diagonal reserve budget).** Let $V$ be nonempty and $B\in\mathbb R$. There exists a diagonal matrix $D$ with $\operatorname{tr}D=B$ such that

$$
D+Z-\operatorname{diag}(r)\succeq0
\quad\text{for every symmetric }Z\text{ with }|Z_{ij}|\le W_{ij}
\tag{7.1}
$$

if and only if

$$
s(W)+\sum_i r_i\le B.
\tag{7.2}
$$

At equality, the diagonal is uniquely determined by $D_{ii}=r_i+\sum_jW_{ij}$. The algebraic statement remains valid for arbitrary real $r$; nonnegative $r$ is the case of a reserved positive semidefinite margin.

**Proof.** By Theorem 6.2, (7.1) is equivalent to $P=D-\operatorname{diag}(r)-W\succeq0$. Testing $P$ on the vector of ones gives $0\le B-\sum_i r_i-s(W)$, proving necessity.

For sufficiency let $b_0=B-\sum_i r_i-s(W)\ge0$ and set

$$
D_{ii}=r_i+\sum_jW_{ij}+\frac{b_0}{n}.
\tag{7.3}
$$

The trace is $B$. Symmetry of $W$ gives, for every vector $v$,

$$
v^T\left(\operatorname{diag}\left(\sum_jW_{ij}\right)-W\right)v
=\frac12\sum_{i,j}W_{ij}(v_i-v_j)^2\ge0.
\tag{7.4}
$$

Adding $(b_0/n)I$ preserves positive semidefiniteness. At equality, $\boldsymbol 1^TP\boldsymbol 1=0$. A Gram factorization of $P$ then gives $P\boldsymbol 1=0$. Reading its $i$th coordinate yields the stated diagonal. $\square$

Thus the reserve and the perturbation envelope use the trace additively. A positive reserve at every vertex gives a positive definite lower bound on every matrix in the box.

**Corollary 7.2 (optimized diagonal radius).** Let $G$ have $m>0$ unordered edges. For $\delta\ge0$, there is a trace-one diagonal $D$ such that $D+S_G(u)\succeq0$ for every array with $|u_{ij}|\le\delta$ if and only if $2m\delta\le1$. In particular the largest radius in this family is

$$
\delta_{\mathrm{diag}}=\frac1{2m},
\qquad D_{ii}=\frac{d_G(i)}{2m}
\quad\text{at equality}.
\tag{7.5}
$$

**Proof.** The negative constant array gives $S_G(u)=-\delta A_G$, and every admissible $S_G(u)$ has absolute entries bounded by $\delta A_G$. Hence the condition is exactly Theorem 7.1 with $W=\delta A_G$, $B=1$, and $r=0$. Its envelope sum is $2m\delta$. The equality formula follows from (7.3). $\square$

The optimized radius is at least the scalar-center radius (6.7), by (6.12). A uniform reserve $r_i=\varepsilon/n$, with $0\le\varepsilon<1$, changes the sharp radius in this family to $(1-\varepsilon)/(2m)$. For an edgeless graph the box has no effect and every nonnegative radius is allowed.

### 7.2. Free completion of a star

The diagonal budget in Corollary 7.2 assumes that all leaf-to-leaf entries remain zero when $G$ is a star. This is more restrictive than realizing specified edge coordinates in the theta perturbation problem, where nonedge entries are free. The difference is substantial even for a single star. The following direct construction is a special case of the classical theory of positive semidefinite matrix completion on chordal supports [19], with an optimized trace budget.

Fix a center $i\in V$ and nonnegative numbers $w_j$ for $j\ne i$. A request is an off-diagonal row $r$ satisfying $|r_j|\le w_j$. The entries between other vertices are not prescribed. Write

$$
Q=\sum_{j\ne i}w_j^2.
$$

**Theorem 7.3 (fixed-diagonal star completion).** Suppose $B>0$. There exists a single diagonal $d$ of sum $B$ such that every request admits a symmetric positive semidefinite completion $X$ with $X_{jj}=d_j$ and $X_{ij}=r_j$ for $j\ne i$, if and only if

$$
Q\le\frac{B^2}{4}.
\tag{7.6}
$$

The same criterion holds even if the diagonal is allowed to vary with the request. Thus fixing the diagonal in advance costs nothing in this problem.

**Proof.** First, for any positive semidefinite $X$ of trace $B$, apply the squared entry bound (3.5) on the entire off-diagonal row at $i$:

$$
\sum_{j\ne i}X_{ij}^2\le
X_{ii}\sum_{j\ne i}X_{jj}
=X_{ii}(B-X_{ii})\le\frac{B^2}{4}.
\tag{7.7}
$$

The last inequality follows by expanding $(B-2X_{ii})^2\ge0$. Choosing the request $r_j=w_j$ proves necessity, even if the diagonal depends on that request.

Conversely, assume (7.6), put $a=B/2$, and reserve the diagonal

$$
d_i=B-\frac{Q}{a},\qquad d_j=\frac{w_j^2}{a}\quad(j\ne i).
\tag{7.8}
$$

These entries sum to $B$ and $d_i\ge a>0$. For an arbitrary admissible request $r$, define a vector $v$ by $v_i=1$ and $v_j=r_j/d_i$ for $j\ne i$. The rank-one positive semidefinite matrix $R=d_i vv^T$ has the required off-diagonal row at $i$. Its diagonal satisfies $R_{ii}=d_i$ and, for $j\ne i$,

$$
R_{jj}=\frac{r_j^2}{d_i}\le\frac{w_j^2}{a}=d_j .
$$

We may therefore add the nonnegative diagonal $\operatorname{diag}(d_j-R_{jj})$ to $R$. The resulting $X$ has the prescribed diagonal, trace $B$, and the requested row. This works for every $r$ with the same $d$. $\square$

The construction also proves the more general fixed-diagonal fact used in the formal library: if $d_i>0$ and $r_j^2\le d_i d_j$ for all $j\ne i$, the same rank-one matrix and diagonal residual give a completion. For one particular requested row, (7.7) and the construction with $w_j=|r_j|$ give the exact trace criterion.

**Corollary 7.4 (uniform star radius).** Let $G=K_{1,m}$ with $m>0$ leaves. With trace one and all nonedge entries free, the maximum uniform radius is

$$
\delta_{\mathrm{star}}=\frac1{2\sqrt m}.
\tag{7.9}
$$

A common diagonal for all requests at this radius is $d_i=1/2$ at the center and $d_j=1/(2m)$ at each leaf.

**Proof.** Take $B=1$ and $w_j=\delta$ in Theorem 7.3. The exact condition is $m\delta^2\le1/4$. At the boundary, (7.8) gives the indicated diagonal. $\square$

For comparison, the adjacency matrix of a star has nonzero eigenvalues $\sqrt m$ and $-\sqrt m$: on vectors constant on the leaves its action is represented by the two-dimensional map $(x,y)\mapsto(my,x)$, and it vanishes on leaf vectors of sum zero. Thus $\rho(A_G)=\sqrt m$. The scalar-center radius is $1/[(m+1)\sqrt m]$ and the zero-nonedge diagonal radius is $1/(2m)$. Table 2 compares the exact values.

| Number of vertices $n=m+1$ | Scalar center | Optimized diagonal, zero nonedges | Reserved diagonal, free completion | Gain over scalar center |
|---:|---:|---:|---:|---:|
| 4 | $1/(4\sqrt3)$ | $1/6$ | $1/(2\sqrt3)$ | $2$ |
| 10 | $1/30$ | $1/18$ | $1/6$ | $5$ |
| 100 | $1/(100\sqrt{99})$ | $1/198$ | $1/(2\sqrt{99})$ | $50$ |
| 1000 | $1/(1000\sqrt{999})$ | $1/1998$ | $1/(2\sqrt{999})$ | $500$ |

*Table 2. Three perturbation models on a star. The first two prescribe zero nonedge entries; the third does not.*

### 7.3. The order of the quantifiers

The distinction is not merely numerical. In Theorem 7.3 the diagonal is chosen from the envelope, before the row to be realized is known:

$$
w\ \longrightarrow\ d\ \longrightarrow\
\text{every admissible }r\ \longrightarrow\ X(r).
\tag{7.10}
$$

This is the same order of choices that motivates the reserve in refined absorption: the reserved object is fixed before the residual is determined. For the graph-decomposition setting, see Postle [17, Sections 2 and 4.3] and the uniform terminal reserve in [18, Section 5.1]. Here the resource is diagonal mass, and the completion is a positive semidefinite matrix rather than a decomposition of a graph. The analogy concerns the construction and its quantifiers; no combinatorial absorption theorem is used in the proof.

The zero-nonedge budget is additive over the entries of the envelope. With free completion on a star, the squared requests share a single central coordinate and the cost is instead proportional to their Euclidean norm. This suggests combining compatible local completions, with reserves fixed before the residual, on graphs with more complicated supports. In such an extension the local matrices must not change each other's prescribed coordinates. Section 9 gives a sufficient budget from compatible local completions; Section 10 characterizes the optimum by duality.

## 8. Bounds from the structure of the support

The uniform estimate (6.10) counts each edge independently. More information is available when several entries lie in a row whose other endpoints form an independent set. We use that orthogonality before summing the estimates over the graph.

### 8.1. Independent neighborhoods

**Lemma 8.1 (row bound).** Let $S=aI+Y\succeq0$, where $Y$ is supported on the edges of a simple graph $G$, and let the neighborhood of $i$ be independent. Then

$$
\sum_jY_{ij}^2\le a^2,\qquad
\sum_j|Y_{ij}|\le a\sqrt{d_G(i)}.
\tag{8.1}
$$

**Proof.** The diagonal of $S$ is $a$, hence $a\ge0$. When $a=0$, (3.5) forces every entry to vanish. Suppose $a>0$. The matrix $Y$ is symmetric. Write $q_j=Y_{ij}$, so $q_i=0$ and $q$ is supported on the neighborhood of $i$. Put $v=ae_i-q$, where $e_i$ is the $i$th coordinate vector. Independence of the neighborhood gives $q^TYq=0$, and symmetry gives $e_i^TYq=\sum_jY_{ij}^2$. Expanding the quadratic form,

$$
\begin{aligned}
0\le v^TSv
&=a(a^2+\|q\|_2^2)-2a\|q\|_2^2\\
&=a\left(a^2-\sum_jY_{ij}^2\right).
\end{aligned}
$$

Dividing by $a$ gives the first inequality in (8.1). For the second, apply Cauchy–Schwarz on the $d_G(i)$ possible nonzero entries:

$$
\left(\sum_j|Y_{ij}|\right)^2
\le d_G(i)\sum_jY_{ij}^2
\le d_G(i)a^2 .
$$

Taking nonnegative square roots proves the claim. $\square$

In a triangle-free graph every neighborhood is independent. Summing (8.1) gives

$$
\|Y\|_1\le a\sum_i\sqrt{d_G(i)}.
\tag{8.2}
$$

For an optimal theta certificate, add $J\succeq0$ to its dual slack to obtain $\vartheta(G)I+Y\succeq0$. Thus (8.2) holds with $a=\vartheta(G)$. The same conclusion for arbitrary objectives follows from the positive semidefinite matrix $(t-L)I+Y$ in Proposition 6.5 when $L$ is a global lower bound. Equation (8.2) is at least as strong as the corresponding edge-count estimate because $\sqrt d\le d$ for every nonnegative integer $d$.

### 8.2. Combining row bounds by a fractional cover

Summing all row bounds need not be the most efficient way to cover the edges. The following observation allows a linear program to select which rows to use.

**Lemma 8.2 (fractional cover bound).** Let $Y$ be a symmetric edge-supported matrix, and suppose $\sum_j|Y_{ij}|\le R_i$ for every vertex. If $u_i\ge0$ and $u_i+u_j\ge1$ on every edge, then

$$
\|Y\|_1\le2\sum_i u_iR_i.
\tag{8.3}
$$

**Proof.** For every ordered pair $ij$, the edge constraint or the vanishing of $Y_{ij}$ gives $|Y_{ij}|\le(u_i+u_j)|Y_{ij}|$. Sum over both indices. By symmetry the two terms of the sum agree, so

$$
\sum_{i,j}|Y_{ij}|
\le 2\sum_i u_i\sum_j|Y_{ij}|
\le2\sum_i u_iR_i .
$$

The last inequality uses $u_i\ge0$. $\square$

**Corollary 8.3 (triangle-free theta certificates).** For every optimal edge-supported theta correction $Y$ on a triangle-free graph, and every fractional vertex cover $u$, one has

$$
\|Y\|_1\le
2\vartheta(G)\sum_i u_i\sqrt{d_G(i)}.
\tag{8.4}
$$

**Proof.** Apply Lemma 8.2 with the row bounds (8.1) and $a=\vartheta(G)$, as above. $\square$

One can choose $u$ by minimizing $\sum_i u_i\sqrt{d_G(i)}$ subject to $u_i\ge0$ and $u_i+u_j\ge1$ for each edge. The theorem needs only feasibility of the chosen cover, not proof that an LP solver found a minimum. The choice $u_i=1/2$ recovers (8.2); the indicator of any vertex cover is another feasible choice.

For a star with $m$ leaves, put $u_i=1$ at the center and zero elsewhere. The factor multiplying $\vartheta(G)$ in (8.4) is $2\sqrt m$, whereas the edge-count factor is $2m$. The resulting upper bound improves the edge-count estimate by a factor of $\sqrt m$. For a regular triangle-free graph the choice $u_i=1/2$ gives the factor $n\sqrt d$.

## 9. Composing compatible reserves

### 9.1. A local construction with a common diagonal

Fix a simple graph $G=(V,E_G)$ with $V$ finite and nonempty. Let $\mathcal P$ be a finite index set of patches, and let $c_p\in V$ be the center of patch $p$. Its directed envelope is a family $w_{pj}\ge0$ with $w_{p,c_p}=0$. Assume the active leaves $\{j:w_{pj}>0\}$ form an independent set in $G$. We may use several patches with the same center, and different patches may share vertices. For the edge-allocation problem we take every active leaf to be adjacent to its center.

Put

$$
a_p=\left(\sum_j w_{pj}^2\right)^{1/2},
\qquad d_j^{(p)}=
\begin{cases}
a_p,&j=c_p,\\
w_{pj}^2/a_p,&j\ne c_p.
\end{cases}
\tag{9.1}
$$

If $a_p=0$, the entire patch and its reserve are zero.

**Theorem 9.1 (composition of compatible reserves).** Fix $d=\sum_{p\in\mathcal P}d^{(p)}$ before any request is known. For every family of local requests $r_{pj}$ with $|r_{pj}|\le w_{pj}$ there is a PSD matrix $X$ with diagonal $d$ and, on each edge $ij$,

$$
X_{ij}=\sum_{p:c_p=i}r_{pj}+\sum_{p:c_p=j}r_{pi}.
\tag{9.2}
$$

The trace budget is

$$
B=2\sum_{p\in\mathcal P}\left(\sum_j w_{pj}^2\right)^{1/2}.
\tag{9.3}
$$

**Proof.** For a nonzero patch, define $v_{c_p}=1$ and $v_j=r_{pj}/a_p$ for $j\ne c_p$. The matrix $R_p=a_pvv^T$ is PSD and realizes the required incident entries. Its diagonal is bounded by $d^{(p)}$ because $r_{pj}^2\le w_{pj}^2$. Add the nonnegative diagonal $d^{(p)}-\operatorname{diag}(R_p)$ to obtain a PSD matrix with the reserved diagonal. On any edge not incident to $c_p$, at least one of its two leaf coordinates is zero by independence of the active leaves. Thus this patch contributes zero to every other prescribed edge. For a zero patch take the zero matrix.

The sum of the resulting matrices is PSD. Its diagonal is the sum of the reserved diagonals, and the incident contributions give (9.2). For each nonzero patch, the trace equals $a_p+\sum_j w_{pj}^2/a_p=2a_p$. Summing, including the zero patches, gives (9.3). $\square$

The construction uses the order of choices from Section 7.3, but the resources are now shared by several patches. The independence condition concerns the active leaves of each patch, not the whole graph. In particular, singleton-leaf patches always work.

### 9.2. Optimizing the allocations on triangle-free graphs

If $G$ is triangle-free, we can use one patch per vertex with all its neighbors as possible leaves. Allocate each unordered edge between its endpoints, writing

$$
\alpha_{ij}\ge0,\qquad
\alpha_{ij}+\alpha_{ji}=1\quad(ij\in E_G),
\qquad
\alpha_{ij}=0\quad(ij\notin E_G).
\tag{9.4}
$$

For a symmetric request $T$ with $|T_{ij}|\le1$ on the edges, prescribe $r_{ij}=\alpha_{ij}T_{ij}$ in the patch centered at $i$. The contribution of the two endpoint patches is $T_{ij}$. Define

$$
\kappa(G)=\min_{\alpha\text{ satisfying (9.4)}}
\sum_i\left(\sum_j\alpha_{ij}^2\right)^{1/2}.
\tag{9.5}
$$

The minimum exists by compactness of the split variables and continuity. Theorem 9.1 gives a common diagonal for the whole unit box with trace $2\kappa(G)$. For a nonempty edge set, rescaling gives a trace-one radius at least $1/(2\kappa(G))$. The problem (9.5) is a second-order cone program: introduce a bound on the Euclidean norm of each row and minimize their sum. As an optimization problem it is a special case of the latent overlapping-group norm of Obozinski, Jacob, and Vert [21]. Here its groups are incident edges, and the Euclidean row costs are realized by PSD reserves.

The new bound is no worse than the fractional cover bound (8.4). Given a fractional vertex cover $u$, use $\alpha_{ij}=u_i/(u_i+u_j)$ on edges. The denominator is at least one, so $\alpha_{ij}\le u_i$ and the row norm is at most $u_i\sqrt{d_G(i)}$. Therefore

$$
2\kappa(G)\le 2\sum_i u_i\sqrt{d_G(i)}.
\tag{9.6}
$$

For the path $P_4$, assign the two end edges entirely to the two inner vertices and split the middle edge equally. This gives $2\kappa(P_4)\le2\sqrt5$. To see equality, give the three edges weights $(2,1,2)/\sqrt5$. At every vertex the sum of the squares of its incident weights is at most one. Pairing the weights with any split and applying Cauchy–Schwarz in each row gives $\kappa(P_4)\ge\sqrt5$. In contrast, the best fractional cover factor is $2+2\sqrt2$. Indeed, if the inner weights are $u_2,u_3\in[0,1]$, the end weights can be chosen as $1-u_2,1-u_3$. Their weighted cost is $2+(\sqrt2-1)(u_2+u_3)$, minimized when $u_2+u_3=1$.

| Graph | Edge-count factor | Best fractional cover factor | Compatible split factor |
|---|---:|---:|---:|
| $K_{1,m}$ | $2m$ | $2\sqrt m$ | $2\sqrt m$ |
| $P_4$ | $6$ | $2+2\sqrt2$ | $2\sqrt5$ |
| $K_{2,8}$ | $32$ | $8\sqrt2$ | $8\sqrt2$ |

*Table 3. Upper bounds on the trace budget and the corresponding normalized sparse correction norm. The split factors in the table are attained by feasible allocations.*

The last row follows by assigning the edges to the side of size two. In all three cases the displayed allocations can be checked exactly. The split construction need not minimize the trace over all PSD completions; the path example in Section 11 will exhibit a strict difference.

## 10. Exact adaptive and reserved budgets

### 10.1. Two orders of choice

A unit request is a symmetric matrix of prescribed edge entries $t_{ij}\in[-1,1]$. Other entries, including the diagonal unless explicitly fixed, may be chosen freely. Write $B_{\mathrm{ad}}(G)$ for the smallest trace budget allowing every request a PSD completion, and $B_{\mathrm{res}}(G)$ for the smallest budget allowing a single common diagonal for all requests. In the first problem the diagonal can depend on the request, while in the second it is chosen first. For a graph with edges,

$$
0<B_{\mathrm{ad}}(G)\le B_{\mathrm{res}}(G),
\qquad
\mathcal R(G)=\frac{B_{\mathrm{res}}(G)}{B_{\mathrm{ad}}(G)}.
\tag{10.1}
$$

For an edgeless graph both budgets are zero; we leave the ratio undefined. The budgets are attained. Indeed, the edge box is the convex hull of finitely many sign corners. A fixed-diagonal completion of all corners extends by convex combinations to every request. The same argument applies to adaptive completions at a common trace bound. With a bounded trace, the PSD entry estimates (3.5) bound all entries, so minimizing over the finitely many corner witnesses gives a compact optimization problem. Feasibility follows from Corollary 7.2, and positivity for graphs with an edge follows from the two-by-two entry bound. A smaller trace may be padded to an exact budget by adding nonnegative diagonal mass; a common diagonal can be padded for all requests at once.

### 10.2. Adaptive completion and normalized sparse corrections

**Theorem 10.1 (adaptive budget).** For every finite nonempty graph,

$$
B_{\mathrm{ad}}(G)=
\max\left\{
\|Y\|_1:\ I+Y\succeq0,\ 
Y_{ij}=0\text{ if }ij\notin E_G
\right\}.
\tag{10.2}
$$

**Proof.** If every unit request has a PSD completion $X$ of trace $B$, take the request $t_{ij}=-\operatorname{sgn}(Y_{ij})$ on edges (either sign can be used at a zero entry). The Schur product argument yields $0\le\langle I+Y,X\rangle=B-\|Y\|_1$. Thus the displayed maximum is at most $B$. It exists because the admissible set is closed and its entries are bounded by one, using (3.5) and the diagonal of $I+Y$.

For the converse, suppose $B>0$ bounds the norm of all admissible $Y$. Let $\pi_E$ retain the ordered edge coordinates and set all other entries to zero. The projection of the trace-one PSD slice under $\pi_E$ is compact and convex. If a unit request $T$ had no PSD completion of trace $B$, its projection $\pi_E(T/B)$ would lie outside this compact convex set. Geometric separation gives a linear functional with bound $u$ strictly below its value at the excluded point. Expand the functional in coordinates, discard the nonedge coefficients, and average the coefficient matrix with its transpose to obtain a symmetric edge-supported matrix $D$. For all PSD $X$ with trace one we then have $\langle D,X\rangle<u$, and $\langle D,T/B\rangle>u$. Because a trace-one diagonal matrix has zero edge projection, $u>0$.

The normalized rank-one test of Section 3 gives $uI-D\succeq0$. Hence $Y=-D/u$ satisfies $I+Y\succeq0$ and is supported on edges. Since $|T_{ij}|\le1$ there,

$$
\langle D,T/B\rangle
\le \frac{u}{B}\|Y\|_1\le u,
$$

contradicting separation. This proves the reverse bound for positive budgets. If the graph has no edges both sides of (10.2) are zero; otherwise positivity follows by prescribing a unit entry on any edge. $\square$

Combining Theorems 9.1 and 10.1 shows that on triangle-free graphs

$$
B_{\mathrm{ad}}(G)\le B_{\mathrm{res}}(G)\le 2\kappa(G).
\tag{10.3}
$$

For a supported correction $aI+Y\succeq0$ with $a>0$, rescale by $1/a$ in (10.2); the case $a=0$ follows from (3.5). In particular, an optimal theta certificate satisfies $\vartheta(G)I+Y\succeq0$, as in Section 8. Thus

$$
\|Y\|_1\le \vartheta(G) B_{\mathrm{ad}}(G)
\le 2\vartheta(G)\kappa(G).
\tag{10.4}
$$

The formal split bound does not require an optimizer of (9.5): any feasible allocation gives the corresponding trace and norm certificates.

### 10.3. A common diagonal and the sparse PSD cone

Let $S$ be supported on the diagonal and the edges, meaning $S_{ij}=0$ for distinct nonadjacent vertices. The polarity of the PSD-completion and sparse PSD cones is classical [19, 20]. We use a compact-slice version of that argument to get a criterion for the entire edge box.

**Theorem 10.2 (reserved diagonal).** Let $d$ have positive sum $B$. The diagonal $d$ permits every unit edge request a PSD completion if and only if

$$
\sum_i d_i S_{ii}\ge \sum_{(i,j):\,ij\in E_G}|S_{ij}|
\quad\text{for every supported }S\succeq0.
\tag{10.5}
$$

The sum on the right uses both orientations.

**Proof.** Necessity follows by completing the opposite-sign request for $S$ with diagonal $d$. Nonnegativity of $\langle S,X\rangle$ gives (10.5).

For sufficiency, a preliminary observation is that a symmetric partial matrix $T$ with positive diagonal sum $B$ has a PSD completion if its pairing with every supported PSD $S$ is nonnegative. To prove this, let $\pi$ retain diagonal and ordered edge entries. If $\pi(T/B)$ lies outside the compact convex set of projections of trace-one PSD matrices, separation and the coordinate expansion used above give a symmetric supported $D$ and a scalar $u$ such that

$$
\langle D,X\rangle<u<\langle D,T/B\rangle
\quad(X\succeq0,\ \operatorname{tr}X=1).
$$

The rank-one test implies $S=uI-D\succeq0$. This matrix is supported, while $\langle S,T\rangle=uB-\langle D,T\rangle<0$, a contradiction. Conversely, a completion yields a nonnegative pairing by the Schur product theorem, since the supported matrix only tests the prescribed entries.

Now take $T$ with diagonal $d$ and an arbitrary edge request. For every supported $S\succeq0$, its pairing with $T$ is at least $\sum_i d_i S_{ii}-\sum_{ij\in E_G}|S_{ij}|$, which is nonnegative by (10.5). The preliminary observation gives the required completion. $\square$

Consequently the reserved budget is the minimum of $\sum_i d_i$ subject to (10.5). The zero-budget edgeless case is separate. In the adaptive characterization the testing matrices have constant diagonal; in the reserved characterization the diagonal of the supported PSD test is arbitrary. This distinction is responsible for the possible difference between the two budgets.

## 11. Families with exact budgets

### 11.1. Forests and chordal graphs

**Theorem 11.1 (weighted forests).** Suppose $G$ is a forest and a symmetric envelope $W$ has nonnegative edge entries. If the all-positive edge request $W$ has a PSD completion $A$, then every request $T$ with $|T_{ij}|\le W_{ij}$ on edges has a PSD completion with diagonal $\operatorname{diag}(A)$. In particular,

$$
B_{\mathrm{res}}(G)=B_{\mathrm{ad}}(G).
\tag{11.1}
$$

**Proof.** Every edge $e=uv$ of a forest is a bridge. Delete it and let $\sigma_e(i)$ equal one on the component of $u$ and minus one elsewhere. Its product $\sigma_e(i)\sigma_e(j)$ is minus one on $e$ and one on all other edges. For any number $t_e\in[-1,1]$, the PSD matrix

$$
C_e=\frac{1+t_e}{2}J+
    \frac{1-t_e}{2}\sigma_e\sigma_e^T
\tag{11.2}
$$

has diagonal one, entry $t_e$ on $e$, and entry one on every other edge. The Schur product of all these matrices is PSD, has diagonal one, and realizes every chosen correlation $t_e$. The empty product is $J$. Take $t_{ij}=T_{ij}/W_{ij}$ where $W_{ij}>0$, and zero where $W_{ij}=0$ (then $T_{ij}=0$). The Schur product of $A$ with this correlation matrix has precisely the requested entries and the original diagonal. Apply the assertion to a minimum-trace completion of the all-positive request, which costs no more than $B_{\mathrm{ad}}(G)$. The reverse inequality is automatic. $\square$

For a forest one can also minimize $\sum_i d_i$ subject to $d_i\ge0$ and $d_i d_j\ge W_{ij}^2$ on its edges. The sufficiency of the two-by-two conditions follows from the chordal completion theorem [19], or by constructing the Gram vectors recursively from each root. In particular, for $P_4$ the two disjoint end edges force trace at least four. The all-ones diagonal works by Theorem 11.1 applied to $J$, so both budgets are four, strictly below the compatible split budget $2\sqrt5$.

The forest proof uses only products of elementary correlation matrices. The classical chordal completion theorem allows us to treat larger cliques as well.

**Corollary 11.2 (weighted chordal graphs).** Let $G$ be chordal, and let $W$ be a symmetric nonnegative envelope on its edges. If the request $-W$ has a PSD completion $A$ with diagonal $d$, then every request $T$ with $|T_{ij}|\le W_{ij}$ on the edges has a PSD completion with that same diagonal. In particular,

$$
B_{\mathrm{ad}}(G)=B_{\mathrm{res}}(G).
\tag{11.3}
$$

The equality holds also for the weighted versions of the two budgets, where each edge has its own bound $W_{ij}$.

**Proof.** Extend $W$ by zero on the diagonal and on nonedges. For every maximal clique $C$ of $G$, the principal submatrix of $A$ on $C$ is $\operatorname{diag}(d_C)-W_C$ and is PSD. By Theorem 6.2, for any symmetric edge request $T$ within the envelope, the fully specified matrix on that clique, with diagonal $d_C$ and off-diagonal entries $T_{ij}$, is PSD. The PSD form of the chordal completion theorem [19] now supplies a global PSD completion with diagonal $d$ and the requested edge entries. One can obtain the semidefinite version from the positive definite version by adding $\varepsilon I$ to the specified diagonal, taking positive definite completions, and passing to a convergent subsequence as $\varepsilon\downarrow0$. The diagonal bounds keep all entries of the completions bounded by (3.5).

In the adaptive problem, choose a minimum-trace completion of the request $-W$. Such a completion exists by the compactness argument of Section 10.1, and its trace is no greater than the adaptive budget. Its diagonal works for the entire box by the argument above. Hence the reserved budget is at most the adaptive one; the reverse inequality holds by definition. $\square$

Equivalently, on a chordal graph the common optimal weighted budget is given by the finite SDP

$$
\min_d\left\{\sum_i d_i:
\operatorname{diag}(d_C)-W_C\succeq0
\text{ for every maximal clique }C\right\}.
\tag{11.4}
$$

Isolated vertices count as singleton maximal cliques. The all-negative request gives the necessary clique constraints, and the proof of the corollary gives sufficiency for every request. Thus forests, complete graphs, $k$-trees, and split graphs have no cost of reserving the diagonal in advance. On a complete graph with $n$ vertices and unit edge bounds, the common budget is $n(n-1)$: testing the all-negative request against the vector of ones gives the lower bound, and the diagonal $n-1$ realizes the full box by Theorem 6.2.

**Proposition 11.3 (reciprocal clique program).** For a chordal graph with unit edge bounds, write $B(G)=B_{\mathrm{ad}}(G)=B_{\mathrm{res}}(G)$. Then

$$
B(G)=\min_{\substack{x_i>0\\
             \sum_{i\in C}x_i\le1\ \text{for every maximal clique }C}}
             \sum_{i\in V}\left(\frac1{x_i}-1\right).
\tag{11.5}
$$

**Proof.** For the unit envelope on a clique $C$, the matrix in (11.4) is $\operatorname{diag}(d_i+1:i\in C)-J_C$. Its diagonal entries force $d_i\ge0$. For any positive vector $a$, weighted Cauchy–Schwarz gives

$$
\left(\sum_{i\in C}z_i\right)^2
\le \left(\sum_{i\in C}a_i z_i^2\right)
   \left(\sum_{i\in C}a_i^{-1}\right).
$$

Consequently $\operatorname{diag}(a)-J_C\succeq0$ when $\sum_i a_i^{-1}\le1$. Conversely, testing this matrix on $z_i=a_i^{-1}$ gives $s-s^2\ge0$, where $s=\sum_i a_i^{-1}$; hence $s\le1$. With $x_i=(d_i+1)^{-1}$ this proves the equivalence of the clique constraints in (11.4) and (11.5). Every vertex belongs to a maximal clique, so $x_i\le1$ follows from the constraints and the inverse transformation $d_i=x_i^{-1}-1$ is nonnegative. The objective is unchanged. The minimum is attained because the original trace problem has a minimum. The objective is convex on the positive orthant and the constraints are linear. $\square$

For a split graph with a clique $K$ and independent set $I$, write $N_K(j)=N_G(j)\cap K$. Put $s_j(x)=\sum_{i\in N_K(j)}x_i$. A clique is contained either in $K$ or in $N_K(j)\cup\{j\}$ for one $j\in I$. Thus the full reciprocal program is equivalent to

$$
\sum_{i\in K}x_i\le1,\qquad
x_j+s_j(x)\le1\quad(j\in I),\qquad x_v>0\quad(v\in V).
$$

Since the objective is decreasing in each positive coordinate, for fixed clique coordinates the best independent coordinate is $x_j=1-s_j(x)$. In particular isolated vertices choose $x_j=1$. We obtain an exact reduced program:

$$
B(G)=\min_{\substack{x_i>0\ (i\in K),\ \sum_{i\in K}x_i\le1\\
                   s_j(x)<1\ (j\in I)}}
\left[
 \sum_{i\in K}\left(\frac1{x_i}-1\right)
 +\sum_{j\in I}\frac{s_j(x)}{1-s_j(x)}
\right].
\tag{11.6}
$$

This is again a convex program, since $s/(1-s)=1/(1-s)-1$ is convex for $s<1$. Vertices of $I$ with identical neighborhoods contribute the same function of the clique coordinates, and can be grouped by their neighborhood profile. This reduction has the same methodological form as the profile reduction for a different optimization problem in [24, 25].

**Proposition 11.4 (complete-split budget).** For integers $k,m\ge0$, with $k+m>0$,

$$
B(K_k\vee\overline K_m)=k(k-1)+2k\sqrt m.
\tag{11.7}
$$

**Proof.** If $k=0$ the graph is edgeless and the claim is immediate. If $m=0$ it follows from the complete-graph calculation above. Assume $k,m>0$ and put $t=\sum_{i\in K}x_i$. All independent vertices have the same mass $s_j(x)=t$. Cauchy–Schwarz gives $\sum_{i\in K}x_i^{-1}\ge k^2/t$, with equality for uniform clique coordinates. Thus the reduced objective becomes

$$
\frac{k^2}{t}-k+\frac{mt}{1-t}
=k(k-1)+k^2\frac{1-t}{t}+m\frac{t}{1-t},
\qquad 0<t<1.
$$

The last two terms have product $k^2m$, so their sum is at least $2k\sqrt m$ by AM–GM. Equality occurs at $t=k/(k+\sqrt m)$, giving $x_i=t/k$ on $K$ and $x_j=1-t$ on $I$. The reserved diagonal is $k-1+\sqrt m$ at each hub and $k/\sqrt m$ at each leaf.

There is also a direct pair of certificates. In any PSD completion of the all-negative edge request, let $H$ and $L$ be the sums of squared Gram norms on the hub and leaf parts. The sum of the $k$ hub vectors has squared norm $A=H-k(k-1)\ge0$. Its inner product with each leaf vector is $-k$, whence $AL\ge mk^2$. Therefore $H+L\ge k(k-1)+2k\sqrt m$. For the upper bound, reserve a diagonal of $k-1$ on the clique for its unit edge box by the weighted Laplacian criterion, and independently use one compatible star per hub for the cross block. Each star has cost $2\sqrt m$ and is zero on other prescribed edges, in particular on all hub-to-hub edges. Summing these PSD completions gives the common diagonal and the desired trace. This proof is the one used in the formalization of the complete-split bounds. $\square$

### 11.2. Two hubs and an arbitrary number of leaves

The complete bipartite graph $K_{2,m}$ has two hub vertices and $m$ leaves. All hub-to-hub and leaf-to-leaf entries are free. This family separates the two orders of choice.

**Theorem 11.5 (exact two-hub budgets).** For $m\ge2$,

$$
\begin{aligned}
B_{\mathrm{ad}}(K_{2,m})&=
2\sqrt{2\lfloor m/2\rfloor}+2\sqrt{2\lceil m/2\rceil},\\
B_{\mathrm{res}}(K_{2,m})&=4\sqrt m.
\end{aligned}
\tag{11.8}
$$

The ratio is strictly greater than one if and only if $m$ is odd.

**Proof of the adaptive formula.** It is enough to complete every sign corner of the edge box. Switching each leaf by the sign of its first hub entry normalizes that row to all ones and preserves the trace. The second row then has $k$ positive and $l=m-k$ negative entries.

Write a PSD completion as a Gram matrix with hub vectors $h_0,h_1$ and leaf vectors $v_j$. Let $A=\|h_0+h_1\|^2$, $D=\|h_0-h_1\|^2$, and let $L_+$ and $L_-$ be the sums of squared leaf norms in the two types. Cauchy–Schwarz gives $4\le A\|v_j\|^2$ on positive leaves and $4\le D\|v_j\|^2$ on negative leaves. Summing yields $4k\le AL_+$ and $4l\le DL_-$. Also $A+D=2(\|h_0\|^2+\|h_1\|^2)$. The arithmetic–geometric mean inequality therefore gives

$$
\operatorname{tr}X=A/2+D/2+L_++L_-
\ge 2\sqrt{2k}+2\sqrt{2l}.
\tag{11.9}
$$

Equality is attainable. For the positive type, if $k>0$, choose a rank-one patch of scale $a=\sqrt{k/2}$ with coordinates one on both hubs, $1/a$ on the positive leaves, and zero on other leaves. Its trace is $2a+k/a=2\sqrt{2k}$, and its hub entries to those leaves are both one. For the negative type use scale $\sqrt{l/2}$, hub coordinates one and minus one, and analogous leaf coordinates. Empty types use the zero patch. Their sum realizes the sign request and attains (11.9). Undo the sign switches and, if needed, add nonnegative diagonal mass to reach the common trace bound.

Since $k+l=m$, the squared sum $(\sqrt k+\sqrt l)^2=m+2\sqrt{kl}$ is largest when $k,l$ differ by at most one. Convexity extends the worst sign-corner bound to every unit request. This proves the first formula. $\square$

**Proof of the reserved formula.** Fix an arbitrary common diagonal, with hub sum $H$ and leaf entries $d_j$. Choose any two distinct leaves $j,k$ and a sign request with $j$ positive-type and $k$ negative-type. Its PSD completion gives, with $A,D$ as above, $4\le A d_j$ and $4\le D d_k$. Applying the same arithmetic–geometric mean inequality after multiplying each leaf diagonal by $m/2$ yields

$$
4\sqrt m\le H+\frac m2(d_j+d_k).
\tag{11.10}
$$

Average (11.10) over the $m(m-1)$ ordered distinct pairs. Each leaf occurs $m-1$ times in each position, so the right side averages to $H+\sum_j d_j$. This proves the necessary trace bound without assuming a uniform diagonal.

For sufficiency reserve $\sqrt m$ on each hub and $2/\sqrt m$ on each leaf. For every request, choose the hubs as orthogonal vectors of squared norm $\sqrt m$. The two requested inner products prescribe each leaf's projection onto their span, whose squared norm is at most $2/\sqrt m$. Add a perpendicular component so its total squared norm equals the reserved diagonal entry. The Gram matrix is PSD and realizes the request. Its trace is $4\sqrt m$. Equivalently, use the two compatible star patches of Theorem 9.1. This proves the second formula. $\square$

Finally, with $k+l=m$, the inequality $(\sqrt k+\sqrt l)^2\le2m$ is strict exactly when $k\ne l$. With the balanced integers in the adaptive formula, strictness occurs precisely for odd $m$. For $m=1$ the graph is a star and both budgets equal $2\sqrt2$ by Corollary 7.4.

For example, $B_{\mathrm{ad}}(K_{2,3})=4+2\sqrt2$, whereas $B_{\mathrm{res}}(K_{2,3})=4\sqrt3$. Their ratio is approximately $1.0146$.

### 11.3. Complete bipartite graphs and matrix norms

We record the general connection to the trace and max norms [22]. Let $M$ be a requested real $p$ by $q$ cross block on $K_{p,q}$. A PSD completion of the full symmetric block matrix is equivalent to a Gram factorization $M=UV^T$. The minimum trace is $\inf_{UV^T=M}(\|U\|_F^2+\|V\|_F^2)=2\|M\|_*$, where $\|\cdot\|_*$ is the nuclear norm. For the upper bound take the two factors from a singular value decomposition using the square roots of the singular values. The reverse bound is the trace-norm factorization inequality followed by $2ab\le a^2+b^2$. Hence

$$
B_{\mathrm{ad}}(K_{p,q})=
2\max_{M\in\{-1,1\}^{p\times q}}\|M\|_*.
\tag{11.11}
$$

For the reserved problem, average a common diagonal over the permutations within each part. This preserves feasibility: for each permuted diagonal and request, permute a completion of the inverse-permuted request and then average the resulting matrices. The two partwise constant diagonal values, say $s,t$, permit a cross block precisely when it has a Gram factorization with row norms at most $\sqrt s,\sqrt t$ on the respective sides. Any remaining squared norm can be supplied by perpendicular coordinates. The product of the maximum row norms, minimized over factorizations, is the max-norm $\gamma_2(M)$. By balancing the factor scales, the condition is $\gamma_2(M)\le\sqrt{st}$. Minimizing $ps+qt$ subject to this inequality for all sign corners gives

$$
B_{\mathrm{res}}(K_{p,q})=
2\sqrt{pq}\max_{M\in\{-1,1\}^{p\times q}}\gamma_2(M).
\tag{11.12}
$$

The sign corners suffice in both formulas by convexity of the corresponding completion sets.

**Relation to cone inclusion numbers.** The real cone inclusion number $q_{\mathbb R}(P)$ of Nævdal and Woerdeman [23, Section 4, (15)–(17)] measures the least uniform diagonal shift required to turn every partial correlation matrix of pattern $P$ into a PSD-completable partial matrix. Here a partial correlation matrix has diagonal one and PSD fully specified principal submatrices. On $K_{p,q}$, for $p,q\ge1$, the clique conditions are precisely $|M_{ij}|\le1$. Consequently $1+q_{\mathbb R}(K_{p,q})$ is the least scalar diagonal value that permits every unit cross block. A factorization of $M$ with both sets of squared row norms bounded by a scalar $\mu$ exists exactly when $\gamma_2(M)\le\mu$: balance the factors by reciprocal positive rescaling and, when necessary, add perpendicular coordinates to fill the diagonal. It follows from (11.12) that

$$
B_{\mathrm{res}}(K_{p,q})
=2\sqrt{pq}\bigl(1+q_{\mathbb R}(K_{p,q})\bigr).
\tag{11.13}
$$

Equivalently, the partwise constant reserved diagonals $s,t$ are feasible when $\sqrt{st}\ge1+q_{\mathbb R}(K_{p,q})$, and the minimizing pair satisfies $ps=qt$. This identifies the reserved parameter on complete bipartite graphs with an established completion invariant, after rescaling its normalization. In particular, [23, Corollary 4.2] evaluates the real inclusion number on equal bipartite parts of power-of-two size using a Hadamard matrix.

**Proposition 11.6 (a partial Hadamard criterion).** Let $p\ge2$ and put $h=2^{\lceil\log_2p\rceil}$. Suppose $q\ge h$. Then $B_{\mathrm{res}}(K_{p,q})=2p\sqrt q$, and the two budgets coincide exactly when there is a sign matrix $H$ with

$$
HH^T=qI_p.
\tag{11.14}
$$

**Proof.** For the reserved lower bound it suffices to find $h$ sign columns whose outer products average to $I_p$. A Sylvester Hadamard matrix of order $h$ is obtained from $H_1=(1)$ by the recursion

$$
H_{2r}=\begin{pmatrix}H_r&H_r\\H_r&-H_r\end{pmatrix}.
$$

Block multiplication gives $H_hH_h^T=hI_h$. Take its first $p$ rows and call their columns $z_1,\ldots,z_h\in\{-1,1\}^p$. Then

$$
\frac1h\sum_{\ell=1}^h z_\ell z_\ell^T=I_p.
\tag{11.15}
$$

Because $q\ge h$, a unit request on $K_{p,q}$ can contain all these columns, with arbitrary additional sign columns. There is no requirement that $q$ be a multiple of $h$.

As above, average the common diagonal within each side to obtain constant hub mass $s$ and leaf mass $t$. In the completion of the chosen request, let $A$ be the Gram matrix of the hub vectors $h_i$. For the leaf with column $z_\ell$, the inner product of its vector with $\sum_i (z_\ell)_i h_i$ is $p$. By Cauchy–Schwarz, $p^2\le t z_\ell^TAz_\ell$. Average these inequalities over the first $h$ columns, using (11.15), to get $p^2\le t\operatorname{tr}A=pst$. Thus $ps+qt\ge2\sqrt{pqst}\ge2p\sqrt q$.

For the reverse bound, choose orthogonal hub vectors of squared norm $\sqrt q$. For any unit cross block, each leaf has a prescribed projection onto their span of squared norm at most $p/\sqrt q$. Fill the remaining squared norm with a perpendicular component. This reserves leaf mass $p/\sqrt q$ for all requests, so the trace is $2p\sqrt q$.

For every sign matrix, $\|M\|_*\le\sqrt p\,\|M\|_F=p\sqrt q$, with equality exactly when its $p$ singular values are equal, that is, $MM^T=qI_p$. There are only finitely many sign matrices. By (11.11), the adaptive budget reaches the reserved value exactly when at least one such matrix exists. $\square$

The argument in fact works with any collection of at most $q$ sign columns having the averaging property (11.15); the Sylvester construction is a universal sufficient choice of size $h$. Thus the sufficient threshold is at most the next power of two above or equal to $p$, rather than the number $2^{p-1}$ of sign classes. It is linear in $p$, since $p\le h<2p$.

**Corollary 11.7 (arithmetic obstruction).** For $p\ge3$ and $q\ge2^{\lceil\log_2p\rceil}$,

$$
q\not\equiv0\pmod4
\quad\Longrightarrow\quad
B_{\mathrm{ad}}(K_{p,q})<B_{\mathrm{res}}(K_{p,q}).
\tag{11.16}
$$

**Proof.** If three sign rows are pairwise orthogonal, switch the signs of columns to make the first row all ones. The second and third rows each have $q/2$ positive and $q/2$ negative entries. If $a,b,c,d$ count the four sign pairs in these last two rows, orthogonality to the first row gives $a+b=a+c=q/2$, and orthogonality of the last two gives $a+d=q/2$. Together with $a+b+c+d=q$, this implies $a=b=c=d=q/4$. Hence $4$ divides $q$. Proposition 11.6 gives strict inequality whenever this necessary condition fails. For $p=2$ the corresponding obstruction is odd $q$, as in Theorem 11.5. $\square$

The divisibility condition alone does not establish the existence of a partial Hadamard matrix. The threshold in Proposition 11.6 is sufficient, and its equality criterion is exact within that range. For example, the conclusion applies for $p=4,8,16$ already at $q=p$, and for $p=20$ at $q=32$.

### 11.4. Cycles: equality beyond chordal graphs

**Proposition 11.8 (cycle budgets).** For every $n\ge3$,

$$
B_{\mathrm{ad}}(C_n)=B_{\mathrm{res}}(C_n)
=\frac{n}{\cos(\pi/n)}.
\tag{11.17}
$$

For $n\ge4$, Nævdal and Woerdeman [23, Theorem 4.4] obtain $p_{\mathbb R}(C_n)=1-\cos(\pi/n)$ for their normalized cone inclusion number. Their relation $p_{\mathbb R}=q_{\mathbb R}/(1+q_{\mathbb R})$ [23, (16)] therefore gives $1+q_{\mathbb R}(C_n)=\sec(\pi/n)$. For these cycles the maximal cliques are edges, so the partial correlation matrices in their setting have exactly the unit edge box considered here. The scalar diagonal threshold is thus $\sec(\pi/n)$. Averaging any feasible reserved diagonal over cyclic rotations preserves feasibility and trace, so the optimal reserved trace is $n\sec(\pi/n)$. The argument below establishes the adaptive equality directly and includes $n=3$, which is outside the range of the cited theorem.

**Proof.** Label the vertices $0,\ldots,n-1$ in cyclic order and let $c=\cos(\pi/n)>0$. By switching signs at vertices, every sign corner of the edge box can be brought to one with its first $n-1$ edge signs positive and its last edge sign either positive or negative. In the first case, the all-ones matrix realizes the request, and adding $(1/c-1)I$ gives diagonal $1/c$. In the second case, take planar vectors

$$
v_j=c^{-1/2}\bigl(\cos(j\pi/n),\sin(j\pi/n)\bigr).
$$

The consecutive inner products are one and the last is minus one. Their Gram matrix has diagonal $1/c$. Undo the vertex sign switches by diagonal congruence. All corners therefore have completions with the same diagonal $1/c$. Convex combinations realize the whole box, proving the reserved upper bound $n/c$.

For the lower bound, let $A_-$ be the symmetric signed adjacency matrix of the cycle with exactly its closing edge negative. Its eigenvalues are $2\cos((2\ell+1)\pi/n)$, $0\le\ell<n$: the vectors with components $\exp((2\ell+1)\pi\mathrm{i}j/n)$ form an orthogonal complex eigenbasis, satisfying the antiperiodic boundary condition at the closing edge. Its largest eigenvalue is $2c$. Thus $S=I-A_-/(2c)\succeq0$. Any PSD completion $X$ of the request whose edge entries agree with $A_-$ satisfies

$$
0\le\langle S,X\rangle
=\operatorname{tr}X-\frac{2n}{2c}.
$$

Hence the adaptive budget is at least $n/c$. Combining the bounds proves (11.17). $\square$

For $n\ge4$ the cycle is not chordal. Equality of the two budgets therefore does not characterize chordal graphs.

## 12. Scope and further directions

The conic Slater argument is classical, and its Lean formulation provides reusable infrastructure for equality-constrained semidefinite programs. The second part of the paper uses completion cone polarity, compatible local constructions, and sparse norm estimates to analyze a separate robust budget problem. The exact characterization (10.2), common-diagonal criterion (10.5), and the comparison of the two orders of choice distinguish this problem from finding a particular PSD completion.

The family in Theorem 11.5 shows that the nonadaptive budget can be strictly greater than the adaptive one. On chordal graphs and cycles the ratio is one; in the stated range of complete bipartite graphs the partial Hadamard criterion describes equality, with the mod-four obstruction giving further strict separations. Formula (11.13) connects the reserved budget with established cone inclusion numbers, while (11.11) expresses the adaptive budget through nuclear norms. It would be useful to characterize other graph classes with ratio one and to bound the largest possible ratio, as well as to find completion constructions beyond compatible stars.

## Appendix A. Formal verification in Lean

The source [10] is written in Lean 4.36.0 [5] with [mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The supporting-point separation theorem used in Lemma 2.1 is in [`Mathlib/Analysis/LocallyConvex/Separation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192).

Theorem 2.2 is `attained_conic_dual_of_local_lift_sup`, with the supporting argument in `conic_exists_support_sup`. Theorem 2.3 is `conic_slater_dual_bddAbove`; its proof uses `conic_slater_local_lift` and `conic_slater_dual_sup`. The earlier attained versions remain available as specializations. Theorem 1.1 is `attained_matrix_slater_bddAbove`, while `attained_matrix_slater` also gives primal attainment under compactness. Corollaries 4.1 and 5.1 use this compact version in `graph_dual_via_slater` and `elliptope_attained_dual`, respectively. The specialized Laplacian objective is `maxCut_sdp_attained`.

The interval theorem (6.3) is `robust_diagonal_center_psd_iff`, with `robust_diagonal_psd_iff` its scalar specialization. Theorem 6.4 is `edge_dual_l1_bound_local`; Proposition 6.5 is represented by the entrywise, geometric-mean, and global elementary estimates in Table A.1. The mean-degree comparison and its equality-implies-regular direction are `twice_edges_le_card_spectralRadius` and `regular_of_twice_edges_eq_card_spectralRadius`. The converse follows from the maximum-degree argument in Section 6.3. Corollary 6.7 corresponds to `theta_dual_l1_edge_count` and `exists_theta_dual_edge_count_bound`.

For Theorem 7.1, `weighted_diagonal_box_budget_iff` and `diagonal_box_reserve_budget_iff` give the exact trace conditions, `weighted_laplacian_psd` gives the witness, and `diagonal_center_eq_rows_of_full_budget` gives uniqueness after subtracting the reserve. Corollary 7.2 is `graph_adaptive_box_iff` and `graph_adaptive_sharp_radius`. Theorem 7.3 is `star_fixed_diagonal_box_completion_iff`, with `star_completion_fixed_diagonal` providing its completion. The free-diagonal versions are `star_row_completion_iff` and `star_box_completion_iff`. The uniform squared radius condition is `uniform_star_completion_iff`; (7.9) is its positive square-root form. Lemma 8.1 and Corollary 8.3 are `sparse_psd_row_sq_le`, `sparse_psd_row_l1_le`, and `theta_dual_l1_fractional_cover`, with `supported_symm_l1_le_fractional_cover` checking the general cover inequality.

Theorem 10.1 is represented by `free_completion_budget_iff_sparse_l1`, and Theorem 10.2 by `fixed_partial_completion_iff` and `reserved_diagonal_iff_sparse_psd`. Theorem 9.1 is `indexed_star_reserve_compose`, with `triangleFree_star_box_completion` and `fractional_cover_to_star_split` giving the split construction and the comparison with fractional covers. The quantitative split conclusion (10.4) uses `theta_dual_l1_star_split` and the exact adaptive completion criterion. Theorem 11.1 is `forest_weighted_reserve` and `forest_reserved_iff_adaptive`. For Theorem 11.5, `twoHub_pattern_trace_lower` and `twoHub_pattern_attains_cost` establish the exact corner cost; `twoHub_adaptive_exact` gives the adaptive threshold in the trace-at-most formulation, `twoHub_reserved_exact` gives the fixed-diagonal threshold, and `twoHubCost_lt_reserve_iff_odd` checks the parity separation. The graph is represented by the cross block on `Bool ⊕ J`; adding nonnegative diagonal mass identifies the trace-at-most and exact-trace budgets. The general bipartite upper construction is certified by `bipartite_reserved_upper`.

The library also retains the original graph-specific separation proof. It uses the box of radius $1/n^2$ and the compact trace-one slice to shift the objective by a common lower bound. Applying Lemma 2.1 to the hypograph of attainable symmetric edge averages yields $\ell(u)+\beta(\langle C,X\rangle-L)\le\beta(p_C(G)-L)$ with $\beta>0$. If $H_{ij}=\ell(E^{ij})$ on edges and is zero otherwise, taking $u_{ij}=X_{ij}$ on edges and zero elsewhere gives $\langle C,X\rangle+\langle H,X\rangle/\beta\le p_C(G)$ for every trace-one positive semidefinite $X$. The correction $Y=-(H+H^T)/(2\beta)$ is supported on edges, and the normalized rank-one test proves its dual feasibility. The declarations `exists_weighted_edge_support` and `exists_matrix_dual_certificate` check this argument. Corollary 4.1 now gives a separate route through the abstract Slater theorem.

The clique completion argument in Corollary 11.2 is also checked directly by `psd_pivot_residual`, `sparse_psd_pairing_of_cliques`, and `partial_completion_of_cliques`, and the weighted and unit-box reserve conclusions are `elimination_weighted_reserve` and `elimination_reserved_iff_adaptive`. These statements use the induced-subgraph simplicial elimination property. The adapter `simplicialElimination_of_order` checks the perfect-elimination-order version, and `split_simplicialElimination` checks the split hypothesis directly. The classical equivalence between chordality and perfect elimination is proved independently in the registered graph-class formalization [26]; it is not imported into the present build, since the two libraries use different Lean toolchains. The strictly positive trace formulation suffices for positive budgets; the zero envelope or edgeless case follows directly.

The matrix equivalence and reciprocal clique constraints of Proposition 11.3 are checked by `diagonal_sub_ones_psd_iff` and `elimination_reserved_diagonal_iff_reciprocals`. The coordinate change and scalar elimination in the split program are checked by `reciprocal_diagonal_change` and `split_profile_leaf_minimum`; the maximal-clique enumeration for a split partition is given in the text. The complete-split result uses the matching lower and upper certificates `completeSplit_negative_trace_lower` and `completeSplit_reserved_upper`.

Table A.1 records the scope of the Lean verification. The full general matrix-norm and cone-inclusion identities, the strengthened partial Hadamard criterion and arithmetic obstruction of Section 11.3, the cycle formula in Section 11.4, and the auxiliary optimization and minimum-existence consequences are developed mathematically in the text rather than as separate Lean declarations.

Every declaration in Table A.1 belongs to the namespace `ThetaSDP`; the fully qualified name of the original theta certificate distinguishes it from the declaration in Mu's library. In the last column $\mathcal A_0$ denotes the exact output of `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The table contains all 153 declarations checked by `ThetaSDP/Audit.lean`.

| Statement or ingredient | Lean declarations | Axioms |
|---|---|---|
| Trace-one entry bound and compactness | `entry_mem_Icc`, `feasible_isCompact` | $\mathcal A_0$ |
| Theta primal attainment and upper certificates | `exists_theta_maximizer`, `theta_le_of_majorant` | $\mathcal A_0$ |
| Nondegenerate support | `support_positive_objective` | $\mathcal A_0$ |
| Uniform PSD perturbation | `psd_diagonal_add_of_entry_bound` | $\mathcal A_0$ |
| Original theta hypograph | `box_mem_hypograph`, `exists_edge_support` | $\mathcal A_0$ |
| Trace-one rank-one test | `psd_of_nonneg_on_trace_one` | $\mathcal A_0$ |
| Original theta dual attainment | `ThetaSDP.exists_dual_certificate` | $\mathcal A_0$ |
| All-ones matrix and cardinality bounds | `posSemidef_allOnes`, `objective_allOnes`, `theta_le_card` | $\mathcal A_0$ |
| General graph objective: primal attainment and support | `exists_matrixOpt_maximizer`, `exists_weighted_edge_support` | $\mathcal A_0$ |
| General graph objective: original duality proof | `matrixOpt_le_of_dual_certificate`, `exists_matrix_dual_certificate`, `matrixOpt_isLeast_dual` | $\mathcal A_0$ |
| Theta specialization | `matrixOpt_allOnes` | $\mathcal A_0$ |
| Interval and graph-box criteria | `robust_diagonal_psd_iff`, `edge_box_psd_iff` | $\mathcal A_0$ |
| Conic hypograph support and local lift | `conic_exists_support`, `attained_conic_dual_of_local_lift` | $\mathcal A_0$ |
| Slater, onto and general equality maps | `attained_conic_dual_surjective`, `attained_conic_dual` | $\mathcal A_0$ |
| Normalized support bound | `normalized_support_l1_bound` | $\mathcal A_0$ |
| Positive definite margin and interior | `posDef_has_scalar_margin`, `posDef_mem_symmetricPSD_interior` | $\mathcal A_0$ |
| Matrix adjoint and attained Slater | `matrixAdjoint_pairing`, `attained_matrix_slater` | $\mathcal A_0$ |
| Compact elliptope and diagonal duality | `elliptope_isCompact`, `elliptope_attained_dual` | $\mathcal A_0$ |
| Max-Cut relaxation | `maxCut_sdp_attained` | $\mathcal A_0$ |
| Bounds on dual coefficients | `optimal_multiplier_l1_of_box`, `edge_dual_l1_bound`, `exists_theta_dual_l1_bound` | $\mathcal A_0$ |
| Graph equality rows and compactness | `graphEqualities_iff`, `graph_symmetric_feasible_isCompact` | $\mathcal A_0$ |
| Graph duality from Slater | `graph_dual_via_slater` | $\mathcal A_0$ |
| Spectral shift and interval test | `scalar_sub_smul_psd_iff`, `nonneg_envelope_psd_iff_radius` | $\mathcal A_0$ |
| Positive graph spectral radius | `graphSpectralRadius_pos_of_edge` | $\mathcal A_0$ |
| Exact spectral box and radius | `edge_box_psd_iff_spectralRadius`, `edge_box_sharp_radius` | $\mathcal A_0$ |
| Spectral theta certificate bound | `exists_theta_dual_spectral_bound` | $\mathcal A_0$ |
| PSD entry bound and entrywise dual estimate | `psd_abs_entry_le_diag_mean`, `edge_dual_abs_entry_le` | $\mathcal A_0$ |
| Global objective lower bound and PSD correction | `edgeCorrection_psd_of_global_lower`, `edgeCorrection_abs_le_of_global_lower` | $\mathcal A_0$ |
| Oriented-edge counting and global norm bound | `supported_l1_le_edge_count`, `edge_dual_l1_bound_global_elementary` | $\mathcal A_0$ |
| Elementary theta certificate bounds | `theta_dual_l1_edge_count`, `exists_theta_dual_edge_count_bound` | $\mathcal A_0$ |
| Mean-degree spectral comparison and equality | `twice_edges_le_card_spectralRadius`, `regular_of_twice_edges_eq_card_spectralRadius`, `global_elementary_le_spectral` | $\mathcal A_0$ |
| Localized graph perturbation estimate | `edge_dual_l1_bound_local` | $\mathcal A_0$ |
| Finite-supremum support and local duality | `conic_exists_support_sup`, `attained_conic_dual_of_local_lift_sup` | $\mathcal A_0$ |
| Finite-dimensional range lift and conic Slater | `conic_slater_local_lift`, `conic_slater_dual_sup`, `conic_slater_dual_bddAbove` | $\mathcal A_0$ |
| Matrix Slater at a finite supremum | `attained_matrix_slater_bddAbove` | $\mathcal A_0$ |
| General diagonal-center interval criterion | `robust_diagonal_center_psd_iff` | $\mathcal A_0$ |
| Weighted Laplacian and exact diagonal budget | `weighted_laplacian_psd`, `weighted_diagonal_box_budget_iff`, `diagonal_center_eq_rows_of_full_budget` | $\mathcal A_0$ |
| Optimized graph radius and comparison | `graph_adaptive_box_iff`, `graph_adaptive_sharp_radius`, `scalar_radius_le_adaptive_radius` | $\mathcal A_0$ |
| PSD squared and geometric entry bounds | `psd_entry_sq_le_diag_product`, `psd_abs_entry_le_diag_geom`, `diag_geom_le_diag_mean`, `edge_dual_abs_entry_geometric` | $\mathcal A_0$ |
| Independent neighborhood row estimates | `sparse_psd_row_sq_le`, `sparse_psd_row_l1_le`, `sparse_psd_l1_le_sqrt_degrees`, `theta_dual_l1_triangleFree` | $\mathcal A_0$ |
| Fractional vertex cover estimates | `supported_symm_l1_le_fractional_cover`, `theta_dual_l1_fractional_cover` | $\mathcal A_0$ |
| Trace budget with a prescribed diagonal reserve | `diagonal_box_reserve_budget_iff` | $\mathcal A_0$ |
| Star trace and free-diagonal completion | `star_row_trace_sq_bound`, `star_row_completion_iff`, `star_box_completion_iff`, `uniform_star_completion_iff` | $\mathcal A_0$ |
| Fixed-diagonal completion before the request | `star_completion_fixed_diagonal`, `star_fixed_diagonal_box_completion_iff` | $\mathcal A_0$ |
| Compatible reserve costs and local patches | `starReserveDiag_sum`, `starReserveDiag_optimal_cost`, `compatible_star_patch`, `psd_sum_patches` | $\mathcal A_0$ |
| Composition and edge splitting | `compatible_star_reserve_compose`, `compatible_star_box_completion`, `triangleFree_star_box_completion` | $\mathcal A_0$ |
| Completion and sparse norm estimates | `correction_l1_of_unit_completion`, `compatible_split_dual_l1`, `triangleFree_split_dual_l1`, `theta_dual_l1_star_split` | $\mathcal A_0$ |
| Indexed patches and comparison with LP | `indexed_star_reserve_compose`, `fractional_cover_to_star_split` | $\mathcal A_0$ |
| Adaptive projection and polarity | `completionProjection_compact`, `completionProjection_convex`, `completionMask_functional_pairing`, `free_completion_budget_iff_sparse_l1` | $\mathcal A_0$ |
| Fixed-diagonal projection and polarity | `completionDiagProjection_compact`, `completionDiagProjection_convex`, `completionDiagMask_functional_pairing`, `fixed_partial_completion_iff`, `supported_pairing_diag_edges`, `reserved_diagonal_iff_sparse_psd` | $\mathcal A_0$ |
| Forest bridge correlations | `bridge_cut_sign`, `bridge_correlation_patch`, `psd_entry_product`, `forest_unit_correlation` | $\mathcal A_0$ |
| Weighted forest reserves | `forest_weighted_reserve`, `forest_reserved_iff_adaptive` | $\mathcal A_0$ |
| Exact two-hub corner trace | `twoHub_partition`, `twice_sqrt_le_half_add`, `twoHub_pattern_trace_lower`, `twoHub_type_patch`, `twoHub_pattern_attains_cost` | $\mathcal A_0$ |
| Convex box and balanced cost | `unit_box_of_corners`, `twoHubCost_le_balanced`, `sign_switch_psd`, `twoHub_sign_completion_upper`, `twoHubCompletionSet_convex`, `twoHub_adaptive_upper`, `twoHub_adaptive_exact_of_balanced` | $\mathcal A_0$ |
| Common bipartite reserve | `bipartite_reserved_upper`, `twoHub_mixed_pair_budget`, `twoHub_reserved_lower`, `twoHub_reserved_exact` | $\mathcal A_0$ |
| Exact adaptive threshold and parity | `exists_twoHub_balanced_partition`, `twoHub_adaptive_exact`, `twoHubCost_le_reserve`, `twoHubCost_eq_reserve_iff_even`, `twoHubCost_lt_reserve_iff_odd` | $\mathcal A_0$ |
| Sparse PSD pivot and clique tests | `psd_pivot_residual`, `clique_vector_pairing_nonneg`, `sparse_psd_pairing_of_cliques` | $\mathcal A_0$ |
| Completion under simplicial elimination | `partial_completion_of_cliques`, `elimination_weighted_reserve`, `simplicialElimination_of_order` | $\mathcal A_0$ |
| Reciprocal matrix criterion and complete-split bounds | `diagonal_sub_ones_psd_iff`, `completeSplit_negative_trace_lower`, `completeSplit_reserved_upper` | $\mathcal A_0$ |
| Elimination for split graphs and reciprocal clique budget | `split_simplicialElimination`, `elimination_reserved_iff_adaptive`, `elimination_reserved_diagonal_iff_reciprocals` | $\mathcal A_0$ |
| Independent-side reciprocal cost and coordinate change | `reciprocal_leaf_cost_lower`, `reciprocal_leaf_cost_attained`, `split_profile_leaf_minimum`, `reciprocal_diagonal_change` | $\mathcal A_0$ |

*Table A.1. Declarations and their axiom dependencies.*

To reproduce the verification with the toolchain pinned in `lean-toolchain`, run the following commands:

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git
cd lovasz-theta
git checkout 33586aeee4a7133917566e8211d2c3f6302a6051
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The full build and all 153 axiom queries completed successfully in the [public verification run](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891). The formalization of Lovász's orthonormal bound and the capacity of the pentagon [9] is available at an earlier revision of the same repository.

The strict vector coloring application of Section 4 was also used in the generalized Mycielski package at [revision f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9), which imports the earlier theta specialization at [revision a5cacd7](https://github.com/jtraverso/lovasz-theta/tree/a5cacd79836e585003ecd54e814c4436cb5282cf). Its [verification run](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942) checked seventy-six declarations and passed Palomar's preliminary verification of the independently stated order and equality theorems. The expanded conic and matrix results in the present paper are checked by the Lean build at [10].

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, the Lean formalization, and the preparation of the manuscript, while Claude Opus 5.5 (Anthropic) helped check the mathematical results and review earlier drafts. Lean and mathlib were used to verify the results listed in Appendix A. SciPy/HiGHS was used to explore diagonal budgets and fractional vertex covers; finite numerical and rational checks informed the choice of estimates. The author remains responsible for the mathematical arguments, references, code, and presentation. No AI system is listed as an author.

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

10. J. P. Traverso Gianini. *ThetaSDP*. Lean library, 2026. [Source revision 33586aeee4a7133917566e8211d2c3f6302a6051](https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051).

11. A. Ben-Tal and A. Nemirovski. *Lectures on Modern Convex Optimization: Analysis, Algorithms, and Engineering Applications*. MPS-SIAM Series on Optimization, SIAM, 2001. [DOI](https://doi.org/10.1137/1.9780898718829).

12. M. Hladík. Positive semidefiniteness and positive definiteness of a linear parametric interval matrix. In M. Ceberio and V. Kreinovich (eds.), *Constraint Programming and Decision Making: Theory and Applications*, Studies in Systems, Decision and Control, vol. 100, Springer, Cham, 2018, 77–88. [DOI](https://doi.org/10.1007/978-3-319-61753-4_11) · [Author version](https://arxiv.org/abs/1704.05782).

13. D. R. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45**(2) (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Author version](https://arxiv.org/abs/cs/9812008).

14. M. X. Goemans and D. P. Williamson. Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming. *Journal of the ACM* **42**(6) (1995), 1115–1145. [DOI](https://doi.org/10.1145/227683.227684) · [Author version](https://www-math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf).

15. Qatlib project. Semidefinite duality and diamond norm optimization. Lean library documentation, module `Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality`, especially `Program.primalSlater_dual_attained`. [Documentation](https://quantum-atlas-ai.github.io/qatlib/docs/Qatlib/Concepts/SdpDuality/StrongDuality/SdpDuality.html) (accessed December 8, 2026).

16. S. Chen. Conic strong duality under generalized Slater. Prove2Me, August 13, 2026, declaration `ConvexOptimization.conic_slater_strong_duality`. [Formalization](https://prove2.me/theorems/78641e60-4f5b-4ab6-bcc6-786f0c71b904).

17. L. Postle. Refined absorption: a new proof of the Existence Conjecture and its applications to extremal and probabilistic design theory. In *Proceedings of the International Congress of Mathematicians 2026*, vol. 6, 212–231, 2026. [DOI](https://doi.org/10.1137/25M1805977).

18. J. P. Traverso Gianini. *Triangle decompositions III: Physical typed absorption and prescribed statistics*. Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.23867836) · [Manuscript](https://aixiv.online/abs/2611.00018) · [Source archive](https://github.com/jtraverso/nash-williams-triangle-decompositions-release/releases/tag/paper-iii-preprint-1.0).

19. R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz. Positive definite completions of partial Hermitian matrices. *Linear Algebra and its Applications* **58** (1984), 109–124. [DOI](https://doi.org/10.1016/0024-3795(84)90207-6).

20. Y. Zheng, G. Fantuzzi, A. Papachristodoulou, P. Goulart, and A. Wynn. Chordal decomposition in operator-splitting methods for sparse semidefinite programs. *Mathematical Programming* **180** (2020), 489–532. [DOI](https://doi.org/10.1007/s10107-019-01366-3).

21. G. Obozinski, L. Jacob, and J.-P. Vert. Group Lasso with Overlaps: the Latent Group Lasso approach. 2011. [arXiv:1110.0413](https://arxiv.org/abs/1110.0413).

22. N. Srebro and A. Shraibman. Rank, trace-norm and max-norm. In *Learning Theory*, COLT 2005, LNAI 3559, Springer, 2005, 545–560. [DOI](https://doi.org/10.1007/11503415_37).

23. G. Nævdal and H. J. Woerdeman. Cone inclusion numbers. *SIAM Journal on Matrix Analysis and Applications* **19**(3) (1998), 613–639. [DOI](https://doi.org/10.1137/S0895479896296908).

24. J. P. Traverso Gianini. *Affine profile reduction for fractional triangle packings in split graphs*. Preprint 1.4, 2026. [Manuscript](https://github.com/jtraverso/erdos-81-chordal-clique-partitions/blob/main/preprints/PAPER_I/01_manuscript/PAPER_I_preprint_v1.4_en.pdf) · [Formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-28-000028&version=2).

25. J. P. Traverso Gianini. *Complete-split extremizers for a fractional triangle-cover functional on chordal graphs*. Preprint 1.3, 2026. [Manuscript](https://github.com/jtraverso/erdos-81-chordal-clique-partitions/blob/main/preprints/PAPER_II/01_manuscript/PAPER_II_preprint_v1.3_en.pdf) · [Formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-29-000004&version=1).

26. J. P. Traverso Gianini. *Chordal, split, threshold and cograph structure*. Lean formalization of the classical graph-class results, 2026. [Source revision ed65dcd](https://github.com/jtraverso/chordal-split-threshold-graphs/tree/ed65dcdc7339767d3e8e412420abbf54eae65ddb) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000006&version=1).
