# Attained semidefinite duality in Lean, with applications to graph optimization

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research note · Draft 0.5 · December 8, 2026**  
**Reserved DOI:** [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117)  
**Repository:** https://github.com/jtraverso/lovasz-theta

## Abstract

We formalize attained conic duality in Lean for a compact equality-constrained section of a convex cone with a strictly feasible point. The proof separates a hypograph of attainable perturbations at the primal optimum and obtains a supporting functional with positive objective coefficient. Restricting the equality map to its range allows redundant constraints. We specialize the theorem to real symmetric positive semidefinite matrices and use it for the Lovász theta program with an arbitrary symmetric objective and for the Goemans–Williamson relaxation of Max-Cut. We also bound optimal multipliers when a whole box of right-hand-side perturbations is feasible. For theta, a scalar-center interval criterion of Rohn gives the largest radius of the box realized by a particular perturbation of $I/n$, namely $1/(n\rho(A_G))$ for a graph with an edge. Every optimal edge-supported dual correction then has entrywise $\ell^1$ norm at most $n\rho(A_G)\vartheta(G)$. The conic theorem, both applications, the spectral radius formula, and the multiplier estimates are verified in Lean.

**2020 Mathematics Subject Classification.** Primary 90C22, 68V20. Secondary 90C25, 05C50, 15B48, 65G40.

**Keywords.** Conic duality, Slater's condition, semidefinite programming, Lovász theta number, Max-Cut, interval matrices, Lean.

## 1. Introduction

Lovász [1, Theorem 4] expresses the theta number of a graph as the maximum of the sum of the entries of a positive semidefinite matrix with trace one and zeros on the edges. Its dual replaces the edge constraints by free coefficients, and the dual minimum is attained by [1, Theorem 3]. Lovász's proof of Theorem 4 uses separation in a space whose coordinates are edge products and an objective value, all obtained from rank-one matrices. The same semidefinite program appears in [3, Section 18.3.3].

We needed a formal proof of the attained certificate while studying the theta number of generalized Mycielski graphs [8], where the certificate supplies an optimal strict vector coloring. Jinshan Mu's library [7] uses geometric Hahn–Banach separation and rank-one tests in `approx_dual` to construct a certificate for each $t>\vartheta(G)$, and then takes a convergent subsequence of the corresponding matrices in `exists_dual_certificate`. We instead separate at the optimum, using a neighborhood of feasible perturbations to ensure that the coefficient of the objective is positive.

There is nothing specific to graphs about this last step. The trace-one program has the strictly feasible matrix $I/n$, and the Max-Cut relaxation has the strictly feasible matrix $I$. In either case, small perturbations of the equality constraints can be realized while keeping the objective bounded below. This is the usual geometric argument behind Slater's condition [2, Sections 5.2.3, 5.3.2, and 5.9.1; 11, Section 2.4]. We first isolate that argument in a conic form and then derive the matrix theorem used in both applications.

All matrices below are real. For a finite nonempty index set $V$ of cardinality $n$, let $\mathbb S^V$ denote the space of symmetric matrices indexed by $V$. We use the pairing $\langle C,X\rangle=\sum_{i,j\in V}C_{ij}X_{ij}$, which agrees with $\operatorname{tr}(CX)$ on symmetric matrices. The notation $X\succeq0$ includes symmetry and means $v^TXv\ge0$ for all $v$; $X\succ0$ requires strict inequality for every nonzero $v$.

Let $I_0$ be a finite set of equality indices, let $D_i\in\mathbb S^V$ for $i\in I_0$, and let $C\in\mathbb S^V$. Define

$$
\mathcal A(X)_i=\langle D_i,X\rangle,\qquad
\mathcal A^*(y)=\sum_{i\in I_0}y_iD_i.
\tag{1.1}
$$

**Theorem 1.1 (attained semidefinite duality).** Suppose the set $\mathcal F=\{X\in\mathbb S^V:X\succeq0,\ \mathcal A(X)=b\}$ is compact and contains a matrix $X_0\succ0$. Then

$$
\max_{X\in\mathcal F}\langle C,X\rangle
=
\min_{\substack{y\in\mathbb R^{I_0}\\
                    \mathcal A^*(y)-C\succeq0}}
\sum_{i\in I_0}y_i b_i.
\tag{1.2}
$$

Both extrema are attained. No linear independence of the matrices $D_i$ is required.

This is a classical consequence of conic duality under Slater's condition. The compactness assumption ensures primal attainment as well as finiteness; more general versions of Slater's theorem do not require the whole feasible set to be compact. Related formalizations include the complex Hermitian SDP development in Qatlib [15] and the generalized conic Slater theorem in Chen's development [16]. Our purpose is to give the argument for finite-dimensional real cones in a form that can be instantiated with mathlib matrices, including deliberately redundant equality systems. In particular, the two orientations of an edge can both be used in the theta program.

Section 2 proves the conic result. Section 3 passes to symmetric matrices, and Sections 4 and 5 apply the same theorem to theta and Max-Cut. The size of the perturbation neighborhood becomes relevant when we want bounds on the dual coefficients rather than only their existence. Section 6 gives those bounds, including a spectral estimate for theta derived from Rohn's interval-matrix criterion [4]. Appendix A identifies the Lean declarations.

## 2. Separation at an attained optimum

Let $M$ and $E$ be real vector spaces, with $E$ normed, and let $K\subseteq M$ be a convex cone containing zero. We use only the facts that $K$ is convex and that $rX\in K$ for $X\in K$ and $r\ge0$. Let $A:M\to E$ and $c:M\to\mathbb R$ be linear. For a right-hand side $b\in E$, suppose that the primal problem

$$
p=\max\{c(X):X\in K,\ A(X)=b\}
\tag{2.1}
$$

has a maximizer $X_*$.

### 2.1. A supporting functional with positive objective coefficient

**Lemma 2.1 (nondegenerate support).** Let $\mathcal S\subseteq E\times\mathbb R$ be convex with nonempty interior. Suppose $(0,q)\notin\operatorname{int}\mathcal S$, $(0,q-1)\in\mathcal S$, and for each $u\in E$ there is an $a>0$ with $(au,0)\in\mathcal S$. There is a continuous linear functional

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
\exists X\in K:\quad A(X)=b+u,\quad c(X)\ge L .
\tag{2.3}
$$

This hypothesis concerns a neighborhood of the right-hand side. It does not require compactness of the perturbed sections or a bound on their optimal values.

**Theorem 2.2 (duality from a local lift).** Under (2.1) and (2.3), there is a linear functional $y:E\to\mathbb R$ such that

$$
y(b)=p,\qquad c(X)\le y(A(X))\quad(X\in K).
\tag{2.4}
$$

In particular, the dual minimum is attained.

**Proof.** Consider the shifted hypograph

$$
\mathcal H=\{(u,z):\exists X\in K,\ 
 A(X)=b+u,\ z\le c(X)-L\}.
\tag{2.5}
$$

If $X$ and $X'$ witness two points of $\mathcal H$, then their convex combination witnesses the corresponding combination of the points, since $A$ and $c$ are linear. Thus $\mathcal H$ is convex. By (2.3) it contains the open set $B(0,\varepsilon)\times(-\infty,0)$. If $(0,z)\in\mathcal H$, the witnessing $X$ is feasible for (2.1), and $z\le c(X)-L\le p-L$. On the other hand the maximizer $X_*$ witnesses $(0,p-L)$ and $(0,p-L-1)$. The first point is not interior: arbitrarily close points directly above it have second coordinate greater than $p-L$ and are not in $\mathcal H$.

For each $u\in E$ choose $a>0$ sufficiently small that $\|au\|<\varepsilon$. The local lift implies $(au,0)\in\mathcal H$. Lemma 2.1 now gives a supporting functional with $\beta>0$ at $(0,p-L)$. For any $X\in K$, the point $(A(X)-b,c(X)-L)$ is in $\mathcal H$, so

$$
\ell(A(X)-b)+\beta(c(X)-L)\le\beta(p-L).
$$

Canceling the common term $-\beta L$, dividing by $\beta$, and setting $y=-\ell/\beta$ gives

$$
c(X)-y(A(X))\le p-y(b)\qquad(X\in K).
\tag{2.6}
$$

For any $r\ge0$, $rX\in K$. By linearity (2.6) implies $r(c(X)-y(A(X)))\le p-y(b)$. If the expression in parentheses were positive, the left side would exceed the fixed right side for large enough $r$. Therefore $c(X)\le y(A(X))$ on $K$.

Taking $X=0$ in (2.6) yields $y(b)\le p$. At $X_*$ the inequality just proved gives $p=c(X_*)\le y(A(X_*))=y(b)$. This proves (2.4). For any other dual feasible $y'$ the same inequality at $X_*$ gives $y'(b)\ge p$, so $y$ minimizes the dual objective. $\square$

### 2.3. Slater's condition and redundant equalities

**Theorem 2.3 (attained conic duality).** Suppose now that $M$ and $E$ are finite-dimensional real normed spaces. Let $K$, $A$, and $c$ be as above. If the section $\{X\in K:A(X)=b\}$ is compact and contains a point $X_0\in\operatorname{int}K$, then there exist $X_*\in K$ and $y:E\to\mathbb R$ linear with

$$
A(X_*)=b,\qquad c(X_*)=y(b),\qquad
c(X)\le y(A(X))\quad(X\in K).
\tag{2.7}
$$

**Proof.** The feasible section is nonempty, and a linear functional is continuous in finite dimension. Compactness therefore gives a maximizer $X_*$ with value $p=c(X_*)$.

First suppose $A$ is onto. Choose a basis $(e_i)$ of $E$, and for each basis vector choose $v_i\in M$ with $A(v_i)=e_i$. The map $B:E\to M$ determined by $B(e_i)=v_i$ is a linear right inverse of $A$ and is continuous. Put $L=c(X_0)-1$. The set

$$
\{u:X_0+B(u)\in\operatorname{int}K,\quad c(X_0+B(u))>L\}
$$

is open and contains zero, since $B(0)=0$. Hence it contains some ball $B(0,\varepsilon)$. For $u$ in this ball, the point $X=X_0+B(u)$ belongs to $K$, satisfies $A(X)=b+u$, and has $c(X)>L$. This proves (2.3), and Theorem 2.2 gives the required dual functional.

If $A$ is not onto, take $R=\operatorname{range}A$ as a subspace of $E$. Since $b=A(X_0)$, it lies in $R$. Regarding $A$ as a map into $R$ leaves the feasible section unchanged and gives an onto map. The first part of the proof therefore supplies a functional $y_R:R\to\mathbb R$ with $y_R(b)=p$ and $c(X)\le y_R(A(X))$ on $K$. Extend a basis of $R$ to a basis of $E$, and extend $y_R$ linearly by assigning value zero to the added basis vectors. The resulting $y$ agrees with $y_R$ on $R$, so all the equalities and inequalities in (2.7) are preserved. $\square$

The proof does not require the image of the cone under a linear map to be closed. In the local-lift theorem we assume primal attainment directly; in Theorem 2.3 compactness supplies it. If equality rows are redundant, a perturbation in the original coordinate space need not be feasible, so it is important that the local lift is constructed in the range.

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

**Proof of Theorem 1.1.** The cone $K=\{X\in\mathbb S^V:X\succeq0\}$ is convex, contains zero, and is closed under multiplication by nonnegative scalars. By Section 3.1 the hypothesis $X_0\succ0$ places the feasible point in its interior. Theorem 2.3 with $A=\mathcal A$ and $c(X)=\langle C,X\rangle$ gives $X_*$ and a linear functional on $\mathbb R^{I_0}$. Evaluating the functional on the coordinate basis identifies it with a vector $y$. Its value on $u$ is $\sum_i y_i u_i$, so (2.7) reads

$$
\begin{aligned}
\sum_i y_i b_i&=\langle C,X_*\rangle,\\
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

Thus every primal feasible value is bounded above by every dual feasible value. The equality and feasibility in (3.2) prove that both extrema in (1.2) are attained at a common value. $\square$

We will use a compactness observation for both graph programs. If $X\succeq0$ and $X=R^TR$ is a real Gram factorization, then

$$
|X_{ij}|
\le\sum_k|R_{ki}R_{kj}|
\le\frac12\sum_k(R_{ki}^2+R_{kj}^2)
=\frac{X_{ii}+X_{jj}}2 .
\tag{3.4}
$$

All diagonal entries are nonnegative. In particular, the trace-one positive semidefinite slice has entries in $[-1,1]$ and is closed, hence compact. The cone is closed because symmetry and the inequalities $v^TXv\ge0$ are closed conditions.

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

In particular, let $W=(w_{ij})$ be a symmetric matrix of nonnegative edge weights, with zero entries for missing edges. Its weighted Laplacian is $L_W=\operatorname{diag}(\sum_j w_{ij})-W$. For a sign vector $s\in\{-1,1\}^V$,

$$
\left\langle\frac14L_W,ss^T\right\rangle
=\frac14\sum_{i,j}w_{ij}(1-s_i s_j)
=\sum_{\substack{\{i,j\}\subseteq V\\s_i\ne s_j}}w_{ij}.
\tag{5.3}
$$

The last sum is over unordered pairs. Each crossing edge contributes twice to the preceding ordered-pair sum, with $1-s_i s_j=2$ each time. A diagonal weight makes no contribution. Thus dropping the sign-vector restriction and retaining $X\succeq0$ and $X_{ii}=1$ gives the Goemans–Williamson relaxation [14]. Corollary 5.1 proves

$$
\max_{\substack{X\succeq0\\X_{ii}=1}}
\left\langle\frac14 L_W,X\right\rangle
=
\min_{\operatorname{diag}(y)-L_W/4\succeq0}\sum_i y_i,
\tag{5.4}
$$

and the two optimizers exist. The Lean theorem holds for arbitrary symmetric real $W$; nonnegative edge weights are used here for the usual Max-Cut interpretation. We do not formalize randomized rounding or its approximation ratio in this note.

For example, take the triangle with unit edge weights. Here $L_W=3I-J$, and

$$
X=\frac32 I-\frac12J,\qquad y_i=\frac34\quad(i\in V)
$$

give a feasible primal and dual pair. The eigenvalues of $X$ are $0,3/2,3/2$, its diagonal is one, and the dual slack is $J/4\succeq0$. Since $\langle J,X\rangle=0$, the primal value is $(3/4)\operatorname{tr}X=9/4=\sum_i y_i$. The relaxation has value $9/4$, whereas the largest cut has weight two. This example illustrates the use of a matching pair of certificates without requiring a rounding algorithm.

The two graph programs use different equality maps, but the same matrix Slater theorem. Table 1 summarizes the hypotheses and the form of the resulting dual slack.

| Program | Strictly feasible matrix | Equality rows | Dual slack |
|---|---|---|---|
| Theta, arbitrary symmetric objective $C$ | $I/n$ | Trace and all ordered edge coordinates | $tI-C+Y$ |
| Elliptope, arbitrary symmetric objective $C$ | $I$ | Diagonal coordinates | $\operatorname{diag}(y)-C$ |
| Weighted Max-Cut relaxation | $I$ | Diagonal coordinates | $\operatorname{diag}(y)-L_W/4$ |

*Table 1. The same attained matrix duality theorem applied to the trace-one and unit-diagonal sections.*

## 6. Quantitative perturbation bounds

The neighborhood used to prove dual attainment also gives information about the size of the dual variables. This is a familiar role of the multipliers in perturbation and sensitivity analysis [2, Section 5.6]. Here we derive a bound directly from a coordinate box, then compute the largest admissible radius of the particular graph perturbation we use.

### 6.1. A box bounds the multipliers

**Theorem 6.1 (multiplier bound).** Let $A:M\to\mathbb R^{I_0}$ and $c:M\to\mathbb R$ be linear, with $I_0$ finite, and let $K\subseteq M$. Suppose $\delta>0$ and that for every $u$ with $|u_i|\le\delta$ there is an $X\in K$ with

$$
A(X)=b+u,\qquad c(X)\ge L.
\tag{6.1}
$$

If a vector $y$ satisfies $c(X)\le\sum_i y_i A(X)_i$ for all $X\in K$ and $\sum_i y_i b_i=p$, then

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

Rohn [4] characterizes positive semidefiniteness of all symmetric matrices in an interval with symmetric midpoint $M_0$ and symmetric entrywise nonnegative radius $W$. His criterion is that $v^TM_0v-|v|^TW|v|\ge0$ for every real vector $v$, where the absolute value is taken coordinatewise; see also Theorem 1 of the author version of [12]. At the scalar center $M_0=c_0 I$ this reduces to one matrix.

**Theorem 6.2 (scalar-center interval criterion).** Let $W=W^T$ have nonnegative entries and $c_0\in\mathbb R$. The following conditions are equivalent:

$$
\begin{aligned}
&c_0I+Z\succeq0\quad\text{for all }Z=Z^T
                      \text{ with }|Z_{ij}|\le W_{ij},\\
&c_0I-W\succeq0.
\end{aligned}
\tag{6.3}
$$

**Proof.** Necessity follows by taking $Z=-W$. For sufficiency, given $v$, put $a_i=|v_i|$. Then $Z_{ij}v_iv_j\ge-W_{ij}a_i a_j$. Since $v^Tv=a^Ta$, summation yields

$$
v^T(c_0I+Z)v\ge c_0\sum_i a_i^2-\sum_{i,j}W_{ij}a_i a_j
=a^T(c_0I-W)a\ge0.
$$

The matrix $c_0I+Z$ is symmetric, proving the assertion. $\square$

The same proof works with any diagonal center in place of $c_0I$; we use the scalar form formalized in Lean.

For a nonnegative symmetric matrix $A_0$, write $\rho(A_0)=\max_i|\lambda_i(A_0)|$ for its spectral radius. For $d\ge0$, the spectral theorem says that $c_0 I-dA_0\succeq0$ if and only if $d\lambda_i(A_0)\le c_0$ for each $i$. If the matrix is positive semidefinite, Theorem 6.2 with $W=dA_0$ permits the perturbation $Z=dA_0$ as well. Thus $c_0I+dA_0\succeq0$, which implies $-d\lambda_i(A_0)\le c_0$. Taking both inequalities over all eigenvalues gives $d\rho(A_0)\le c_0$. Conversely, this bound implies $d\lambda_i(A_0)\le c_0$ for all $i$, giving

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

The smaller radius $1/n^2$ is sufficient for a direct proof of graph duality without any spectral theory, by (3.1). In fact, our original graph-specific formalization separates the hypograph of trace-one positive semidefinite matrices with edge entries $(u_{ij}+u_{ji})/2$, shifting the objective by a common lower bound on the compact trace-one slice. The argument of Lemma 2.1 gives $\ell(u)+\beta(\langle C,X\rangle-L)\le\beta(p_C(G)-L)$, with $\beta>0$, for every such witness $X$. Set $B_{ij}=\ell(E^{ij})$ on the edges and zero off them. For a symmetric trace-one positive semidefinite $X$, take $u$ equal to $X$ on the edges and zero elsewhere; then $\ell(u)=\langle B,X\rangle$. Consequently

$$
\langle C,X\rangle+\frac{\langle B,X\rangle}{\beta}\le p_C(G).
$$

The symmetric edge-supported correction $Y=-(B+B^T)/(2\beta)$ gives $\langle p_C(G)I-C+Y,X\rangle\ge0$ for every trace-one positive semidefinite $X$. Testing normalized rank-one matrices proves the desired dual feasibility. The general Slater proof in Section 4 now recovers the same conclusion from the equality map (4.3).

### 6.4. An entrywise norm bound for theta certificates

Let $C$ be symmetric and suppose $S=tI-C+Y\succeq0$ with $Y$ supported on $E_G$. In particular, $Y$ is symmetric. Fix a real $L$ such that $\langle C,X\rangle\ge L$ for every trace-one positive semidefinite $X$; such a lower bound exists by compactness. Let $\delta>0$ satisfy $\delta\rho(A_G)\le1/n$.

**Theorem 6.4 (edge correction bound).** Every such dual certificate satisfies

$$
\|Y\|_1:=\sum_{i,j}|Y_{ij}|\le\frac{t-L}{\delta}.
\tag{6.8}
$$

Here the norm is the sum over ordered entries, not the induced matrix norm.

**Proof.** Take $u_{ij}=-\delta$ when $Y_{ij}\ge0$ and $u_{ij}=\delta$ otherwise. The array is symmetric and satisfies the box constraints. By (6.6), $X=I/n+S_G(u)\succeq0$, with trace one. For an edge $ij$, the diagonal part vanishes and $X_{ij}=u_{ij}$, so $Y_{ij}X_{ij}=-\delta|Y_{ij}|$. For a nonedge the same identity holds because $Y_{ij}=0$. Summing gives $\langle Y,X\rangle=-\delta\|Y\|_1$.

Applying the Schur product argument to the two positive semidefinite matrices $S$ and $X$ now yields

$$
0\le\langle S,X\rangle
=t-\langle C,X\rangle-\delta\|Y\|_1
\le t-L-\delta\|Y\|_1.
$$

Since $\delta>0$, (6.8) follows. $\square$

**Corollary 6.5 (spectral bound for theta).** For a graph with at least one edge there is an attained dual certificate

$$
\vartheta(G)I-J+Y\succeq0,\qquad
Y_{ij}=0\quad(ij\notin E_G),\qquad
\|Y\|_1\le n\rho(A_G)\vartheta(G).
\tag{6.9}
$$

**Proof.** Corollary 4.1 supplies an attained certificate at $t=\vartheta(G)$. For every $X\succeq0$, $\langle J,X\rangle=\boldsymbol 1^TX\boldsymbol 1\ge0$, so we can take $L=0$. Apply Theorem 6.4 with the largest radius $\delta_G$ from (6.7). This gives (6.9); the proof in fact bounds every optimal edge-supported correction. On an edgeless graph the correction is zero. $\square$

Although the radius in Corollary 6.3 is sharp for this lift, we do not assert that the resulting estimate on the multiplier norm is itself optimal. Its usefulness is that it gives a finite bound from graph data and the objective value alone.

## 7. Reuse of the formal proof

The conic argument uses the standard geometric separation theorem in mathlib. Its local-lift form needs an attained primal optimum and an explicit feasible neighborhood of the right-hand side; the compact Slater form produces both from a strictly feasible point. The linear-algebraic passage to the range removes the independence requirement on the equality rows. The matrix specialization adds only the interior argument and the test of the dual slack on rank-one matrices.

The same declaration for matrix Slater is invoked by the formalizations of Corollaries 4.1 and 5.1. Their separate work is to establish the compactness and feasibility hypotheses and to identify the adjoint sum of their particular equality rows. For the theta program, the resulting certificate can also be bounded by the interval-matrix argument in Section 6. The proofs use mathlib rather than the external libraries discussed in the introduction.

The motivation for this organization is to make the components available for other graph programs with linear equality constraints and a strictly feasible matrix. Additional inequality constraints, such as entrywise nonnegativity in variants of theta, require their own cone or feasibility arguments. We leave those applications, tensor-product identities for theta, and the verification of numerical SDP certificates to future work.

## Appendix A. Formal verification in Lean

The source [10] is written in Lean 4.36.0 [5] with [mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The supporting-point separation theorem used in Lemma 2.1 is in [`Mathlib/Analysis/LocallyConvex/Separation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192).

Theorem 2.2 is `attained_conic_dual_of_local_lift`, and Theorem 2.3 is `attained_conic_dual`. The latter restricts the equality map to its range and extends a linear functional to the original codomain. Theorem 1.1 is `attained_matrix_slater`, which works in the submodule of real symmetric matrices, with a positive definite feasible point and a compact feasible section. Corollaries 4.1 and 5.1 are `graph_dual_via_slater` and `elliptope_attained_dual`; the specialized Laplacian objective is checked in `maxCut_sdp_attained`. The formal statement of Theorem 6.4 uses the equivalent matrix condition in (6.6); `edge_box_sharp_radius` and `exists_theta_dual_spectral_bound` express the radius and the bound entirely in terms of the graph spectral radius. The triangle computation in Section 5 and the elementary extension of (6.3) to arbitrary diagonal centers are explanatory observations rather than separate Lean declarations.

Every declaration in Table A.1 belongs to the namespace `ThetaSDP`; the fully qualified name of the original theta certificate distinguishes it from the declaration in Mu's library. In the last column $\mathcal A_0$ denotes the exact output of `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The table contains all forty-five declarations checked by `ThetaSDP/Audit.lean`.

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

*Table A.1. Declarations and their axiom dependencies.*

To reproduce the verification with the toolchain pinned in `lean-toolchain`, run the following commands:

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git
cd lovasz-theta
git checkout 85b0293af886f92526d6a1ad1b881678538b447c
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The full build and all forty-five axiom queries completed successfully in the [public verification run](https://github.com/jtraverso/lovasz-theta/actions/runs/48062293623). The formalization of Lovász's orthonormal bound and the capacity of the pentagon [9] is available at an earlier revision of the same repository.

The strict vector coloring application of Section 4 was also used in the generalized Mycielski package at [revision f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9), which imports the earlier theta specialization at [revision a5cacd7](https://github.com/jtraverso/lovasz-theta/tree/a5cacd79836e585003ecd54e814c4436cb5282cf). Its [verification run](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942) checked seventy-six declarations and passed Palomar's preliminary verification of the independently stated order and equality theorems. The expanded conic and matrix results in the present note are checked by the Lean build at [10].

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, the Lean formalization, and the preparation and revision of this manuscript. Claude Opus 5.5 (Anthropic) assisted with checking the mathematical results and reviewing earlier versions of this manuscript. Lean and mathlib were used to verify the results listed in Appendix A. The author remains responsible for the mathematical arguments, references, code, and presentation. No AI system is listed as an author.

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

10. J. P. Traverso Gianini. *ThetaSDP*. Lean library, 2026. [Source revision 85b0293af886f92526d6a1ad1b881678538b447c](https://github.com/jtraverso/lovasz-theta/tree/85b0293af886f92526d6a1ad1b881678538b447c).

11. A. Ben-Tal and A. Nemirovski. *Lectures on Modern Convex Optimization: Analysis, Algorithms, and Engineering Applications*. MPS-SIAM Series on Optimization, SIAM, 2001. [DOI](https://doi.org/10.1137/1.9780898718829).

12. M. Hladík. Positive semidefiniteness and positive definiteness of a linear parametric interval matrix. In M. Ceberio and V. Kreinovich (eds.), *Constraint Programming and Decision Making: Theory and Applications*, Studies in Systems, Decision and Control, vol. 100, Springer, Cham, 2018, 77–88. [DOI](https://doi.org/10.1007/978-3-319-61753-4_11) · [Author version](https://arxiv.org/abs/1704.05782).

13. D. R. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45**(2) (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Author version](https://arxiv.org/abs/cs/9812008).

14. M. X. Goemans and D. P. Williamson. Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming. *Journal of the ACM* **42**(6) (1995), 1115–1145. [DOI](https://doi.org/10.1145/227683.227684) · [Author version](https://www-math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf).

15. Qatlib project. Semidefinite duality and diamond norm optimization. Lean library documentation, module `Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality`, especially `Program.primalSlater_dual_attained`. [Documentation](https://quantum-atlas-ai.github.io/qatlib/docs/Qatlib/Concepts/SdpDuality/StrongDuality/SdpDuality.html) (accessed December 8, 2026).

16. S. Chen. Conic strong duality under generalized Slater. Prove2Me, August 13, 2026, declaration `ConvexOptimization.conic_slater_strong_duality`. [Formalization](https://prove2.me/theorems/78641e60-4f5b-4ab6-bcc6-786f0c71b904).
