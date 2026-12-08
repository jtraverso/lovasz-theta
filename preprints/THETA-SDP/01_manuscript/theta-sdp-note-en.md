# Attained semidefinite duality in Lean, with applications to graph optimization

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research note · Draft 0.7 · December 8, 2026**  
**Reserved DOI:** [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117)  
**Repository:** https://github.com/jtraverso/lovasz-theta

## Abstract

We formalize attained conic duality in Lean under Slater's condition and a finite primal supremum, without assuming primal attainment or compactness. Only the equality-coordinate space needs to be finite-dimensional; restricting the equality map to its range also allows redundant constraints. The proof separates a hypograph of feasible perturbations at the supremum, and a local lift forces a positive objective coefficient. Its matrix specialization gives the attained duals of the Lovász theta program and the Max-Cut relaxation. We then determine how much trace must be reserved before a perturbation is known. For a symmetric nonnegative entrywise envelope, the optimal diagonal budget is the sum of its entries. On a graph with $m>0$ edges this gives a uniform radius $1/(2m)$ if nonedge entries remain zero; on a star, free completion of the nonedge entries permits radius $1/(2\sqrt m)$ with the entire diagonal fixed in advance. Independent neighborhoods and fractional vertex covers also give bounds on the entrywise norm of optimal theta certificates. These results are verified in Lean.

**2020 Mathematics Subject Classification.** Primary 90C22, 68V20. Secondary 90C25, 05C50, 15B48, 65G40.

**Keywords.** Conic duality, Slater's condition, semidefinite programming, Lovász theta number, Max-Cut, interval matrices, Lean.

## 1. Introduction

Lovász [1, Theorem 4] expresses the theta number of a graph as the maximum of the sum of the entries of a positive semidefinite matrix with trace one and zeros on the edges. Its dual replaces the edge constraints by free coefficients, and the dual minimum is attained by [1, Theorem 3]. Lovász's proof of Theorem 4 uses separation in a space whose coordinates are edge products and an objective value, all obtained from rank-one matrices. The same semidefinite program appears in [3, Section 18.3.3 (Section 3.3 in the author version)].

We needed a formal proof of the attained certificate while studying the theta number of generalized Mycielski graphs [8], where the certificate supplies an optimal strict vector coloring. Jinshan Mu's library [7] uses geometric Hahn–Banach separation and rank-one tests in `approx_dual` to construct a certificate for each $t>\vartheta(G)$, and then takes a convergent subsequence of the corresponding matrices in `exists_dual_certificate`. We instead separate at the optimum, using a neighborhood of feasible perturbations to ensure that the coefficient of the objective is positive.

There is nothing specific to graphs about this last step. The trace-one program has the strictly feasible matrix $I/n$, and the Max-Cut relaxation has the strictly feasible matrix $I$. In either case, small perturbations of the equality constraints can be realized while keeping the objective bounded below. This is the usual geometric argument behind Slater's condition [2, Sections 5.2.3, 5.3.2, and 5.9.1; 11, Section 2.4]. We first isolate that argument in a conic form and then derive the matrix theorem used in both applications.

All matrices below are real. For a finite nonempty index set $V$ of cardinality $n$, let $\mathbb S^V$ denote the space of symmetric matrices indexed by $V$. We use the pairing $\langle C,X\rangle=\sum_{i,j\in V}C_{ij}X_{ij}$, which agrees with $\operatorname{tr}(CX)$ on symmetric matrices. The notation $X\succeq0$ includes symmetry and means $v^TXv\ge0$ for all $v$; $X\succ0$ requires strict inequality for every nonzero $v$.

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

Section 2 proves the conic result, Section 3 passes to symmetric matrices, and Sections 4 and 5 apply the same theorem to the theta program and Max-Cut. Section 6 uses Rohn's interval criterion [4] to study feasible perturbations and bound the dual coefficients. Section 7 optimizes the trace budget, distinguishing fixed diagonal perturbations from completions in which some entries are free. Section 8 improves the norm estimates using the neighborhoods of the graph. Appendix A identifies the Lean declarations.

## 2. Separation at the primal supremum

Let $M$ and $F$ be real vector spaces, with $F$ normed, and let $K\subseteq M$ be convex and closed under multiplication by nonnegative scalars. Let $T:M\to F$ and $c:M\to\mathbb R$ be linear. For a right-hand side $b\in F$, suppose the feasible section is nonempty and

$$
p=\sup\{c(X):X\in K,\ T(X)=b\}
\tag{2.1}
$$

is finite. Thus for every $e>0$ a feasible $X$ has $c(X)>p-e$, and every feasible objective value is at most $p$. The cone contains zero, since it is nonempty and is closed under scaling by zero.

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

$
|X_{ij}|^2\le X_{ii}X_{jj},\qquad
|X_{ij}|\le\sqrt{X_{ii}X_{jj}}\le\frac{X_{ii}+X_{jj}}2.
\tag{3.5}
$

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

and the two optimizers exist. The Lean theorem holds for arbitrary symmetric real $W$; nonnegative edge weights are used here for the usual Max-Cut interpretation. We do not formalize randomized rounding or its approximation ratio in this note.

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

$
|Y_{ij}|\le |C_{ij}|+\sqrt{(t-C_{ii})(t-C_{jj})}.
\tag{6.9a}
$

Both diagonal slack entries are nonnegative, so the arithmetic–geometric mean inequality compares this bound directly with (6.9).

For the global bound, test the hypothesis on $X=vv^T/(v^Tv)$ for every nonzero $v$. It gives $v^T(C-LI)v\ge0$, so $C-LI\succeq0$. Adding this matrix to the dual slack gives

$$
S+(C-LI)=(t-L)I+Y\succeq0.
$$

The diagonal of this matrix is constant, equal to $t-L$, and its entries on edges equal those of $Y$. In particular, $t-L\ge0$. Applying (3.4) again yields $|Y_{ij}|\le t-L$ on each edge. The entries off the edges vanish, and each of the $m$ edges contributes two ordered entries, proving (6.10). $\square$

**Proposition 6.6 (comparison with the spectral estimate).** Every finite nonempty graph satisfies

$$
2m\le n\rho(A_G),
\tag{6.11}
$$

with equality if and only if the graph is regular. Consequently, when $L$ is a global lower bound, the estimate (6.10) is no worse than the estimate (6.8) at the largest radius (6.7).

**Proof.** By (6.4), $P=\rho(A_G)I-A_G\succeq0$. Evaluating its quadratic form on the vector of ones gives

$$
0\le\boldsymbol 1^TP\boldsymbol 1
=n\rho(A_G)-\sum_{i,j}(A_G)_{ij}
=n\rho(A_G)-2m.
$$

If equality holds, a Gram factorization $P=R^TR$ gives $R\boldsymbol 1=0$, and hence $P\boldsymbol 1=0$. Therefore $A_G\boldsymbol 1=\rho(A_G)\boldsymbol 1$, which says that every vertex has the same degree. Conversely, if the common degree is $d$, then $2m=nd$ and the maximum-degree bound in Section 6.3 gives $\rho(A_G)\le d$. Equation (6.11) gives the reverse inequality. This proves the characterization.

For a graph with an edge, substitute $\delta=\delta_G$ in (6.8) to obtain $n\rho(A_G)(t-L)$. Since $t-L\ge0$, (6.11) gives the comparison. If the graph is edgeless, $Y=0$. $\square$

**Corollary 6.7 (theta certificate bound).** Every finite nonempty graph has an attained dual certificate, and every such certificate satisfies

$$
\vartheta(G)I-J+Y\succeq0,\qquad
Y_{ij}=0\quad(ij\notin E_G),\qquad
\|Y\|_1\le2m\vartheta(G).
\tag{6.12}
$$

**Proof.** Corollary 4.1 supplies an attained certificate for $C=J$ at $t=\vartheta(G)$. For every $X\succeq0$, $\langle J,X\rangle=\boldsymbol 1^TX\boldsymbol 1\ge0$, so (6.10) applies with $L=0$. Alternatively, (6.9) gives $|Y_{ij}|\le1+\vartheta(G)-1=\vartheta(G)$ on the edges. Summing gives the same result for every optimal correction. $\square$

For the usual theta objective, the elementary estimate is thus at least as strong as $n\rho(A_G)\vartheta(G)$, and is strictly stronger for nonregular graphs, since $\vartheta(G)\ge1$ by a feasible single-vertex diagonal matrix. For example, the star $K_{1,3}$ gives factors $6$ and $4\sqrt3$, respectively. The radius (6.7) is still sharp for the specified lift; that does not make the resulting bound on the correction optimal.

The distinction between local and global lower bounds matters for other objectives. For example, on the complete graph with $n\ge2$ and $C=\operatorname{diag}(1,0,\ldots,0)$, the primal value is one and the best global lower bound is zero. Throughout the perturbation box the diagonal is $1/n$, so the local lower bound is $1/n$. At $\delta_G=1/[n(n-1)]$ the local estimate is $(n-1)^2$, compared with the global uniform bound $n(n-1)$. This example illustrates the benefit of using a lower bound only on the family of witnesses. It does not assert that the local estimate improves all estimates using the individual diagonal entries of the dual slack.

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

The optimized radius is at least the scalar-center radius (6.7), by (6.11). A uniform reserve $r_i=\varepsilon/n$, with $0\le\varepsilon<1$, changes the sharp radius in this family to $(1-\varepsilon)/(2m)$. For an edgeless graph the box has no effect and every nonnegative radius is allowed.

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

For comparison, the adjacency matrix of a star has nonzero eigenvalues $\sqrt m$ and $-\sqrt m$: on vectors constant on the leaves its action is represented by the two-dimensional map $(x,y)\mapsto(my,x)$, and it vanishes on leaf vectors of sum zero. Thus $\rho(A_G)=\sqrt m$. The scalar-center radius is $1/[(m+1)\sqrt m]$ and the zero-nonedge diagonal radius is $1/(2m)$. Table 2 compares the exact values. The last column is a gain in the admissible radius, not a change to the duality theorem.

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

The zero-nonedge budget is additive over the entries of the envelope. With free completion on a star, the squared requests share a single central coordinate and the cost is instead proportional to their Euclidean norm. This suggests combining compatible local completions, with reserves fixed before the residual, on graphs with more complicated supports. In such an extension the local matrices must not change each other's prescribed coordinates. We do not assert an optimal completion radius for arbitrary graphs.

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

For a star with $m$ leaves, put $u_i=1$ at the center and zero elsewhere. The factor multiplying $\vartheta(G)$ in (8.4) is $2\sqrt m$, whereas the edge-count factor is $2m$. This gives a factor $\sqrt m$ between the two certified upper bounds, without asserting that either is the exact maximum norm of all dual corrections. For a regular triangle-free graph the choice $u_i=1/2$ instead gives the factor $n\sqrt d$. These are examples of bounds on actual certificates rather than numerical approximations to the theta number.

## 9. Reuse of the formal proof

The local-lift theorem separates the analytic part of the argument from the particular equality rows. The conic Slater theorem chooses the local lift in a finite-dimensional range, and the matrix theorem adds the positive definite neighborhood argument and the rank-one test. The original compact primal-attainment versions remain available and give the two graph applications. Their distinct work consists of verifying the feasible sections and identifying the matrix adjoint.

The quantitative results make a different separation. A local box supplies a multiplier bound; a global lower objective bound permits an elementary PSD estimate; and a fixed trace reserve or an independent neighborhood can be used more efficiently when the graph supplies the appropriate structure. The exact diagonal budget, star completion, and fractional cover estimates illustrate these different mechanisms. The LP experiments in the reproducibility directory use feasible covers as certificates, not as assumptions about universal optimization results. All the general inequalities are established by the accompanying Lean proofs.

Additional inequality constraints, such as the entrywise nonnegativity conditions in variants of theta, require their own feasibility arguments. Compositional bounds for general completion supports, tensor-product identities for theta, and the verification of numerical SDP certificates are directions for further work.

## Appendix A. Formal verification in Lean

The source [10] is written in Lean 4.36.0 [5] with [mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The supporting-point separation theorem used in Lemma 2.1 is in [`Mathlib/Analysis/LocallyConvex/Separation.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192).

Theorem 2.2 is `attained_conic_dual_of_local_lift_sup`, with the supporting argument in `conic_exists_support_sup`. Theorem 2.3 is `conic_slater_dual_bddAbove`; its proof uses `conic_slater_local_lift` and `conic_slater_dual_sup`. The earlier attained versions remain available as specializations. Theorem 1.1 is `attained_matrix_slater_bddAbove`, while `attained_matrix_slater` also gives primal attainment under compactness. Corollaries 4.1 and 5.1 use this compact version in `graph_dual_via_slater` and `elliptope_attained_dual`, respectively. The specialized Laplacian objective is `maxCut_sdp_attained`.

The interval theorem (6.3) is `robust_diagonal_center_psd_iff`, with `robust_diagonal_psd_iff` its scalar specialization. Theorem 6.4 is `edge_dual_l1_bound_local`; Proposition 6.5 is represented by the entrywise, geometric-mean, and global elementary estimates in Table A.1. The mean-degree comparison and its equality-implies-regular direction are `twice_edges_le_card_spectralRadius` and `regular_of_twice_edges_eq_card_spectralRadius`. The converse follows from the maximum-degree argument in Section 6.3. Corollary 6.7 corresponds to `theta_dual_l1_edge_count` and `exists_theta_dual_edge_count_bound`.

For Theorem 7.1, `weighted_diagonal_box_budget_iff` and `diagonal_box_reserve_budget_iff` give the exact trace conditions, `weighted_laplacian_psd` gives the witness, and `diagonal_center_eq_rows_of_full_budget` gives uniqueness after subtracting the reserve. Corollary 7.2 is `graph_adaptive_box_iff` and `graph_adaptive_sharp_radius`. Theorem 7.3 is `star_fixed_diagonal_box_completion_iff`, with `star_completion_fixed_diagonal` providing its completion. The free-diagonal versions are `star_row_completion_iff` and `star_box_completion_iff`. The uniform squared radius condition is `uniform_star_completion_iff`; (7.9) is its positive square-root form. Lemma 8.1 and Corollary 8.3 are `sparse_psd_row_sq_le`, `sparse_psd_row_l1_le`, and `theta_dual_l1_fractional_cover`, with `supported_symm_l1_le_fractional_cover` checking the general cover inequality.

The nonattainment and triangle examples in Sections 3 and 5, the regularity converse, the numerical tables, and the stated algebraic consequences of the reserve and completion criteria are explanatory mathematics rather than additional separately audited declarations. The connection to refined absorption is conceptual.

The library also retains the original graph-specific separation proof. It uses the box of radius $1/n^2$ and the compact trace-one slice to shift the objective by a common lower bound. Applying Lemma 2.1 to the hypograph of attainable symmetric edge averages yields $\ell(u)+\beta(\langle C,X\rangle-L)\le\beta(p_C(G)-L)$ with $\beta>0$. If $H_{ij}=\ell(E^{ij})$ on edges and is zero otherwise, taking $u_{ij}=X_{ij}$ on edges and zero elsewhere gives $\langle C,X\rangle+\langle H,X\rangle/\beta\le p_C(G)$ for every trace-one positive semidefinite $X$. The correction $Y=-(H+H^T)/(2\beta)$ is supported on edges, and the normalized rank-one test proves its dual feasibility. The declarations `exists_weighted_edge_support` and `exists_matrix_dual_certificate` check this argument. Corollary 4.1 now gives a separate route through the abstract Slater theorem.

Every declaration in Table A.1 belongs to the namespace `ThetaSDP`; the fully qualified name of the original theta certificate distinguishes it from the declaration in Mu's library. In the last column $\mathcal A_0$ denotes the exact output of `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The table contains all eighty-seven declarations checked by `ThetaSDP/Audit.lean`.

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
| Earlier spectral theta certificate bound | `exists_theta_dual_spectral_bound` | $\mathcal A_0$ |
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

*Table A.1. Declarations and their axiom dependencies.*

To reproduce the verification with the toolchain pinned in `lean-toolchain`, run the following commands:

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git
cd lovasz-theta
git checkout dc77814a68f5f826a846863b1aa7575efb98370b
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The full build and all eighty-seven axiom queries completed successfully in the [public verification run](https://github.com/jtraverso/lovasz-theta/actions/runs/48074737559). The formalization of Lovász's orthonormal bound and the capacity of the pentagon [9] is available at an earlier revision of the same repository.

The strict vector coloring application of Section 4 was also used in the generalized Mycielski package at [revision f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9), which imports the earlier theta specialization at [revision a5cacd7](https://github.com/jtraverso/lovasz-theta/tree/a5cacd79836e585003ecd54e814c4436cb5282cf). Its [verification run](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942) checked seventy-six declarations and passed Palomar's preliminary verification of the independently stated order and equality theorems. The expanded conic and matrix results in the present note are checked by the Lean build at [10].

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, the Lean formalization, and the preparation of the manuscript, while Claude Opus 5.5 (Anthropic) helped check the mathematical results and review earlier drafts. Lean and mathlib were used to verify the results listed in Appendix A. SciPy/HiGHS was used to explore diagonal budgets and fractional vertex covers; finite numerical and rational checks informed the choice of estimates, while the universal statements were proved mathematically and in Lean. The author remains responsible for the mathematical arguments, references, code, and presentation. No AI system is listed as an author.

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

10. J. P. Traverso Gianini. *ThetaSDP*. Lean library, 2026. [Source revision dc77814a68f5f826a846863b1aa7575efb98370b](https://github.com/jtraverso/lovasz-theta/tree/dc77814a68f5f826a846863b1aa7575efb98370b).

11. A. Ben-Tal and A. Nemirovski. *Lectures on Modern Convex Optimization: Analysis, Algorithms, and Engineering Applications*. MPS-SIAM Series on Optimization, SIAM, 2001. [DOI](https://doi.org/10.1137/1.9780898718829).

12. M. Hladík. Positive semidefiniteness and positive definiteness of a linear parametric interval matrix. In M. Ceberio and V. Kreinovich (eds.), *Constraint Programming and Decision Making: Theory and Applications*, Studies in Systems, Decision and Control, vol. 100, Springer, Cham, 2018, 77–88. [DOI](https://doi.org/10.1007/978-3-319-61753-4_11) · [Author version](https://arxiv.org/abs/1704.05782).

13. D. R. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45**(2) (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Author version](https://arxiv.org/abs/cs/9812008).

14. M. X. Goemans and D. P. Williamson. Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming. *Journal of the ACM* **42**(6) (1995), 1115–1145. [DOI](https://doi.org/10.1145/227683.227684) · [Author version](https://www-math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf).

15. Qatlib project. Semidefinite duality and diamond norm optimization. Lean library documentation, module `Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality`, especially `Program.primalSlater_dual_attained`. [Documentation](https://quantum-atlas-ai.github.io/qatlib/docs/Qatlib/Concepts/SdpDuality/StrongDuality/SdpDuality.html) (accessed December 8, 2026).

16. S. Chen. Conic strong duality under generalized Slater. Prove2Me, August 13, 2026, declaration `ConvexOptimization.conic_slater_strong_duality`. [Formalization](https://prove2.me/theorems/78641e60-4f5b-4ab6-bcc6-786f0c71b904).

17. L. Postle. Refined absorption: a new proof of the Existence Conjecture and its applications to extremal and probabilistic design theory. In *Proceedings of the International Congress of Mathematicians 2026*, vol. 6, 212–231, 2026. [DOI](https://doi.org/10.1137/25M1805977).

18. J. P. Traverso Gianini. *Triangle decompositions III: Physical typed absorption and prescribed statistics*. Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.23867836) · [Manuscript](https://aixiv.online/abs/2611.00018) · [Source archive](https://github.com/jtraverso/nash-williams-triangle-decompositions-release/releases/tag/paper-iii-preprint-1.0).

19. R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz. Positive definite completions of partial Hermitian matrices. *Linear Algebra and its Applications* **58** (1984), 109–124. [DOI](https://doi.org/10.1016/0024-3795(84)90207-6).
