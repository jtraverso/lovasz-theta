# Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper II · Preprint 1.0 · December 8, 2026**  
**DOI:** [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172)  
**Repository:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## Abstract

Let $G$ be a finite simple graph and let $Y$ range over real symmetric matrices supported on its edges, with $I+Y$ positive semidefinite (PSD). The convex hull of the vectors of squared edge entries is the matching polytope of $G$ if and only if $G$ is triangle-free. A spectral moment inequality explains the odd-set constraints. For real numbers $\lambda_i\ge-1$ with vanishing first and third moments, the sum of their squares is at most twice the smaller of the positive and negative multiplicities, with equality precisely when every $\lambda_i$ belongs to $\{-1,0,1\}$. Applied to principal submatrices, this inequality gives all the odd-set constraints in Edmonds' description and characterizes the spectra of their saturated realizations. The degree constraints follow from Bessel's inequality for the Gram vectors at the neighbors of each vertex. Matching adjacency matrices attain all linear objectives in the squared edge entries. The convex-hull identity extends to absolute powers $r\ge2$ on triangle-free graphs. For $0<r<2$ it holds exactly on graphs of maximum degree at most one. The squared image itself equals the matching polytope exactly on disjoint unions of stars.

**2020 Mathematics Subject Classification.** Primary 05C70, 90C22. Secondary 05C50, 15A42, 15B48, 52B12, 68V20.

**Keywords.** Matching polytope, sparse positive semidefinite matrices, spectral moments, inertia, odd-set inequalities, star forests, Lean.

## 1. Introduction and main theorem

Let $G=(V,E)$ be a finite simple graph of order $n=|V|$. Write $\mathbb S^V$ for the real symmetric matrices indexed by $V$, and let $X\succeq0$ mean that $X$ is positive semidefinite (PSD). Consider the normalized sparse correction set

$$
\mathcal C(G)=\{Y\in\mathbb S^V:I+Y\succeq0,\ 
Y_{ij}=0\text{ whenever }\{i,j\}\notin E\}.
\tag{1.1}
$$

The support condition includes the diagonal, and edge entries are allowed to vanish. For an unordered edge $e=\{i,j\}$, write $Y_e=Y_{ij}$, which is well defined by symmetry. For $r>0$, let

$$
\mathcal Q_r(G)=\{(|Y_e|^r)_{e\in E}:Y\in\mathcal C(G)\}.
\tag{1.2}
$$

For a matching $M$ of $G$, let $\chi^M$ be its incidence vector. The matching polytope $P_M(G)=\operatorname{conv}\{\chi^M:M\text{ a matching of }G\}$ is described by Edmonds' theorem [1] (see also Schrijver [2]): its points are the nonnegative vectors satisfying

$$
\sum_{e\ni v}x_e\le1\quad(v\in V),\qquad
\sum_{e\in E(S)}x_e\le\frac{|S|-1}{2}
\quad(S\subseteq V,\ |S|\text{ odd}),
\tag{1.3}
$$

where $E(S)$ consists of the edges with both endpoints in $S$.

**Theorem 1.1 (PSD squares and matchings).** For every finite simple graph $G$,

$$
\operatorname{conv}\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is triangle-free}.
\tag{1.4}
$$

The matrices $I+Y$ in (1.1) are exactly the Gram matrices of real unit vectors $(u_i)_{i\in V}$ with $u_i\perp u_j$ whenever $i$ and $j$ are distinct and nonadjacent. These are orthonormal representations in the convention of Lovász [9, Chapter 10, p. 151]. Thus $\mathcal Q_2(G)$ records the squared inner products $|\langle u_i,u_j\rangle|^2$ on the edges. On a triangle-free graph, every linear objective in these squared inner products attains its maximum at the incidence vector of a matching (Corollary 5.1).

Stephen and Tunçel [8, Theorem 5.1 and its proof, pp. 6–7] start from the nonnegativity and degree constraints for the complete graph $K_{2k+1}$, with $k\ge1$. After $k-1$ Lovász–Schrijver $N_+$ rounds, a feasible point still violates the odd-set inequality on all $2k+1$ vertices. The $k$th round gives the matching polytope, so this inequality has $N_+$-rank $k$. Here the odd-set inequality follows by applying a single spectral moment bound to the corresponding principal Gram block after subtracting the identity. The coordinate map from $Y$ to $(Y_e^2)_{e\in E}$ is nonlinear, so it is not an $N_+$ lifting of the matching relaxation.

Sparse Gram matrices of triangle-free graphs have also been studied through minimum semidefinite rank. Deaett [5] proves the lower bound of half the order in the absence of isolated vertices and investigates equality. Balla, Letzter, and Sudakov [6] place orthonormal representations in a broader extremal framework. For every triangle-free $G$, including graphs with isolated vertices, Lu, Wu, and Zhou [7, Corollary 5.1, p. 16] give $\min_{Y\in\mathcal C(G)}\operatorname{rank}(I+Y)=n-\nu(G)$, where $\nu(G)$ is the matching number. Their convention permits zeros on edges. The rank formula combines the Rosenfeld–Deaett bound with the Tutte–Berge formula.

The second principal result is the moment inequality in Lemma 2.1. Its proof uses no graph hypothesis and its equality case leads to a spectral description of saturated odd-set inequalities. Section 5 establishes the classifications by exponent and by convexity of the squared image. Section 6 relates the quadratic result to the adaptive completion budget in [3]. The results include empty and edgeless graphs, with the maximum degree of the empty graph taken to be zero.

The Lean formalization reuses Edmonds’ theorem [4] and proves Theorems 1.1 and 5.2, Theorem 5.3 in the equivalent form that every edge has an endpoint of degree at most one, Lemma 2.1 including equality, Proposition 3.1, and the entrywise estimate used in (6.1). The [formal companion](../05_formalization/companion-en.md) lists the [72 audited declarations](../04_integrity/axiom-audit-72.txt) and their axiom dependencies. The observation following Proposition 3.1, the equality criterion (6.2), and the budget calculations for complete bipartite graphs, forests, and $P_4$ are developed in the text.

## 2. An inertia-sensitive spectral moment inequality

**Lemma 2.1 (moment bound and equality).** Let $(\lambda_i)_{i=1}^n$ be a finite list of real numbers such that $\lambda_i\ge-1$, $\sum_i\lambda_i=0$, and $\sum_i\lambda_i^3=0$. Let $n_+$ and $n_-$ count its strictly positive and strictly negative terms. Then

$$
\sum_i\lambda_i^2\le2\min(n_+,n_-)
\le2\lfloor n/2\rfloor.
\tag{2.1}
$$

Equality in the first inequality holds if and only if $\lambda_i\in\{-1,0,1\}$ for every $i$.

**Proof.** For $x\ge-1$,

$$
2x^2\le4\mathbf1_{\{x>0\}}+3x^3-5x,
\tag{2.2}
$$

$$
2x^2\le4\mathbf1_{\{x<0\}}+x^3+x.
\tag{2.3}
$$

The table gives the difference between the right- and left-hand sides on each sign interval.

| Inequality | Domain | Difference |
|---|---|---|
| (2.2) | $x>0$ | $(x-1)^2(3x+4)$ |
| (2.2) | $-1\le x\le0$ | $(-x)(1+x)(5-3x)$ |
| (2.3) | $x\ge0$ | $x(x-1)^2$ |
| (2.3) | $-1\le x<0$ | $(1+x)(x^2-3x+4)$ |

Each expression is nonnegative on its domain. In the last row, $x^2-3x+4$ is strictly positive. Summing (2.2) and (2.3) separately and using the two vanishing moments gives

$$
2\sum_i\lambda_i^2\le4n_+,\qquad
2\sum_i\lambda_i^2\le4n_-.
$$

Since $n_++n_-\le n$, this proves (2.1).

If equality holds in the first inequality of (2.1), choose the summed inequality corresponding to the smaller multiplicity. Every summand of its nonnegative slack sum must vanish. The displayed factorizations show that the only possible values are $-1$, $0$, and $1$. Conversely, for a list with these values, the first moment gives $n_+=n_-$, and the sum of its squares is $n_++n_-$. This proves the equivalence. $\square$

The two polynomial inequalities hold on the entire half-line $[-1,\infty)$, so the lemma requires no upper bound on the $\lambda_i$. The parity bound is sharp for every $n$. Take $\lfloor n/2\rfloor$ copies of each of $-1$ and $1$, with one additional zero if $n$ is odd.

**Corollary 2.2 (matrix form).** If $A=A^T$, $I+A\succeq0$, and $\operatorname{tr}A=\operatorname{tr}(A^3)=0$, then

$$
\sum_{i,j} A_{ij}^2=\operatorname{tr}(A^2)
\le2\min(n_+(A),n_-(A))\le2\lfloor n/2\rfloor.
\tag{2.4}
$$

Equality in the inertia bound holds if and only if $A^3=A$.

**Proof.** Apply Lemma 2.1 to the eigenvalues of $A$. The identity $\operatorname{tr}(A^2)=\sum_{i,j} A_{ij}^2$ uses symmetry, and $A^3=A$ is equivalent, by orthogonal diagonalization, to every eigenvalue belonging to $\{-1,0,1\}$. $\square$

## 3. Degree and odd-set inequalities

Suppose $G$ is triangle-free and $Y\in\mathcal C(G)$. Put $x_e=Y_e^2$. These coordinates are nonnegative.

### 3.1. Degree inequalities

Fix $i\in V$, let $e_i$ be the $i$th coordinate vector, and put $u=Ye_i$. Triangle freedom and the support condition give

$$
Y_{ij}Y_{jk}Y_{ki}=0\qquad(i,j,k\in V).
\tag{3.1}
$$

In particular, $u^TYu=0$ and $e_i^Tu=0$. Testing $I+Y$ on $e_i-u$ yields

$$
0\le(e_i-u)^T(I+Y)(e_i-u)
=1-\sum_jY_{ij}^2.
\tag{3.2}
$$

In the Gram representation, the neighbors of $i$ form an orthonormal family because no two of them are adjacent. Bessel’s inequality for $u_i$ gives $\sum_{j\sim i}|\langle u_i,u_j\rangle|^2\le1$, precisely (3.2). This is also the normalized row bound of [3, Lemma 8.1].

### 3.2. Odd-set inequalities and equality

For $S\subseteq V$, the principal submatrix $Y[S]$ has zero diagonal and satisfies $I_S+Y[S]\succeq0$. By (3.1),

$$
\operatorname{tr}(Y[S]^3)=\sum_{i,j,k\in S}Y_{ij}Y_{jk}Y_{ki}=0.
$$

Corollary 2.2 therefore gives

$$
2\sum_{e\in E(S)}x_e
=\operatorname{tr}(Y[S]^2)\le2\lfloor |S|/2\rfloor.
\tag{3.3}
$$

For odd $|S|$ this is the blossom inequality in (1.3). For even $|S|$ it also follows by summing the degree inequalities. Edmonds' theorem now implies $\mathcal Q_2(G)\subseteq P_M(G)$, and hence $\operatorname{conv}\mathcal Q_2(G)\subseteq P_M(G)$.

**Proposition 3.1 (rigidity of a saturated odd set).** Let $S\subseteq V$ have odd cardinality. For $Y\in\mathcal C(G)$ on a triangle-free graph,

$$
\sum_{e\in E(S)}Y_e^2=\frac{|S|-1}{2}
$$

if and only if the spectrum of $Y[S]$ consists of $(|S|-1)/2$ copies of each of $-1$ and $1$, and a single zero. In particular, every saturated realization satisfies

$$
Y[S]^3=Y[S],\qquad
\operatorname{rank}(I_S+Y[S])=\frac{|S|+1}{2}.
\tag{3.4}
$$

**Proof.** Write $|S|=2k+1$. Saturation forces equality at both steps of (2.4), so every eigenvalue is $-1$, $0$, or $1$. The zero trace gives equal multiplicities of $-1$ and $1$. Since $\operatorname{tr}(Y[S]^2)=2k$, each multiplicity is $k$. The remaining eigenvalue is zero. The rank follows by adding one to every eigenvalue. Conversely, these multiplicities give $\operatorname{tr}(Y[S]^2)=2k$ and hence saturation. $\square$

Suppose $S$ is saturated and $|S|=2k+1$. The induced graph $G[S]$ is triangle-free, and $Y[S]$ is a feasible correction on it. By the inclusion just proved, the squared edge vector of $Y[S]$ belongs to $P_M(G[S])$. Its coordinates sum to $k$ by saturation. On a matching vector the coordinate sum is the size of the matching, so $k\le\nu(G[S])$. Since a matching on $2k+1$ vertices has at most $k$ edges, $\nu(G[S])=k$. Hence some matching covers all but one vertex of $S$.

The minimum rank also follows directly from the moment bound, in the spirit of Rosenfeld [10] and Deaett [5]. Put $h=|S|=2k+1$, and let $X=I_S+Z$ for any $Z\in\mathcal C(G[S])$. Equation (3.3) gives $\operatorname{tr}(X)=h$ and $\operatorname{tr}(X^2)\le 2h-1$. Applying Cauchy–Schwarz to the nonzero eigenvalues of $X$ gives

$$
h^2=(\operatorname{tr}X)^2\le\operatorname{rank}(X)\operatorname{tr}(X^2)\le(2h-1)\operatorname{rank}(X).
$$

Since $h^2/(2h-1)>h/2$, the integer $\operatorname{rank}(X)$ is at least $k+1$. Equation (3.4) shows that $I_S+Y[S]$ attains this minimum.

## 4. Reverse inclusion and the triangle obstruction

For a matching $M$, set $Y_e=1$ on $M$ and set all other entries of $Y$ to zero. After permuting the vertices, $I+Y$ is block diagonal, with blocks $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ on matched pairs and scalar blocks $1$ on unmatched vertices. Thus $Y\in\mathcal C(G)$ and its squared edge vector is $\chi^M$. It follows that $P_M(G)\subseteq\operatorname{conv}\mathcal Q_2(G)$ for every graph.

Conversely, if $G$ contains a triangle, take $Y_e=1$ on its three edges and zero elsewhere. The corresponding block of $I+Y$ is the all-ones matrix of order three. All remaining vertices carry identity blocks. The squared edge vector has incident mass two at each vertex of the triangle, in violation of (1.3). This proves the necessity of triangle freedom and completes the proof of Theorem 1.1. $\square$

## 5. Exact optimization, powers, and convexity

### 5.1. Weighted objectives

**Corollary 5.1 (exact quadratic optimization).** If $G$ is triangle-free and $w:E\to\mathbb R$ is arbitrary, then

$$
\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2
=\max_{M\text{ a matching}}\sum_{e\in M}w_e.
\tag{5.1}
$$

Both maxima are attained, and a maximizing matching supplies a maximizing PSD correction.

**Proof.** A linear objective has the same supremum on a set and its convex hull. By Theorem 1.1, its maximum over the convex hull is attained at a matching incidence vector. The matching adjacency construction in Section 4 realizes that vector in $\mathcal Q_2(G)$. $\square$

Taking all weights equal to one gives

$$
\max_{Y\in\mathcal C(G)}\operatorname{tr}(Y^2)=2\nu(G).
\tag{5.2}
$$

### 5.2. Classification for positive exponents

**Theorem 5.2 (all positive powers).** For every finite simple graph $G$ and real $r>0$,

$$
\operatorname{conv}\mathcal Q_r(G)=P_M(G)
\quad\Longleftrightarrow\quad
\begin{cases}
G\text{ is triangle-free},&r\ge2,\\
\Delta(G)\le1,&0<r<2.
\end{cases}
\tag{5.3}
$$

**Proof.** Every two-by-two principal submatrix of $I+Y$ on an edge is PSD, so $|Y_e|\le1$. For $r\ge2$,

$$
0\le |Y_e|^r\le Y_e^2.
$$

The inequalities (1.3) show that $P_M(G)$ is downward closed in the nonnegative orthant. Consequently Theorem 1.1 implies $\mathcal Q_r(G)\subseteq P_M(G)$ when $G$ is triangle-free. The matching adjacency matrices realize their incidence vectors for every $r>0$, giving the reverse convex-hull inclusion. On a graph containing a triangle, the witness in Section 4 has the same binary edge vector for every positive exponent, so equality fails.

Now let $0<r<2$. If a vertex has two distinct neighbors, set the two corresponding edge entries to $1/\sqrt2$ and all other edge entries to zero, including the edge between the two neighbors if it exists. The nonzero part of $Y$ is the adjacency correction of a two-leaf star with eigenvalues $-1,0,1$. Hence it is feasible, but the incident power mass at the center is

$$
2(1/\sqrt2)^r=2^{1-r/2}>1.
$$

The degree inequality fails. Finally, when $\Delta(G)\le1$, the graph is a union of disjoint edges and isolated vertices. On each edge the PSD block admits every absolute value in $[0,1]$ independently of the others. Taking any positive power leaves this interval unchanged, so $\mathcal Q_r(G)=[0,1]^E=P_M(G)$. $\square$

### 5.3. When convexification is unnecessary

A star forest is a graph whose connected components are stars, including isolated vertices.

**Theorem 5.3 (the unconvexified squared image).** For every finite simple graph $G$,

$$
\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is a star forest}.
\tag{5.4}
$$

In particular, on the class of triangle-free graphs, $\mathcal Q_2(G)$ is convex exactly for star forests.

**Proof.** On a star with center $v$ and $d$ leaves, write the correction in block form,

$$
I+Y=\begin{pmatrix}1&u^T\\u&I_d\end{pmatrix}.
$$

By the Schur complement, this matrix is PSD if and only if $\sum_{j=1}^d u_j^2\le1$. The squared image is therefore the simplex of nonnegative edge vectors with total mass at most one, which is precisely the matching polytope of the star. Taking products over connected components proves sufficiency.

For necessity, if $\mathcal Q_2(G)=P_M(G)$, Theorem 1.1 implies that $G$ is triangle-free. Suppose there is a path of length three, with distinct vertices $v_1,v_2,v_3,v_4$. The path need not be induced. Let $x$ have value $1/2$ on its three edges and zero on every other edge. This is the average of the incidence vectors of the matching consisting of the two outer edges and the matching consisting of the middle edge. Hence $x\in P_M(G)$.

If $x\in\mathcal Q_2(G)$, choose a realizing $Y\in\mathcal C(G)$ and write $e=e_{v_2}$. The degree inequality (3.2) at $v_2$ is saturated, so

$$
(e-Ye)^T(I+Y)(e-Ye)=0.
$$

For a PSD matrix $X$, the condition $z^TXz=0$ implies $Xz=0$, by its spectral decomposition. Applying this to $X=I+Y$ gives $(I+Y)(e-Ye)=0$, or $Y^2e=e$. However, all entries outside the selected path are zero. It follows that

$$
|(Y^2)_{v_4v_2}|=|Y_{v_4v_3}Y_{v_3v_2}|=\frac12,
$$

contradicting $Y^2e=e$.

It remains to note that every connected triangle-free graph with no path of length three is a star. If some vertex $v$ has at least two neighbors, each neighbor must have degree one: a second neighbor of any of them, together with another neighbor of $v$, would form a path of length three, since triangle freedom rules out coinciding vertices. Connectedness then forces every vertex other than $v$ to be one of its leaves. If no vertex has degree at least two, the connected graph is an edge or an isolated vertex. This proves necessity. The last assertion follows from Theorem 1.1. $\square$

The gap in Theorem 5.3 can be seen on a two-dimensional slice of the path $P_4$. Set $x_{12}=x_{34}=s$ and $x_{23}=t$. Taking the Schur complement of the two leaf diagonal entries in $I+Y$ leaves a symmetric $2\times2$ matrix with diagonal $1-s$ and off-diagonal entry $Y_{23}$, where $Y_{23}^2=t$. Thus the squared image on this slice has $0\le s\le1$ and $0\le t\le(1-s)^2$. On the same slice, the matching inequalities give $0\le t\le1-s$. Figure 1 shows the midpoint used in the proof.

![Matching polytope and squared image on a slice of the four-vertex path](figures/path-slice.png)

*Figure 1. The solid curve bounds the squared image of $P_4$. The straight segment bounds the matching polytope. Its midpoint $(1/2,1/2)$ averages the two matching vectors at its ends.*

## 6. The adaptive PSD completion budget

In [3, Theorem 10.1], the adaptive trace budget for robust positive semidefinite completion is identified with

$$
B_{\mathrm{ad}}(G)=\max_{Y\in\mathcal C(G)}\sum_{i,j}|Y_{ij}|.
$$

Combining Corollary 5.1 with Cauchy–Schwarz yields a bound in terms of the matching number.

**Corollary 6.1.** If $G$ is triangle-free with $m=|E|$ edges, then

$$
B_{\mathrm{ad}}(G)\le2\sqrt{m\nu(G)}.
\tag{6.1}
$$

When $m>0$, equality holds if and only if there exists $Y\in\mathcal C(G)$ such that
$$
|Y_e|=\sqrt{\nu(G)/m}\qquad(e\in E).
\tag{6.2}
$$

**Proof.** By (5.2), for every feasible correction $Y$,

$$
\sum_{i,j}|Y_{ij}|=2\sum_{e\in E}|Y_e|
\le2\sqrt{m\sum_{e\in E}Y_e^2}
\le2\sqrt{m\nu(G)}.
$$

For $m>0$, take a maximizer in the adaptive dual formula. Equality in Cauchy–Schwarz requires all $|Y_e|$ to be equal, and equality in the last step requires $\sum_eY_e^2=\nu(G)$. Their common absolute value is then $\sqrt{\nu(G)/m}$. Conversely, a feasible correction satisfying (6.2) attains the bound. For $m=0$, both sides of (6.1) vanish. $\square$

For $K_{p,q}$ with $1\le p\le q$, the bound is $2p\sqrt q$. By (6.2), equality requires a feasible cross block $H/\sqrt q$ with $H\in\{-1,1\}^{p\times q}$. The Schur complement gives $I_p-HH^T/q\succeq0$. Its diagonal is zero, so the entire matrix vanishes. Conversely, $HH^T=qI_p$ makes the block feasible. Thus equality holds exactly when there is a $p\times q$ partial Hadamard matrix, that is, a sign matrix with orthogonal rows. This also follows from the nuclear-norm formula [3, (11.11)].

In particular, $B_{\mathrm{ad}}(K_{1,q})=2\sqrt q$ for every $q\ge1$. For $K_{2,q}$ with $q\ge2$, two sign rows can be orthogonal exactly when $q$ is even, so the bound $4\sqrt q$ is attained for even $q$ and is strict for odd $q\ge3$ [3, Theorem 11.5].

For a forest $F$ on $n$ vertices, root each component and choose signs $s_i\in\{-1,1\}$ from the root outwards so that $s_i s_jY_{ij}=-|Y_{ij}|$ on every edge. Then $0\le s^T(I+Y)s=n-2\sum_e|Y_e|$, giving $B_{\mathrm{ad}}(F)\le n$. On $P_4$, the matching of the two end edges attains four. Hence $B_{\mathrm{ad}}(P_4)=4<2\sqrt6$.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, formalizing the results in Lean, and preparing the manuscript, while Claude (Anthropic) helped audit the proofs and review the text. The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

## References

1. J. Edmonds. Maximum matching and a polyhedron with 0,1-vertices. *Journal of Research of the National Bureau of Standards, Section B* **69B** (1965), 125–130. [DOI](https://doi.org/10.6028/jres.069B.013).

2. A. Schrijver. Short proofs on the matching polyhedron. *Journal of Combinatorial Theory, Series B* **34** (1983), 104–108. [DOI](https://doi.org/10.1016/0095-8956(83)90011-4).

3. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Paper I, Preprint 1.0.1, 2026. [DOI](https://doi.org/10.5281/zenodo.24973117) · [English manuscript, version 1.0.1](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/paper-i-en.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean).

4. J. P. Traverso Gianini. *Edmonds' matching polytopes in Lean 4*. Formal development, 2026. [Source revision 6198b83](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab).

5. L. Deaett. The minimum semidefinite rank of a triangle-free graph. *Linear Algebra and its Applications* **434** (2011), 1945–1955. [DOI](https://doi.org/10.1016/j.laa.2010.11.052).

6. I. Balla, S. Letzter, and B. Sudakov. Orthonormal representations of $H$-free graphs. *Discrete & Computational Geometry* **64** (2020), 654–670. [DOI](https://doi.org/10.1007/s00454-020-00185-0).

7. Y. Lu, Q. Wu, and Q. Zhou. *Triangle-free Rank–Ramsey graphs from ordered incidence lifts*. Preprint, 2026. [arXiv:2610.22902v1](https://arxiv.org/abs/2610.22902v1) · [Corollary 5.1](https://arxiv.org/pdf/2610.22902v1#page=16).

8. T. Stephen and L. Tunçel. On a representation of the matching polytope via semidefinite liftings. *Mathematics of Operations Research* **24** (1999), 1–7. [DOI](https://doi.org/10.1287/moor.24.1.1) · [Theorem 5.1](https://www.sfu.ca/~tstephen/Papers/lsrank.pdf#page=6).

9. L. Lovász. *Graphs and Geometry*. American Mathematical Society Colloquium Publications, vol. 65. American Mathematical Society, Providence, RI, 2019. [DOI](https://doi.org/10.1090/coll/065).

10. M. Rosenfeld. Almost orthogonal lines in $E^d$. In *Applied Geometry and Discrete Mathematics: The Victor Klee Festschrift*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science **4**, American Mathematical Society, 1991, 489–492. [DOI](https://doi.org/10.1090/dimacs/004/38).
