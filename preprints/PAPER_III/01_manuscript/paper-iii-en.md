# Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper III · Preprint 1.0 · December 8, 2026**  
**DOI:** 10.5281/zenodo.24989840 · [GitHub release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)  
**Repository:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## Abstract

For a finite simple graph $G$ and $r>0$, let $\mathcal Q_r(G)$ consist of the absolute $r$th powers of the edge entries of real correlation matrices vanishing on nonedges. Its convex hull is a polytope if and only if it is the matching polytope. The image $\mathcal Q_r(G)$ is convex exactly on forests for $0<r<1$, cactus graphs for $r=1$, disjoint unions of stars and triangles for $1<r\le2$, and graphs of maximum degree at most one for $r>2$. For $r\ge2$, a PSD splitting at cut vertices and independent vertex assignments give an exact block decomposition of the convexified image. This yields a linear-size semidefinite formulation on cactus graphs and exact polynomial-time optimization for rational weights on graphs with triangle-free or triangular blocks. On unrestricted graphs it is NP-hard to distinguish attainment of a specified value from a constant relative loss, even with zero-one weights.

**2020 Mathematics Subject Classification.** Primary 05C50, 90C22. Secondary 05C70, 15B48, 52A05, 68Q25, 68V20.  
**Keywords.** Sparse positive semidefinite matrices, matching polytopes, elliptope, cactus graphs, orthogonality dimension, convexity.

## 1. Introduction

Paper I, *Robust positive semidefinite completion: compatible reserves and attained duality in Lean* [1, Theorems 10.1 and 10.2], characterizes the adaptive and reserved trace budgets for positive semidefinite completion. Its formula for the adaptive budget leads to optimization over normalized sparse positive semidefinite matrices. Paper II, *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization* [2, Theorem 1.1], identifies the convex hull of their squared edge entries with the matching polytope exactly when the graph is triangle-free. How does changing the exponent affect convexity, and how do cut vertices affect optimization?

Let $G=(V,E)$ be a finite simple graph. Write

$$
\mathcal C(G)=\{Y=Y^T:I+Y\succeq0,\ Y_{ij}=0\text{ whenever }\{i,j\}\notin E\},
$$

where the support condition includes the diagonal. For an unordered edge $e=\{i,j\}$, write $Y_e=Y_{ij}$. For $r>0$ let

$$
\mathcal Q_r(G)=\{(|Y_e|^r)_{e\in E}:Y\in\mathcal C(G)\},\qquad
\mathcal H_r(G)=\operatorname{conv}\mathcal Q_r(G).
\tag{1.1}
$$

The sets are compact, and an entry on a prescribed edge may vanish. For $r\ge2$, Paper II [2, Theorem 5.2] identifies $\mathcal H_r(G)$ with the matching polytope $P_M(G)$ exactly on triangle-free graphs. For $0<r<2$, the corresponding graphs have maximum degree at most one.

Sections 3 and 4 classify polyhedrality of the hull and convexity of the image. At exponent one, three internally disjoint paths between the same two vertices obstruct convexity. Sections 5 and 6 decompose the hull for $r\ge2$ by splitting sparse positive semidefinite matrices at cut vertices [3]. Section 7 uses this decomposition for exact optimization and proves hardness on unrestricted graphs. Section 8 applies the splitting to the completion budgets of Paper I.

Paper II [2] formalizes the matching and exponent classifications in Lean. The [formal companion to this article](https://github.com/jtraverso/lovasz-theta/blob/3574e999c33ea384a369e5a2f5d35ba01a1e25d1/preprints/PSD-QUADRATIC-III/05_formalization/companion-en.pdf) documents the nine scalar Lean lemmas used in the triangle oracle and two scalar lemmas for the loss estimate in Appendix A. The proofs of the graph classifications, the block algorithm, and the complexity reductions appear below.

## 2. The triangle and two elementary restriction operations

**Lemma 2.1 (restrictions).** If $F$ is an induced subgraph of $G$, coordinate projection onto $E(F)$ maps $\mathcal Q_r(G)$ onto $\mathcal Q_r(F)$ and $\mathcal H_r(G)$ onto $\mathcal H_r(F)$. If $F$ instead has the same vertex set and an arbitrary subset of the edges, then

$$
\mathcal H_r(G)\cap\{x:x_e=0\ (e\in E(G)\setminus E(F))\}
=\iota_F\mathcal H_r(F),
\tag{2.1}
$$

where $\iota_F$ extends by zero. The intersection in (2.1) is an exposed face whenever edges are deleted. The corresponding identity for $\mathcal Q_r$ also holds.

**Proof.** A principal submatrix preserves positive semidefiniteness, and a matrix on an induced subgraph extends by a direct sum with the identity. For edge deletion, every coordinate is nonnegative. Thus a convex combination with a zero deleted coordinate can have only zero values in that coordinate at each term of positive weight. The underlying matrix entry vanishes exactly when its positive absolute power vanishes. This proves both identities. The sum of the deleted coordinates exposes the face by its minimum zero. $\square$

**Proposition 2.2 (the squared triangle).** Let $\mathcal E_3$ denote the three off-diagonal coordinates of real correlation matrices of order three, and write $\mathbf1=(1,1,1)$. Then

$$
\mathcal Q_2(K_3)=\operatorname{conv}\left(\{0\}\cup\frac{\mathbf1+\mathcal E_3}{2}\right).
\tag{2.2}
$$

Equivalently, $x=(x_{12},x_{13},x_{23})$ belongs to this set if and only if there are $0\le\lambda\le1$ and a real symmetric matrix $W$ of order three with

$$
W\succeq0,\qquad W_{ii}=\lambda,\qquad
x_{ij}=\frac{\lambda+W_{ij}}2.
\tag{2.3}
$$

**Proof.** The ordinary three-by-three elliptope has a well-studied geometric and facial description [4, 5]. Put $x=x_{12}$, $y=x_{13}$, $z=x_{23}$, and $s=x+y+z$. The two-by-two principal minors of a correlation matrix give $0\le x,y,z\le1$. Among sign choices for the entries with these squares, the all-positive choice maximizes the determinant. Its determinant is $1-s+2\sqrt{xyz}$. Consequently

$$
(x,y,z)\in\mathcal Q_2(K_3)
\iff 0\le x,y,z\le1,\quad s-1\le2\sqrt{xyz}.
\tag{2.4}
$$

Put $a=2x-1$, $b=2y-1$, and $c=2z-1$. Expanding the determinant of the correlation matrix with off-diagonal entries $a,b,c$ along its first row gives

$$
1-a^2-b^2-c^2+2abc=4\bigl(4xyz-(s-1)^2\bigr).
\tag{2.5}
$$

It is PSD exactly when $0\le x,y,z\le1$ and $|s-1|\le2\sqrt{xyz}$. Hence the affine elliptope $(\mathbf1+\mathcal E_3)/2$ lies in the squared image. Conversely, every point of the squared image with $s\ge1$ lies in that affine elliptope. A point with $s\le1$ lies in the simplex generated by the origin and the three unit coordinate vectors. All three unit vectors lie in the affine elliptope, as follows from (2.5).

Finally, if $x$ is realized by $I+Y\succeq0$, then $tx$ is realized by $I+\sqrt tY\succeq0$ for $0\le t\le1$. The affine elliptope is convex, so every convex combination of its points and the origin is a radial contraction of a point of the affine elliptope. This proves (2.2). For $\lambda>0$, dividing $W$ by $\lambda$ in (2.3) gives a correlation matrix. For $\lambda=0$, PSD forces $W=0$. Thus (2.3) is the homogeneous description of (2.2). $\square$

**Proposition 2.3 (a curved support function).** For $c\ge1/2$,

$$
\max_{x\in\mathcal Q_2(K_3)}(x_{12}+x_{13}-cx_{23})
=1+\frac1{4c}.
\tag{2.6}
$$

**Proof.** Let $u,v,w$ be unit Gram vectors and set $t=|\langle v,w\rangle|$. The largest eigenvalue of $vv^T+ww^T$ is $1+t$, including the case $t=1$. Therefore

$$
|\langle u,v\rangle|^2+|\langle u,w\rangle|^2\le1+t.
$$

For each $0\le t\le1$, equality is attained by taking $\langle v,w\rangle=t$ and $u=(v+w)/\sqrt{2+2t}$. The maximum in (2.6) is thus the maximum of $1+t-ct^2$ on $[0,1]$. Its maximizer is $t=1/(2c)$. $\square$

**Proposition 2.4 (limits of the affine elliptope description).** For $n\ge1$, let $\mathcal E_n$ denote the real elliptope in off-diagonal coordinates and put $A_n=\operatorname{conv}(\{0\}\cup(\mathbf1+\mathcal E_n)/2)$. Then

$$
\begin{aligned}
A_n&=\mathcal H_2(K_n) &&(1\le n\le3),\\
A_n&\subsetneq\mathcal H_2(K_n) &&(4\le n\le5),\\
A_n&\not\subseteq\mathcal H_2(K_n) &&(n\ge6),\\
\mathcal H_2(K_n)&\not\subseteq A_n &&(n\ge4).
\end{aligned}
\tag{2.7}
$$

In particular, the two convex sets are incomparable for every $n\ge6$.

**Proof.** Any correlation matrix of rank at most two is the Gram matrix of planar unit vectors $(\cos\theta_i,\sin\theta_i)$. Its shifted and scaled entries are the squares of the inner products of $(\cos(\theta_i/2),\sin(\theta_i/2))$. Thus its affine image lies in $\mathcal Q_2(K_n)$. Every extreme point of the real elliptope has rank $d$ with $d(d+1)/2\le n$ [6, Theorem 1(b) and Corollary 2]. Indeed, if its Gram vectors span $\mathbb R^d$ and $d(d+1)/2>n$, a nonzero symmetric matrix $D$ satisfies $u_i^TDu_i=0$ for all $i$. For sufficiently small positive $\varepsilon$, the matrices obtained by inserting $I_d\pm\varepsilon D$ between the Gram vectors are distinct correlation matrices averaging to the given one. For $n\le5$, every extreme point therefore has rank at most two. By compactness and convexity this proves $A_n\subseteq\mathcal H_2(K_n)$ for $n\le5$.

For $n=1$ both sets consist of the empty vector, and for $n=2$ both are the interval $[0,1]$. Proposition 2.2 gives equality for $n=3$.

For every $n\ge4$, the vector of a single edge $12$ lies in $\mathcal Q_2(K_n)$. If it belonged to $A_n$, (2.3) with an order-$n$ matrix would give a $\lambda>0$ and a PSD matrix $W$ with diagonal $\lambda$ and $W_{ij}=2x_{ij}-\lambda$. On vertices $1,3,4$, all three edge coordinates are zero. The quadratic form of the all-ones vector on this principal block is $-3\lambda$, a contradiction. This proves the strictness at $n=4,5$ and the stated non-inclusion at every larger order.

For the opposite non-inclusion, take six unit vectors in $\mathbb R^3$,

$$
e_1,\ e_2,\ e_3,\ 
(e_1+e_2)/\sqrt2,\ (e_1+e_3)/\sqrt2,\ (e_2+e_3)/\sqrt2,
$$

and let $R$ be their Gram matrix. This is an extreme correlation matrix of rank three: their outer products span the symmetric matrices of order three. To verify extremality directly, if $R$ is the mean of two PSD correlation matrices, both have kernels containing $\ker R$. They are consequently Gram matrices on the same six vectors with symmetric forms $M_+$ and $M_-$. The unit diagonal requires $u_i^TM_\pm u_i=1$ for the six displayed vectors, which fixes the diagonal entries of $M_\pm$ at one and the off-diagonal entries at zero. Both matrices equal $R$.

Write the six vectors in the displayed order as $u_1,\ldots,u_6$. They satisfy

$$
u_1+\sqrt2\,u_6=u_2+\sqrt2\,u_5=u_3+\sqrt2\,u_4.
$$

Let $X=(J+R)/2$, including the diagonal, where $J$ is the all-ones matrix. This is the Gram matrix of $(1,u_i)/\sqrt2$. The same three weighted sums of these lifted vectors coincide, since their coefficients have the same sum. Hence the differences of the corresponding coefficient vectors belong to $\ker X$.

Suppose the off-diagonal entries of $X$ belong to $\mathcal H_2(K_6)$. In each term of a convex decomposition choose realizing unit vectors $z_i$ and put $P_i=z_i z_i^T$. The matrix of squared correlations in that term, with diagonal one, is the Gram matrix of the $P_i$ for the Frobenius inner product. A vector in $\ker X$ belongs to the kernel of each such Gram matrix of positive weight, since the corresponding nonnegative quadratic forms average to zero. Consequently

$$
P_1+\sqrt2\,P_6=P_2+\sqrt2\,P_5=P_3+\sqrt2\,P_4
$$

in every term of positive weight. The range of a positive weighted sum of two rank-one projectors is the span of their two directions. The three pairs therefore have a common span of dimension at most two, containing all six $z_i$.

Within each term, choose planar angles for the six vectors. Doubling those angles gives Gram entries $2\langle z_i,z_j\rangle^2-1$. Averaging the resulting correlation matrices expresses $R$ as a convex combination of correlation matrices of rank at most two. This contradicts the extremality and rank three of $R$. For $n>6$, append copies of $u_1$ and project onto the first six vertices. This completes (2.7). $\square$

## 3. Polyhedrality for every positive exponent

**Theorem 3.1.** For a finite simple graph $G$ and $r>0$,

$$
\mathcal H_r(G)\text{ is a polytope}
\iff
\begin{cases}
G\text{ is triangle-free},&r\ge2,\\
\Delta(G)\le1,&0<r<2.
\end{cases}
\tag{3.1}
$$

**Proof.** In the two cases on the right, Paper II [2, Theorem 5.2] gives $\mathcal H_r(G)=P_M(G)$.

Suppose $0<r<2$ and a vertex of $G$ has two distinct neighbors. Delete all edges except these two. The resulting graph is a two-leaf star and isolated vertices. Its powered image is precisely

$$
\{(x,y)\in\mathbb R_{\ge0}^2:x^{2/r}+y^{2/r}\le1\}.
$$

Indeed, the PSD condition for the star with entries $a,b$ is $a^2+b^2\le1$. The displayed set is convex, and its strictly convex boundary arc has infinitely many extreme points because $2/r>1$. It is an exposed face of $\mathcal H_r(G)$ by Lemma 2.1. Since a face of a polytope is a polytope, $\mathcal H_r(G)$ is not a polytope.

Now suppose $r\ge2$ and $G$ contains a triangle. It suffices by coordinate projection to show that $\mathcal H_r(K_3)$ is not a polytope. We use the same argument for the entire range $r\ge2$.

Write $a=|\langle u,v\rangle|$, $b=|\langle u,w\rangle|$, $t=|\langle v,w\rangle|$, and $p=r/2\ge1$. Put $d_a=1-a^2$, $d_b=1-b^2$, $d_t=1-t^2$, and $f(d)=1-(1-d)^p$ on $[0,1]$. The function $f$ is strictly increasing and concave, with $f(0)=0$. By the inequality in Proposition 2.3,

$$
d_a+d_b\ge1-t.
$$

For $t<1$ set $m=\min(1,d_a+d_b)$. Then $m>d_t/2$. Concavity and $f(0)=0$ imply

$$
f(d_a)+f(d_b)\ge f(m)>f(d_t/2)\ge \tfrac12 f(d_t).
$$

For the first inequality, if $m>0$ apply $f(d_i)\ge(d_i/m)f(m)$ to each $d_i\le m$ and add; the case $m=0$ is immediate. The last inequality follows by applying concavity to the midpoint of $0$ and $d_t$. It follows that $a^r+b^r-\tfrac12t^r<3/2$ if $t<1$. If $t=1$, the same objective is at most $3/2$, with equality only when $a=b=1$. Thus $(1,1,1)$ is the unique maximizer of the objective $x_{12}+x_{13}-\tfrac12x_{23}$ on $\mathcal H_r(K_3)$.

For $c>1/2$, take unit vectors $v,w$ with $\langle v,w\rangle=t\in[0,1]$ and $u=(v+w)/\sqrt{2+2t}$. Then $|\langle u,v\rangle|^2=|\langle u,w\rangle|^2=(1+t)/2$. The objective equals

$$
g_c(t)=2\left(\frac{1+t}{2}\right)^{r/2}-ct^r,\qquad 0\le t\le1.
$$

Since $g_c'(1)=r(1/2-c)<0$, a point with $t<1$ sufficiently close to one has larger objective than $(1,1,1)$. Therefore the latter point ceases to maximize for every $c>1/2$, however close $c$ is to $1/2$. On a polytope, a unique maximizer of a linear objective is a vertex and remains the unique maximizer for sufficiently small perturbations of the objective: take the minimum of the finitely many positive gaps to all other vertices. This contradiction proves the result. $\square$

**Corollary 3.2 (polyhedral rigidity).** For every finite simple graph $G$ and $r>0$,

$$
\mathcal H_r(G)\text{ is a polytope}
\quad\Longleftrightarrow\quad
\mathcal H_r(G)=P_M(G).
\tag{3.2}
$$

**Proof.** Apply Theorem 3.1 and the exponent classification in Paper II. The reverse implication is immediate. $\square$

## 4. Convexity before taking the hull

The following classification includes the endpoints at exponents one and two. A cactus graph is a graph whose blocks are single vertices, edges, or cycles.

**Theorem 4.1 (all positive exponents).** For every finite simple graph $G$ and $r>0$,

$$
\mathcal Q_r(G)\text{ is convex}
\iff
\begin{cases}
G\text{ is a forest},&0<r<1,\\
G\text{ is a cactus},&r=1,\\
G\text{ is a disjoint union of stars and triangles},&1<r\le2,\\
\Delta(G)\le1,&r>2.
\end{cases}
\tag{4.1}
$$

We include an isolated vertex as a star and set the maximum degree of the empty graph to zero. For comparison, the two classifications are:

| Exponent | Convexity of the image $\mathcal Q_r$ | Polyhedrality of the hull $\mathcal H_r$ |
|---|---|---|
| $0<r<1$ | Forests | Maximum degree at most one |
| $r=1$ | Cactus graphs | Maximum degree at most one |
| $1<r<2$ | Disjoint stars and triangles | Maximum degree at most one |
| $r=2$ | Disjoint stars and triangles | Triangle-free graphs |
| $r>2$ | Maximum degree at most one | Triangle-free graphs |

*Table 1. Exact graph classes for convexity of the powered image and polyhedrality of its convex hull.*

### 4.1. The interval $1<r\le2$

On a star with $d$ leaves, the Schur complement of the leaf identity gives the exact condition

$$
\mathcal Q_r(K_{1,d})=
\{x\ge0:\ \sum_e x_e^{2/r}\le1\}.
\tag{4.2}
$$

This set is convex for $0<r\le2$. At $r=1$, the all-positive signing of a three-by-three correlation matrix maximizes its determinant at fixed absolute entries, so $\mathcal Q_1(K_3)$ is the nonnegative part of the ordinary elliptope. At $r=2$, Proposition 2.2 gives convexity. We next interpolate these two statements.

**Lemma 4.2 (the intermediate triangle powers).** The set $\mathcal Q_r(K_3)$ is convex for $1\le r\le2$.

**Proof.** Set $f_r(\alpha)=\cos^r\alpha$ on $[0,\pi/2]$. For any two powered entries $x,y\in[0,1]$, put $\alpha=f_r^{-1}(x)$ and $\beta=f_r^{-1}(y)$. The least feasible third coordinate is

$$
L_r(x,y)=\bigl(\max(0,\cos(\alpha+\beta))\bigr)^r.
\tag{4.3}
$$

Indeed, the determinant condition for three nonnegative correlations $a,b,c$ is $(c-ab)^2\le(1-a^2)(1-b^2)$. Its lower endpoint, restricted to $c\ge0$, gives (4.3). Equivalently, the three angles $\alpha,\beta,\gamma$ between the nonnegative correlations must satisfy the three triangle inequalities. Thus $\mathcal Q_r(K_3)$ is exactly the intersection of the unit cube with the three epigraph constraints $z\ge L_r(x,y)$ and their cyclic permutations.

At each endpoint $r=1,2$, $L_r$ is convex because the corresponding image is convex and the lower endpoint is attained for every $(x,y)$. For $1<r<2$ consider the open region $\alpha,\beta>0$, $\alpha+\beta<\pi/2$, with both $x,y$ strictly between zero and one. Along a straight line in the $(x,y)$ coordinates, write $u=\alpha'$ and $v=\beta'$. Twice differentiating $L_r=f_r(\alpha+\beta)$, using $x''=y''=0$ to eliminate $\alpha'',\beta''$, gives

$$
L_r''=
-f_r'(\alpha+\beta)
\bigl[k_r(\alpha)u^2+k_r(\beta)v^2-
k_r(\alpha+\beta)(u+v)^2\bigr],
\quad
k_r(t)=\frac{f_r''(t)}{f_r'(t)}
=\cot t-(r-1)\tan t.
\tag{4.4}
$$

Here $-f_r'(\alpha+\beta)>0$. For fixed angles, the bracket is affine in $r$. It is nonnegative for every $u,v$ at $r=1$ and $r=2$, by the already established convexity of the endpoint functions and the invertible change of tangent coordinates. It is therefore nonnegative throughout $[1,2]$.

Use the following elementary one-dimensional observation: a continuous nonnegative function that is convex on each component of its positive set is convex on the entire interval. Indeed, a positive component cannot have two zero endpoints, by the chord inequality. When a segment meets the zero set, its positive parts are bounded by the chords to their respective zero endpoints, and these chords lie below the chord joining the two original endpoints. Applying this observation to every line in the open square proves convexity of $L_r$, which is continuous, vanishes where $\alpha+\beta\ge\pi/2$, and has nonnegative second derivative on each positive interval. Continuity extends convexity to the boundary. The three convex epigraph constraints prove the lemma. $\square$

A connected graph with no path of three edges on distinct vertices is a star or a triangle. If it contains a triangle and a further vertex, connectivity supplies an edge from outside into that triangle and hence such a path. If it is triangle-free and a vertex has two neighbors, each neighbor must have degree one: a second neighbor together with the other neighbor of the original vertex would form the path. Connectedness then forces a star.

To prove necessity when $1<r\le2$, it suffices by Lemma 2.1 to use the three-edge path $P_4$, even if that path is not induced in $G$. On the section where the outer edge coordinates are both $s$ and the middle coordinate is $t$, its exact powered image satisfies

$$
0\le s\le1,\qquad 0\le t\le F_r(s)=(1-s^{2/r})^r.
\tag{4.5}
$$

This follows by eliminating the two leaf vertices of a realizing correlation matrix: the remaining two-by-two Schur complement has diagonal $1-s^{2/r}$ and an off-diagonal entry of absolute value $t^{1/r}$. Write $p=2/r$. Direct differentiation gives, for $0<s<1$,

$$
F_r''(s)=-2s^{p-2}(1-s^p)^{r-2}\bigl[(p-1)-s^p\bigr].
\tag{4.6}
$$

For every $1<r\le2$, the bracket is negative for $s$ sufficiently close to one. The upper boundary is strictly convex on a nonempty interval, so its hypograph is not convex.

![Boundary curves for the symmetric section of the four-vertex path](figures/path-power-en.png)

*Figure 1. The upper boundary $F_r(s)$ of the symmetric section of $\mathcal Q_r(P_4)$. For $0<r\le1$ the curve is concave. For $1<r\le2$ its curvature becomes positive near $s=1$.*

The star calculation, Lemma 4.2, and Cartesian products over disjoint components prove the sufficiency in the third line of (4.1).

### 4.2. Exponents below one

If $F$ is a forest, any signing of its entries can be switched at vertices to make every nonzero edge entry nonpositive. For a powered vector $x$ on its edges, let $A(x^{1/r})$ be the symmetric nonnegative weighted adjacency matrix with entries $x_e^{1/r}$. Then

$$
x\in\mathcal Q_r(F)\quad\Longleftrightarrow\quad
x\ge0,\quad\lambda_{\max}(A(x^{1/r}))\le1.
\tag{4.7}
$$

For $0<r\le1$, the coordinate map $x\mapsto x^{1/r}$ is convex on the nonnegative axis. The largest eigenvalue is convex on symmetric matrices and is monotone under entrywise increases of nonnegative symmetric matrices: a maximizing unit vector may be replaced by its coordinatewise absolute value in the Rayleigh quotient. Combining these facts proves convexity of (4.7).

For the converse when $0<r<1$, any graph with a cycle contains an edge-deletion subgraph consisting of a cycle and isolated vertices. Consider a cycle of length $\ell\ge3$ with one edge removed to form its spanning path. Let $A$ be the unweighted path adjacency matrix, $C$ the adjacency of the closing edge, and $\rho$ the largest eigenvalue of $A$. Put $\gamma=1/\rho$. The matrix $X_0=I-\gamma A$ is PSD with one-dimensional kernel spanned by a strictly positive vector $z$; this also follows from the sine eigenvectors of a path. Choose $\eta>0$ so small that $z^T(C-\eta A)z>0$. For sufficiently small $\varepsilon>0$,

$$
X_1=I-(\gamma+\varepsilon\eta)A+\varepsilon C
$$

is positive definite. To justify the perturbation, split the space into the kernel of $X_0$ and its orthogonal complement. The latter block remains positive definite, while the Schur complement on the kernel is a strictly positive term of order $\varepsilon$ minus a term of order $\varepsilon^2$.

Interpolate the powered vectors of $X_0$ and $X_1$ with weight $t$ on the second. In any realization of the interpolated vector, all path magnitudes equal

$$
a(t)=\bigl((1-t)\gamma^r+t(\gamma+\varepsilon\eta)^r\bigr)^{1/r},
$$

and the closing magnitude is $\varepsilon t^{1/r}$. Switch signs along the path so all its entries are negative. The quadratic form on $z$ is then at most

$$
-(a(t)-\gamma)z^TAz+\varepsilon t^{1/r}z^TCz.
$$

Since $a'(0)>0$ and $t^{1/r}=o(t)$, this expression is negative for all sufficiently small positive $t$. No signing is feasible at those interpolated points. Thus every cycle obstructs convexity for $r<1$, and Lemma 2.1 gives necessity in every graph containing one.

### 4.3. Exponent one and theta subgraphs

For a cactus, fix a sign on every edge so that the product of signs around every cycle of length $\ell$ is $(-1)^{\ell-1}$. Such a choice exists because different cycles have disjoint edge sets. We claim that a vector of nonnegative edge magnitudes has a PSD realization if and only if it has one with these fixed signs.

Use the PSD splitting of Lemma 5.1 below, valid with arbitrary nonnegative diagonal. Each edge lies in a unique block. On a cycle block, every proper principal minor is independent of its signs, because the corresponding induced graph is a forest and switching preserves the determinant. In the full determinant, the only terms depending on signs are the two oriented permutations around the cycle. Their combined contribution is $2(-1)^{\ell-1}$ times the product of the signed entries. The fixed signing maximizes this contribution. All principal minors therefore remain nonnegative when the block is given the fixed signs, so it remains PSD. Edge and singleton blocks cause no difficulty. Reassemble the blocks: their diagonals are unchanged and their edges do not overlap. This proves the claim. The feasible nonnegative edge magnitudes with the fixed signing form a spectrahedron, hence are convex.

We prove the converse by a theta obstruction. A theta graph consists of three paths with the same distinct endpoints $a,b$, whose internal vertices are pairwise disjoint. At most one path has length one. Consider such a graph, allowing additional vertices to be isolated. For each of the paths of length at least two, fix a positive definite correlation matrix $D_i$ on its internal vertices with positive, nonzero entries on consecutive vertices and zero on other off-diagonal coordinates. For example, take all internal path entries equal to $1/4$; strict diagonal dominance gives positive definiteness. Write $k_i$ for the number of internal vertices, and

$$
h_i=(D_i^{-1})_{11}>0,\quad
j_i=(D_i^{-1})_{k_i k_i}>0,\quad
q_i=|(D_i^{-1})_{1 k_i}|>0.
$$

The last inequality follows from the cofactor formula for a tridiagonal matrix with all its consecutive entries nonzero (for a single internal vertex it is immediate). If $d$ is the number of nondirect paths, choose the positive first-edge magnitudes $\alpha_i$ such that $\alpha_i^2 h_i=1/d$. Keep these and all internal magnitudes fixed. Let $\beta_i$ be the last-edge magnitude of a nondirect path. Eliminating all internal vertices by Schur complements leaves a two-by-two matrix on $a,b$. Its first diagonal is zero, its second diagonal is $1-\sum_i\beta_i^2 j_i$, and its off-diagonal is a signed sum of three contributions with magnitudes

$$
c_i=\alpha_i\beta_iq_i
\quad\text{(nondirect paths)},\qquad
c_i=|Y_{ab}|\quad\text{(direct path, if present)}.
\tag{4.8}
$$

The diagonal terms and absolute inverse-corner entries do not depend on the internal signing, since switching on an internal path changes the inverse by the same diagonal congruence. Every choice of the three contribution signs can be realized by choosing the signs of the last edges, or of the direct edge. The Schur complement is PSD exactly when the second diagonal is nonnegative and the signed sum is zero.

Choose a sufficiently small $\delta>0$ and prescribe the three magnitudes in (4.8) to be $(2,1,1)\delta$ for the first realization and $(1,2,1)\delta$ for the second. The second diagonal is positive in both, since the $\beta_i$ are proportional to $\delta$. A canceling choice of signs exists in each. At exponent one their midpoint keeps the first-edge and internal magnitudes fixed and has contribution magnitudes $(3/2,3/2,1)\delta$. No choices of signs cancel these three numbers: none equals the sum of the other two. Its first Schur diagonal is still zero. Hence the midpoint is infeasible.

A graph is a cactus if and only if it has no theta subgraph. To check the nontrivial direction, a two-connected block that is not a cycle contains a cycle with a chord, or a cycle and a component outside it with at least two distinct neighbors on the cycle. The chord or a path through that component, together with the two arcs of the cycle, gives a theta. A single neighbor would contradict two-connectivity. Lemma 2.1 transfers the obstruction by setting all other edge coordinates to zero. This proves the second line of (4.1).

### 4.4. Exponents above two

If a vertex has two distinct neighbors, delete all other edges. The midpoint of the two single-edge incidence vectors of the resulting star would have to satisfy $2(1/2)^{2/r}\le1$ by (4.2), which fails for $r>2$. On a graph of maximum degree at most one, the image is the entire unit cube for every positive exponent. Together with the preceding parts this completes the proof of Theorem 4.1. $\square$

## 5. Exact decomposition at cut vertices

Let $\mathcal B$ be the blocks of $G$: maximal two-connected subgraphs, bridge edges, and isolated vertices. The splitting below is for arbitrary blocks; no chordality of the blocks is assumed. Regard a block as its vertex set. Every edge belongs to exactly one block, every block is induced, and the bipartite incidence graph on the vertices and blocks is a forest. These facts also follow by recursively splitting a connected graph at its cut vertices and retaining an isolated vertex as a singleton block.

A block assignment consists of pairwise disjoint sets $S_B\subseteq B$ for $B\in\mathcal B$. Extend a vector on $G[S_B]$ by zero to the other edges of $G$. Let

$$
\mathcal U_r(G)=
\bigcup_{\substack{S_B\subseteq B\\S_B\cap S_D=\varnothing\ (B\ne D)}}
\left\{\sum_{B\in\mathcal B}\iota_{S_B}x_B:
x_B\in\mathcal Q_r(G[S_B])\right\}.
\tag{5.1}
$$

Empty and singleton selections contribute no edge coordinates.

**Lemma 5.1 (PSD splitting).** If $X\succeq0$ has zeros on the nonedges of $G$, then $X$ is a sum of PSD matrices $X_B$ supported on the blocks $B\in\mathcal B$.

**Proof.** A connected graph with more than one block has a leaf block $B$ in its block-cut tree, with a unique shared vertex $v$. Write $U=B\setminus\{v\}$ and $R=V\setminus B$. In the order $(U,v,R)$, the matrix has form

$$
X=\begin{pmatrix}
A&b&0\\
b^T&d&g^T\\
0&g&H
\end{pmatrix}\succeq0.
$$

For every $z\in\ker A$, testing the quadratic form on $(sz,1,0)$ for all real $s$ gives $b^Tz=0$. Thus $b\in\operatorname{range}A$ and there is a vector $u$ with $Au=b$. The matrix on $B$ given by

$$
M_B=\begin{pmatrix}A&b\\b^T&u^TAu\end{pmatrix}
=\begin{pmatrix}I\\u^T\end{pmatrix}A\begin{pmatrix}I&u\end{pmatrix}
$$

is PSD. Extend it by zero. The remainder is supported on $V\setminus U$, and is PSD because for each $(t,z)$ on $(v,R)$ its quadratic form equals that of $X$ on $(-tu,t,z)$. It retains all required zeros. Repeat on the remaining block tree. The last block and disconnected components require no splitting. $\square$

**Theorem 5.2 (block assignment identity).** For every finite simple graph and every $r\ge2$,

$$
\mathcal H_r(G)=\operatorname{conv}\mathcal U_r(G).
\tag{5.2}
$$

**Proof.** A block assignment uses disjoint vertex sets, so a direct sum of its local feasible correlation matrices, with unit entries for unused vertices, is feasible on $G$. Thus $\mathcal U_r(G)\subseteq\mathcal Q_r(G)$.

For the other inclusion, let $X=I+Y$ realize a point of $\mathcal Q_r(G)$. Split $X=\sum_B X_B$ by Lemma 5.1 and put $d_{iB}=(X_B)_{ii}$ for $i\in B$. These values are nonnegative and $\sum_{B\ni i}d_{iB}=1$ for every vertex. For each block, normalize its positive diagonal coordinates to one, and put independent unit coordinates on the remaining vertices of $B$. This gives a PSD correlation matrix $R_B$ supported on $G[B]$. A PSD matrix with a zero diagonal entry has the entire corresponding row and column zero. It follows that for every edge $ij$ of its unique block $B$,

$$
Y_{ij}=\sqrt{d_{iB}d_{jB}}\,(R_B)_{ij}.
\tag{5.3}
$$

Set $f_{iB}=d_{iB}^{1/2-1/r}$ when $r>2$, and $f_{iB}=1$ when $r=2$. Let $D_B$ be the diagonal matrix with entries $f_{iB}$. Since $0\le f_{iB}\le1$, the matrix

$$
T_B=D_BR_BD_B+I-D_B^2
$$

is a supported correlation matrix. Independently for each vertex $i$, assign it to one of its incident blocks $B$ with probability $d_{iB}$. Let $S_B$ be the vertices assigned to $B$. The principal submatrix $T_B[S_B]$ is a local realization, and the sets $S_B$ are pairwise disjoint. The resulting random vector belongs to $\mathcal U_r(G)$.

For an edge $ij$ of $B$, the probability of selecting both its endpoints in $B$ is $d_{iB}d_{jB}$. If both probabilities are positive, the expected powered edge coordinate is

$$
d_{iB}d_{jB}\left|f_{iB}f_{jB}(R_B)_{ij}\right|^r
=(d_{iB}d_{jB})^{r/2}|(R_B)_{ij}|^r
=|Y_{ij}|^r.
$$

If either probability is zero, both the expectation and $Y_{ij}$ are zero. The assignment has finite support, so the vector of powered entries of $Y$ is a finite convex combination of vectors in $\mathcal U_r(G)$. $\square$

The exponent restriction is necessary for a statement uniform over all graphs: on a two-leaf star its blocks are edges, and the right-hand side of (5.2) is the matching simplex. Section 3 shows that $\mathcal H_r$ strictly contains it for $0<r<2$.

For a block graph (a graph whose blocks are cliques), (5.2) is a vertex-disjoint clique decomposition of the convexified image. The identity also applies to arbitrary nonclique blocks.

**Proposition 5.3 (an obstruction at a two-vertex separator).** The identity obtained by replacing the blocks in (5.2) with the maximal cliques of a chordal graph is false, even for the diamond consisting of two triangles $abc$ and $abd$ sharing edge $ab$.

**Proof.** Let $u_c,u_d$ be orthonormal, take $\theta=\pi/6$, and put $u_a=\cos\theta\,u_c+\sin\theta\,u_d$, $u_b=\sin\theta\,u_c+\cos\theta\,u_d$. These are unit Gram vectors with $u_c\perp u_d$, and their squared correlations give

$$
x_{ac}=x_{bd}=x_{ab}=3/4,\qquad
x_{ad}=x_{bc}=1/4.
$$

The objective $x_{ac}+x_{bd}+x_{ab}$ equals $9/4$. To see that this is optimal, put $t=|\langle u_a,u_b\rangle|$ and $s=\sqrt{1-t^2}$ in any realization. Since $u_c\perp u_d$, Bessel's inequality gives $x_{bd}\le1-|\langle u_b,u_c\rangle|^2$. On the span of two independent vectors $u_a,u_b$, the matrix $u_au_a^T-u_bu_b^T$ has trace zero and determinant $-s^2$, hence eigenvalues $\pm s$. If the vectors are dependent, the matrix vanishes. Its quadratic form on $u_c$ is at most $s$. Therefore $x_{ac}+x_{bd}+x_{ab}\le1+s+t^2=9/4-(s-1/2)^2$.

For a vertex-disjoint assignment to the two maximal cliques, if both shared vertices are assigned to the same clique, the objective receives at most two unit contributions there and none in the other clique. If the shared vertices are assigned to distinct cliques, their common edge contributes zero and the other two weighted coordinates contribute at most two in total. The same bound holds when a vertex is unassigned. Every convex combination of such assignments has objective at most two. Assigning $a,b,c$ to $abc$ and taking their Gram vectors equal attains two. The gap is exactly $1/4$. $\square$

## 6. A semidefinite formulation with local matching polytopes

Suppose every block of $G$ is triangle-free or a triangle. Denote the triangle blocks by $\mathcal T$ and the other blocks by $\mathcal F$. For each edge introduce $p_e\ge0$. For each $B\in\mathcal T$ introduce $\lambda_B\ge0$ and a symmetric matrix $W_B$ of order three.

**Theorem 6.1.** The set $\mathcal H_2(G)$ is exactly the projection onto $x$ of the following system:

$$
\begin{aligned}
(p_e)_{e\in E(B)}&\in P_M(G[B]) &&(B\in\mathcal F),\\
W_B&\succeq0,\quad (W_B)_{ii}=\lambda_B &&(B\in\mathcal T,\ i\in B),\\
\lambda_B+\sum_{e\in E(B)}p_e&\le1 &&(B\in\mathcal T),\\
\sum_{e\ni v}p_e+\sum_{\substack{B\in\mathcal T\\v\in B}}\lambda_B&\le1 &&(v\in V),\\
x_e&=p_e &&(e\in E(B),\ B\in\mathcal F),\\
x_{ij}&=p_{ij}+\tfrac12(\lambda_B+(W_B)_{ij}) &&(ij\in E(B),\ B\in\mathcal T).
\end{aligned}
\tag{6.1}
$$

**Proof.** By Theorem 5.2, start with a block assignment and a local squared image on each chosen set. On a triangle-free block, Paper II converts the local vector to a mixture of matchings on the selected vertices. On a triangle block, a selected edge has any squared coordinate in $[0,1]$, hence can be represented by a mixture of the edge incidence vector and zero. A selected triple has its vector in $\mathcal Q_2(K_3)$, which is the convex hull described in Proposition 2.2. Replace its vector by a mixture of an affine elliptope point, using all three vertices, and zero. Empty outcomes use no vertices. The replacements never occupy a vertex outside the selected set.

Taking expectations gives $p_e$ as the probability of selecting a matching edge and $\lambda_B$ as the probability of choosing the full triangle affine-elliptope state. On a triangle at most one of its three edge states or its full triangle state is chosen. Every vertex is occupied in at most one block. Averaging the correlation matrices underlying the full triangle states gives $W_B$ with diagonal $\lambda_B$, and their edge expectation is the last line of (6.1). This proves necessity for every convex combination of block assignments.

Conversely, suppose the system (6.1) is feasible. On each triangle-free block choose a finite distribution of matchings whose edge marginals are $p_e$, using the definition of $P_M$. On a triangle choose its edge states with probabilities $p_e$, its full triangle state with probability $\lambda_B$, and its empty state with the remaining probability. If $\lambda_B>0$, the full triangle vector has coordinates $(\lambda_B+(W_B)_{ij})/(2\lambda_B)$ and is feasible by Proposition 2.2. If $\lambda_B=0$, its contribution is zero. Let $a_{vB}$ be the probability that the local block state occupies vertex $v$. On a triangle-free block it is $\sum_{e\in E(B):e\ni v}p_e$; on a triangle add $\lambda_B$ to that sum. The vertex inequalities say $\sum_{B\ni v}a_{vB}\le1$.

To join these distributions, at each vertex $v$ prescribe a state that selects one incident block $B$ with probability $a_{vB}$ or selects none with probability $1-\sum_{B\ni v}a_{vB}$. Along the incidence edge between $v$ and $B$, compatibility means that the block state occupies $v$ exactly when the vertex state selects $B$. Both local distributions give this binary event the same probability.

This is a finite tree-marginal extension, an instance of the acyclic consistency principle of Vorob’ev [7]. For completeness, root each component of the incidence forest. Draw the root state from its prescribed distribution. At every successive node, draw its state from its prescribed distribution conditioned on the binary event dictated by its parent. Conditioning on a zero-probability event is unnecessary, since the parent assigns that event probability zero. Induction from the root shows that every node has its prescribed marginal distribution, and all incidence constraints hold simultaneously. In particular, a vertex is used in at most one block. Each realization is a block assignment with a feasible local squared image, hence belongs to $\mathcal U_2(G)$. Its expected edge vector is precisely $x$ in (6.1). Theorem 5.2 proves sufficiency. $\square$

**Corollary 6.2 (cactus graphs).** If every block of $G$ is a singleton, an edge, or a cycle, then $\mathcal H_2(G)$ has an exact extended semidefinite formulation of size $O(|V|+|E|)$, with a single matrix of order three for each triangle and only scalar linear inequalities in addition to those matrix constraints.

**Proof.** A singleton has no edge coordinate. For an edge block the matching polytope is an interval. For a cycle of length at least four, nonnegativity and degree inequalities suffice when the length is even. When it is odd, include the single inequality $\sum_{e\in E(B)}p_e\le(|B|-1)/2$. To check this description against Edmonds' inequalities, any proper vertex subset induces a disjoint union of paths and isolated vertices. In each path, summing the degree inequalities over the smaller bipartition class bounds its internal edge mass by the floor of half its order. Summing over components proves the required odd-set bound for the subset. The full cycle is covered by the additional inequality in the odd case, or by degree summation in the even case. Substitution into (6.1) leaves a linear number of scalar variables and constraints and one order-three PSD block per triangle. $\square$

Consequently an arbitrary real weighted quadratic edge objective on a cactus graph has an exact SDP over these small matrices. Its maximum is also attained in the original squared image, since a linear objective has the same maximum over a compact set and its convex hull. A triangle block cannot generally be replaced by a finite linear formulation, by Theorem 3.1. For general triangle-free blocks, (6.1) uses their matching polytopes as local oracles. Proposition 7.4 below gives an extension-complexity lower bound for this class.

## 7. Algorithms and hardness

For weights $w:E\to\mathbb R$, write

$$
\Phi_G(w)=\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2.
$$

Theorem 6.1 has a useful algorithmic interpretation: one may choose disjoint matching edges and triangle states, each triangle state using all three of its vertices. For a triangle block $B$, the best full-state weight is

$$
T_B(w)=\tfrac12\left(\sum_{e\in E(B)}w_e+
\max_{R\in\mathcal E_3}\sum_{ij\in E(B)}w_{ij}R_{ij}\right).
\tag{7.1}
$$

Edge states have their given weights and use the two endpoints. The tree coupling in Theorem 6.1 proves that this state-packing interpretation is exact, including for negative weights. The triangle state in (7.1) can be evaluated using rational arithmetic alone.

### 7.1. An exact triangle oracle

Schmidt solved the general classical three-spin ground-state problem [13, §III]. His equation (61) identifies the couplings admitting collinear optima, and (65)–(67) give the optimal Gram entries in the coplanar case. Reversing the signs of the couplings gives the support problem here. The one-variable formula below handles zero weights and ties, and supplies the rational data for the block recursion.

Write $a=w_{12}$, $b=w_{13}$, and $c=w_{23}$. The support function $h$ of the order-three elliptope is

$$
h(a,b,c)=\max_{-1\le t\le1}
\left(\sqrt{a^2+b^2+2abt}+ct\right).
\tag{7.2}
$$

Indeed, fix unit vectors $v,w$ with $\langle v,w\rangle=t$. Maximizing $a\langle u,v\rangle+b\langle u,w\rangle$ over unit $u$ gives $\|av+bw\|$, attained by taking $u$ along $av+bw$ if that vector is nonzero. Every $t\in[-1,1]$ is realized in a plane.

The two endpoint values of (7.2) are $|a-b|-c$ and $|a+b|+c$. If $abc<0$ and

$$
t_*=\frac{(ab/c)^2-a^2-b^2}{2ab}\in[-1,1],
$$

a third candidate is

$$
h_*=-\frac{ab}{2c}-\frac{c(a^2+b^2)}{2ab}.
\tag{7.3}
$$

The maximum is the largest of the admissible candidates. To verify the formula without differentiating the square root, first suppose $ab\ne0$ and set $s=\sqrt{a^2+b^2+2abt}$. Its range is the interval with endpoints $|a-b|$ and $|a+b|$. The objective becomes the quadratic

$$
s+\frac{c}{2ab}(s^2-a^2-b^2).
$$

If $c/(2ab)\ge0$, it is increasing on the nonnegative axis. If $c/(2ab)<0$, completing the square gives its unconstrained maximizer $s_*=-ab/c$. On the interval, the maximum is attained at this point when admissible and otherwise at an endpoint. Substituting $s_*$ gives (7.3). If $ab=0$, the square root in (7.2) is constant, and the endpoints suffice. This includes zero weights and the case $a=b=0$.

For rational weights, both the optimum and an optimal elliptope vector are rational. At the selected $t$, put $s=h-ct$. If $s>0$, take the three correlations to be

$$
R_{12}=\frac{a+bt}{s},\qquad
R_{13}=\frac{b+at}{s},\qquad R_{23}=t.
\tag{7.4}
$$

They come from the planar maximizing construction above. If $s=0$, take $u=v$, so the coordinates are $(1,t,t)$. In every case $t$ and $s$ are rational, and the shifted vector with coordinates $(1+R_{ij})/2$ is a rational feasible squared image by Proposition 2.2. For example, weights $(1,1,-1)$ give $h=3/2$ and the full triangle value $T_B=5/4$, attained by squared coordinates $(3/4,3/4,1/4)$.

### 7.2. Optimization on the block tree

**Theorem 7.1 (exact block-tree optimization).** On graphs whose blocks are triangle-free or triangles, the exact value of $\Phi_G(w)$ and a rational optimal squared vector in $\mathcal Q_2(G)$ can be computed in time polynomial in the graph size and the bit length of the rational edge weights.

**Proof.** Root each component of the vertex-block incidence forest at a vertex. At a vertex $v$, maintain two values $F_v^0,F_v^1$ for its descendant blocks, according as $v$ is free or already occupied by its parent block. For a child block $B$ of $v$, let $G_B^0,G_B^1$ be the best values in that block and its descendants under the condition that the local state does not, or does, occupy $v$. An impossible state has value $-\infty$. The vertex recursions are

$$
F_v^1=\sum_{B}G_B^0,\qquad
F_v^0=F_v^1+\max\{0,\max_B(G_B^1-G_B^0)\}.
\tag{7.5}
$$

The empty maximum contributes no improvement at a leaf vertex. At a block with parent vertex $v$, start with $\sum_{u\in B\setminus\{v\}}F_u^0$. Charge $F_u^1-F_u^0$ for every occupied child vertex $u$. On a triangle-free block the local state is a matching, so these charges simply modify each edge weight by the sum of its two endpoint charges, with zero charge at $v$. The condition that $v$ be unused is enforced by deleting its incident edges. The condition that it be used is enforced by selecting one incident edge in turn and solving the remaining weighted matching problem after removing its two endpoints. Both operations take polynomial time. On a triangle the empty state, three edge states, and one full state suffice, the last having weight (7.1) plus the corresponding vertex charges. Thus the recursion computes the exact objective in terms of the finitely many values $T_B(w)$.

For rational weights, each $T_B(w)$ is obtained from (7.2)–(7.3) using a bounded number of rational operations and comparisons. Choose a common positive denominator for the original weights and all these triangle values, for instance the product of their individual denominators. Its bit length is polynomial in the input length. Scaling by this denominator makes all state costs integral. Each feasible subtree value is a sum of a subset of the scaled costs, so the values and the modified matching weights have polynomial bit length. Maximum-weight matching with integer weights is polynomial-time solvable. The recursion makes polynomially many such calls, and at each triangle it compares just five states.

Finally, backtracking the chosen states gives pairwise disjoint edges and triangles. Put one on each selected matching edge, use (7.4) or its $s=0$ case after shifting and scaling on every selected triangle, and set all other edge coordinates to zero. Each triangle vector has a feasible Gram realization by Proposition 2.2. The direct sum of these local realizations is feasible on $G$ and attains the computed value, so the rational vector belongs to $\mathcal Q_2(G)$ itself. This also proves polynomial bit complexity of the output. $\square$

The local SDP formulation also admits polynomial-time additive approximation using separation of Edmonds' matching inequalities by Padberg and Rao [8]. Corollary 6.2 supplies a compact linear-size SDP for cactus graphs. The rational oracle and the block recursion give exact optimization without invoking either SDP method.

The tractable block classes cannot be extended to unrestricted supports by an algorithm that always determines the exact optimum, unless $\mathsf P=\mathsf{NP}$.

**Theorem 7.2 (orthogonality-dimension reduction).** For every integer $k\ge1$ and finite simple graph $H$ on $n$ vertices, there is a graph $G$ with $n+k$ vertices and weights in $\{0,1\}$ such that

$$
\Phi_G(w)\le n,\qquad
\Phi_G(w)=n
\quad\Longleftrightarrow\quad
H\text{ admits a real orthogonal representation in }\mathbb R^k
\tag{7.6}
$$

in the convention that adjacent vertices of $H$ receive orthogonal nonzero vectors. Consequently, deciding whether $\Phi_G(w)=n$ in this family is NP-hard already for $k=3$.

**Proof.** Take $G$ to be the complement of $H$ on its original vertices, together with $k$ pairwise nonadjacent new vertices $a_1,\ldots,a_k$, each adjacent to every original vertex. Give all edges between new and original vertices weight one and all remaining edges weight zero. Any feasible Gram realization consists of unit vectors $u_i$ for the original vertices and an orthonormal family $b_1,\ldots,b_k$ for the new vertices. For each original vertex, Bessel's inequality gives $\sum_j|\langle u_i,b_j\rangle|^2\le1$. The objective is the sum of these $n$ quantities. Equality is attained exactly when all $u_i$ lie in the span of the $k$ anchors. The support constraint among original vertices says precisely that $u_i$ and $u_l$ are orthogonal whenever $il$ is an edge of $H$. Conversely, normalize any real orthogonal representation in dimension at most $k$ and take a standard orthonormal basis for the anchors. It realizes objective $n$. Compactness ensures that equality of the maximum with $n$ is equivalent to an attaining realization. The dimension-three hardness theorem of Peeters [10, Theorem 3.1 and Remark 3.2] applies over the reals. Chawin and Haviv [11, §1.2, Definition 2.1 and Remark 2.2] state the field dependence and the convention for adjacent vertices. This proves the last assertion. $\square$

The threshold in this reduction is the exact value $n$. The next construction gives a uniform relative gap.

**Theorem 7.3 (a constant relative gap).** Fix $0<\eta<5/2924$. For weights in $\{0,1\}$ it is NP-hard to distinguish $\Phi_G(w)=T$ from $\Phi_G(w)\le(1-\eta)T$, where $T=|V(G)|-3$ is given by the construction. In particular, one may take $\eta=1/585$.

**Proof.** Fix a rational $0<\delta<1/17$ and choose a rational $\delta'$ with $\delta<\delta'<1/17$. By Austrin, O’Donnell, Tan, and Wright [15, Theorem 1.1 and §2.1], it is NP-hard to distinguish a 3-colorable instance from one in which every 3-coloring leaves at least a fraction $\delta'$ of the edge weight monochromatic. Guruswami and Sinop [14, Remark 2.2] also record this bound. If the instance contains a loop of positive weight, perfect completeness rules out the positive case. Use $H=K_4$ in this branch. Every 3-coloring of $K_4$ leaves at least one of its six edges monochromatic, so $H$ satisfies the required lower bound $\delta$. Otherwise, normalize the $s$ positive weights to sum to one and replace weight $p_e$ by $\lfloor Kp_e\rfloor$ parallel edges, where $K=\lceil s/(\delta'-\delta)\rceil$. Since $\delta'-\delta<1/17$, we have $K>17s$. The total multiplicity $m$ satisfies $K-s<m\le K$, so $m>0$. Every proper coloring remains proper. In a negative instance the number of monochromatic copies is at least $K\delta'-s\ge K\delta\ge m\delta$ under every coloring. In either branch discard isolated vertices. Write $m$ for the number of edges of $H$ counted with multiplicity and $d_v$ for the degree with multiplicity. These numbers are polynomially bounded for fixed $\delta,\delta'$. The output $G$ is simple because repeated constraints of orthogonality specify the same nonedge.

Begin with three mutually orthogonal palette vectors $A=(a_1,a_2,a_3)$. For each vertex $v$ of degree $d_v$, create $d_v$ copies of a pair of orthonormal triples $B=(b_1,b_2,b_3)$ and $X=(x_1,x_2,x_3)$. In each copy require $a_i\perp b_i$ and $b_i\perp x_i$ for $i=1,2,3$. These are two triangular prisms in the graph of orthogonality constraints, with $B$ as their common triangle. For each edge $uv$ of $H$, require $x_1$ in every copy of $u$ to be orthogonal to $x_1$ in every copy of $v$. Give weight one to each allowed edge between a palette vertex and a copy vertex, and zero to every other edge. The graph has $3+6\sum_v d_v=3+12m$ vertices and can be constructed in polynomial time.

![Two triangular prisms sharing their middle triangle](figures/two-prisms-en.png)

*Figure 2. The orthogonality constraints in one copy. Each triangle is an orthonormal triple. Edges joining corresponding vertices impose the prism constraints. Across copies of adjacent input vertices, the two designated representatives $x_1$ must also be orthogonal.*

Let $P_A$ be orthogonal projection onto the palette span. The contribution of each copy vector $y$ is $\|P_Ay\|^2$, since forbidden terms are already zero. Each of the $T=12m$ contributions is at most one. In a proper 3-coloring, realize each $x_1$ as the palette vector of its color. Indeed, taking $B$ to be either nonidentity cyclic shift of $A$ and $X$ either nonidentity cyclic shift of $B$ allows all three cyclic shifts for $X$ relative to $A$. Both sets of corresponding pairs are orthogonal. Every constraint across copies of adjacent vertices holds, and the objective is $T$.

Appendix A shows that if a copy has loss at most $5/43$, there is a unique palette index $j$ with $|\langle x_1,a_j\rangle|^2>1/2$. Assign this color $j$ to the copy.

At each vertex choose a copy with loss at most $5/43$ if one exists and keep its color. Color the remaining vertices independently and uniformly with three colors. Two adjacent vertices with chosen copies receive different colors. Otherwise two orthogonal representatives would both have squared overlap greater than $1/2$ with the same unit vector, contradicting Bessel’s inequality. Each edge incident to a randomly colored vertex is monochromatic with probability $1/3$. In a negative instance the expected monochromatic count is at least $\delta m$, so at least $3\delta m$ edges, counted with multiplicity, meet the randomly colored vertices. Their degree sum is at least this large. Every copy at such a vertex loses more than $5/43$. Dividing by $T=12m$ gives a relative loss of at least $5\delta/172$. For each $\eta<5/2924$, choose a rational $\delta$ with $172\eta/5\le\delta<1/17$. For the explicit gap $1/585$, the choice $\delta=172/2925$ suffices. $\square$

### 7.3. Size of exact extended formulations

The local matching polytopes in (6.1) may require large descriptions. This is true even if all blocks are triangle-free.

**Proposition 7.4.** There is a family of triangle-free graphs on $N$ vertices for which the linear extension complexity of $\mathcal H_2$ is $2^{\Theta(N)}$.

**Proof.** Let $n$ be even and orient the edges of $K_n$ arbitrarily. Replace each vertex $v$ by a path $p_v,c_v,q_v$. For each arc $u\to v$ add the edge $q_up_v$ and denote the resulting graph by $F_n$. It has $N=3n$ vertices. A triangle cannot contain $c_v$, since its two neighbors are nonadjacent. All remaining edges go between the $p$-vertices and the $q$-vertices, so $F_n$ is triangle-free.

In a perfect matching of $F_n$, the center $c_v$ covers exactly one of its two neighbors. The other neighbor must be matched on an edge between paths. These external edges project to a perfect matching of $K_n$. Conversely, lift each edge of a perfect matching of $K_n$ to its external edge and match each center to its unused neighbor. These two maps are inverse. Thus coordinate projection of the perfect-matching face $x(E(F_n))=3n/2$ of $P_M(F_n)$ gives the perfect matching polytope of $K_n$.

By Paper II [2, Theorem 1.1], $\mathcal H_2(F_n)=P_M(F_n)$. Extension complexity is monotone under taking a face and then projecting. The lower bound $2^{\Omega(n)}$ of Rothvoß [9, Theorem 1] therefore gives $2^{\Omega(N)}$ for $\mathcal H_2(F_n)$. For the upper bound, Edmonds' description uses one inequality per odd vertex set, one per vertex, and one per edge [2, (1.3)]. There are at most $2^N+N+\binom N2$ inequalities, giving $2^{O(N)}$. $\square$

## 8. A connection with the completion budgets

The diagonal splitting of Lemma 5.1 gives a useful exact identity before convexification. For every $r>0$,

$$
\mathcal Q_r(G)=
\left\{
x:\ x_{ij}=(d_{iB}d_{jB})^{r/2}z_{ij}^{B},\
z^B\in\mathcal Q_r(G[B]),\
d_{iB}\ge0,\ \sum_{B\ni i}d_{iB}=1
\right\},
\tag{8.1}
$$

where $B$ is the unique block containing edge $ij$. The forward inclusion is (5.3), whose derivation does not use $r\ge2$. Conversely, choose a local realizing correlation matrix $R_B$ for each $z^B$, multiply it on both sides by the diagonal with entries $\sqrt{d_{iB}}$, and extend by zero. Their sum is a correlation matrix on $G$ with the required support and powered entries.

Recall the two completion problems from Paper I [1, §10]. A unit request prescribes an entry in $[-1,1]$ on every edge, symmetrically, leaving all other entries free. The adaptive budget $B_{\mathrm{ad}}(G)$ is the least trace bound for PSD completions of every such request, with the diagonal chosen after the request. The reserved budget $B_{\mathrm{res}}(G)$ is the least sum of a single nonnegative diagonal that allows PSD completion of every request. By [1, Theorem 10.1], the adaptive budget is

$$
B_{\mathrm{ad}}(G)=2\max_{d,z}
\sum_B\sum_{ij\in E(B)}\sqrt{d_{iB}d_{jB}}\,z_{ij}^B,
\qquad z^B\in\mathcal Q_1(G[B]).
\tag{8.2}
$$

Here the blocks remain coupled through the simplex constraints $\sum_{B\ni i}d_{iB}=1$ in (8.1).

For the reserved problem, let $\mathcal D(G)$ be the set of nonnegative diagonals that permit PSD completion of every unit edge request on $G$, so $B_{\mathrm{res}}(G)=\min_{d\in\mathcal D(G)}\sum_v d_v$.

**Theorem 8.1 (shared diagonal at cut vertices).** For any finite simple graph,

$$
d\in\mathcal D(G)
\quad\Longleftrightarrow\quad
d|_B\in\mathcal D(G[B])\quad\text{for every block }B.
\tag{8.3}
$$

Consequently, if $d^B$ ranges over the locally feasible reserved diagonals,

$$
B_{\mathrm{res}}(G)=
\min_{d^B\in\mathcal D(G[B])}
\sum_{v\in V}\max_{B\ni v}d_v^B.
\tag{8.4}
$$

**Proof.** For necessity in (8.3), extend any request on a block to the remaining edges, then restrict a global completion to the block. For sufficiency, take a request and choose local PSD completions with the common specified diagonal restrictions. At a cut vertex the two local Gram systems to be joined have the same squared norm at that vertex. If the norm is positive, identify the two lines by the isometry that maps one shared vector to the other, and place their orthogonal complements in mutually orthogonal subspaces. If the norm is zero, embed the two Gram systems in their orthogonal direct sum and assign the zero vector to the shared vertex. The joined Gram matrix preserves both local completions, their shared diagonal, and every prescribed edge. Iterate along the block tree. Cross-block entries not prescribed by the request are free. This proves (8.3). The same equivalence follows by applying Lemma 5.1 to the supported PSD test matrix in [1, Theorem 10.2] and summing the block inequalities.

Increasing a reserved diagonal coordinate preserves feasibility by adding nonnegative diagonal mass. Thus the coordinatewise maximum of any locally feasible family is feasible globally by (8.3). Conversely, a global feasible diagonal supplies its restrictions as a local family with the same coordinatewise maximum. The minima are attained as in Paper I. This proves (8.4). $\square$

The contrast is explicit: in (8.1) the normalized diagonal mass of a cut vertex must be partitioned among supported PSD matrices, whereas in (8.4) the same reserved mass can serve every local completion. For $P_4$, the three edge blocks each admit the reserved diagonal $(1,1)$; their common extension has trace four, not six.

The same restriction-and-gluing argument for reserved diagonals applies when a graph is the union of two induced pieces meeting on a clique. For any fixed request, their local Gram systems agree on the entire Gram matrix of the common clique. Isometrically identify the shared span and keep their remaining orthogonal complements orthogonal. The quadratic assignment identity does not extend in this way, as Proposition 5.3 shows.

## 9. Further directions

What compatibility data on a two-vertex separator would extend the block decomposition? Proposition 5.3 rules out a partition of the vertices alone. Explicit descriptions of $\mathcal H_2$ on two-connected blocks beyond triangles would also enlarge the class covered by the algorithm.

The equality criterion for complete bipartite graphs in Paper II [2, Corollary 6.1 and the paragraph following (6.2)], also obtained from Paper I [1, (11.11)], translates the Hadamard existence conjecture into the assertion $B_{\mathrm{ad}}(K_{4k,4k})=2(4k)^{3/2}$ for every positive integer $k$. The shared-diagonal formula (8.4) may also help study the ratio $B_{\mathrm{res}}/B_{\mathrm{ad}}$ raised in Paper I.

**Remark (exact semidefinite lifts).** The Lean formalization accompanying [12] proves that, for every $C>0$ and all sufficiently large even $n$, each exact real affine semidefinite lift of the perfect matching polytope of $K_n$ has matrix size greater than $n^C$. Intersecting the affine slice of a lift with a face equation and composing its projection preserve the matrix size. Proposition 7.4 therefore transfers this bound to $\mathcal H_2(F_n)$, and the edge-deletion face of Lemma 2.1 transfers it to $\mathcal H_2(K_N)$. Indeed, given $D>0$, take $C=D+1$. Since $N=3n$, one has $n^{D+1}>N^D$ once $n>3^D$. Thus both families require matrix size greater than $N^D$ for all sufficiently large even $n$.

## Appendix A. A quantitative estimate for the two prisms

For an orthonormal triple $E$, write $P_E$ for the orthogonal projector onto its span. Start with two triples $E,F$ forming a prism, so $\langle e_j,f_j\rangle=0$. Put $r_j=\|(I-P_E)f_j\|^2$ and $C=\sum_j r_j<1/2$. In column $j$ of $M=(\langle e_i,f_j\rangle)$, choose an entry of largest absolute value $q_j$. The diagonal is zero, so $q_j^2\ge(1-r_j)/2$. Two different columns have only one possible common nonzero row. The inner product of their projections onto $E$ has absolute value at most $\sqrt{r_jr_k}$, by orthogonality of $f_j,f_k$ and Cauchy–Schwarz on the residuals. If their largest entries lay in the same row, their absolute product would be at least $(1-C)/2>C/2\ge\sqrt{r_jr_k}$. Thus the three largest entries occupy distinct rows.

The other off-diagonal entry in column $j$, of absolute value $s_j$, lies in the row selected by a different column $k$. Hence $s_j^2q_k^2\le r_jr_k$. Since $q_k^2\ge(1-r_k)/2>r_j$, it follows that $s_j^2\le r_k$. Consequently $q_j^2=1-r_j-s_j^2\ge1-C$. Each line in $F$ makes an acute or zero angle with a line in $E$ whose sine is at most $\sqrt C$.

Return to $A,B,X$. Write $a=\|(I-P_A)P_B\|_F$, $b=\|(I-P_A)P_X\|_F$, so the loss is $L=a^2+b^2$. The two rank-three projectors satisfy $\|(I-P_B)P_A\|_F^2=3-\operatorname{tr}(P_AP_B)=a^2$. Inserting $P_A+(I-P_A)$ and using that a projector has operator norm one gives

$$
\|(I-P_B)P_X\|_F\le a+b.
$$

If $L\le5/43$, then $a^2\le L$ and $(a+b)^2\le2L<1/2$. Apply the one-prism estimate first to $B,X$ to choose a line of $B$ for $x_1$, then to $A,B$ to choose its palette line. The sines of the two angles with the intermediate line are bounded by $a+b$ and $a$, respectively.

Put $h=\sqrt2$. Expanding the square and using $2ab\le(14/27)a^2+(27/14)b^2$ and $h<99/70$ gives

$$
a^2+((1+h)a+hb)^2\le\frac{8126}{945}(a^2+b^2)
\le\frac{8126}{8127}<1.
$$

Indeed the coefficients of $a^2,b^2$ after the first estimate are $4+2h+(14/27)(2+h)$ and $2+(27/14)(2+h)$, both at most $8126/945$. It follows that $a+b<(\sqrt{1-a^2}-a)/\sqrt2=\sin(\pi/4-\arcsin a)$. The angle between the representative line and the palette line is at most the sum of the two angles, hence strictly less than $\pi/4$. Its squared overlap exceeds $1/2$. Uniqueness follows from Bessel’s inequality. $\square$

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, formalizing the results in Lean, and preparing the manuscript, while Claude (Anthropic) helped audit the proofs and review the text. The author remains responsible for the arguments, references, code, and presentation. No AI system is listed as an author.

## References

1. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Paper I, Preprint 1.0.1, 2026. [DOI](https://doi.org/10.5281/zenodo.24973117).
2. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Paper II, Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.24988172).
3. J. Agler, W. Helton, S. McCullough, and L. Rodman. Positive semidefinite matrices with a given sparsity pattern. *Linear Algebra and its Applications* **107** (1988), 101–149. [DOI](https://doi.org/10.1016/0024-3795(88)90240-6).
4. K. M. A. Chai. Three-by-three correlation matrices: its exact shape and a family of distributions. *Linear Algebra and its Applications* **458** (2014), 589–604. [DOI](https://doi.org/10.1016/j.laa.2014.06.039).

5. M. Laurent and S. Poljak. On the facial structure of the set of correlation matrices. *SIAM Journal on Matrix Analysis and Applications* **17** (1996), 530–547. [DOI](https://doi.org/10.1137/0617031).
6. C.-K. Li and B.-S. Tam. A note on extreme correlation matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 903–908. [DOI](https://doi.org/10.1137/S0895479892240683).
7. N. N. Vorob'ev. Consistent families of measures and their extensions. *Theory of Probability and Its Applications* **7** (1962), 147–163. [DOI](https://doi.org/10.1137/1107014).
8. M. W. Padberg and M. R. Rao. Odd minimum cut-sets and $b$-matchings. *Mathematics of Operations Research* **7** (1982), 67–80. [DOI](https://doi.org/10.1287/moor.7.1.67).
9. T. Rothvoß. The matching polytope has exponential extension complexity. *Journal of the ACM* **64** (2017), Article 41. [DOI](https://doi.org/10.1145/3127497).
10. R. Peeters. Orthogonal representations over finite fields and the chromatic number of graphs. *Combinatorica* **16** (1996), 417–431. [DOI](https://doi.org/10.1007/BF01261326).
11. D. Chawin and I. Haviv. Improved NP-hardness of approximation for orthogonality dimension and minrank. *SIAM Journal on Discrete Mathematics* **37**(4) (2023), 2670–2688. [DOI](https://doi.org/10.1137/23M155760X).

12. OpenAI. *Exponential PSD rank of positively shifted matching matrices*. Preprint, October 5, 2026. [Manuscript and sources](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026). [Lean theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/MatchingPSD/AffineLift.lean).

13. H.-J. Schmidt. Theory of ground states for classical Heisenberg spin systems III. arXiv:1707.06512v2 (2017). [Manuscript](https://arxiv.org/abs/1707.06512v2).

14. V. Guruswami and A. K. Sinop. Improved inapproximability results for maximum $k$-colorable subgraph. *Theory of Computing* **9**(11) (2013), 413–435. [DOI](https://doi.org/10.4086/toc.2013.v009a011).

15. P. Austrin, R. O'Donnell, L.-Y. Tan, and J. Wright. New NP-hardness results for 3-coloring and 2-to-1 label cover. *ACM Transactions on Computation Theory* **6**(1) (2014), Article 2, 1–20. [DOI](https://doi.org/10.1145/2537800).
