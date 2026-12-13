# Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID: 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
**Paper IV of Positive semidefinite completion and graph optimization**  
Formalization closure edition · December 11, 2026  
[DOI: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) · [Repository](https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV)

**2020 Mathematics Subject Classification.** Primary 05C50, 90C22; Secondary 05C70, 60C05, 68V20.

**Keywords.** Sparse positive semidefinite matrices; block decomposition; rational optimization; matching laws; Poisson bounds; formal verification.

## Abstract

Independent vertex allocations transfer local information on sparse semidefinite images across the blocks of a graph. Their first moments preserve signed quadratic objectives in expectation, while their matching moments compose probability laws with exact marginals and a Poisson product bound. Two locality statements follow: universal rationality is equivalent to universal rationality of every block, and the optimal Poisson retention factor is the minimum of the block factors, with an exact product description for different block exponents. The arithmetic statement records a consequence of the block-assignment identity of Paper III. An exact book oracle then gives polynomial-time rational optimization when every block is a book or triangle-free, and characterizes universal rationality on chordal graphs. The house has an integer-weight optimum of $20-12\sqrt2$, showing that excluding induced $K_4$ and gems is insufficient beyond the chordal class. A finite criterion at matching number at most two determines the square's retention curve, from $7/8$ to full retention at an exponent approximately $2.458$, and also gives the exact curves of $C_5$ and $K_{2,m}$. A finite full-retention threshold exists precisely for triangle-free graphs and is always at most four. A Lean companion verifies the proved results, including the graph locality theorems and the exact optimizer with a polynomial bound on binary running time.

## 1. Introduction

Two questions arise when sparse semidefinite coordinates are assembled across the blocks of a graph. Can a rational quadratic objective be optimized exactly, and how much of a powered coordinate vector can be retained as the marginals of a matching law satisfying a Poisson product bound? Both questions use the vertex budgets supplied by the PSD block decomposition. Independent choices at the vertices turn those budgets into a finite allocation: its first moments preserve signed objectives in expectation, while its matching moments compose local probability laws. This paper develops the resulting block calculations. Books determine the chordal rationality boundary, while the square determines an exact retention curve. The house supplies a further irrational obstruction, and reciprocal vertex proposals characterize when full retention is possible at a finite exponent.

Let $G$ be a finite simple graph. Use the normalized sparse correction set of Papers II and III:

$$
\begin{aligned}
\mathcal C(G)=\{Y=Y^T:{}&I+Y\succeq0,\ Y_{ii}=0,\\
&Y_{ij}=0\text{ for distinct nonadjacent }i,j\}.
\end{aligned}
$$

Write $\mathcal R(G)=I+\mathcal C(G)$ for the associated unit-diagonal correlation matrices. Thus $R=I+Y$ and $R_e=Y_e$ on each edge. For $r>0$, the powered images retain the notation of the preceding papers:

$$
\begin{aligned}
\mathcal Q_r(G)&=\{(|Y_e|^r)_{e\in E(G)}:Y\in\mathcal C(G)\}\\
&=\{(|R_e|^r)_{e\in E(G)}:R\in\mathcal R(G)\}.
\end{aligned}
$$

Write $\mathcal H_r(G)=\operatorname{conv}\mathcal Q_r(G)$ and

$$
\Phi_G(w)=\max_{R\in\mathcal R(G)}\sum_{e\in E(G)}w_eR_e^2.
$$

Call $G$ universally rational if $\Phi_G(w)$ is rational for every rational edge-weight vector $w$.

The support graph specifies the zero entries: a zero objective weight does not delete an edge. Throughout, a block means a graph-theoretic block containing at least one edge. Every bridge is a $K_2$ block, and isolated vertices are omitted from the block family $\mathcal B(G)$. A book is $B_m=K_2\vee\overline K_m$: its two adjacent vertices are its hubs and its independent vertices are its leaves. Thus $B_0=K_2$.

The matrices in $\mathcal R(G)$ are precisely the Gram matrices of orthonormal representations of $G$ in the convention of Lovász [13] and Lovász, Saks, and Schrijver [14]: the representing vectors have unit length, and distinct nonadjacent vertices receive orthogonal vectors. The ambient dimension is unrestricted, and adjacent vertices may also receive orthogonal vectors. This prescribed-zero condition places the Gram constructions in the classical theory of orthogonal representations.

A vector $z\ge0$ is Poisson-admissible if a law on matchings $M$ satisfies

$$
\Pr(e\in M)=z_e,\qquad
Z_M(a):=\mathbb E\prod_e(1+a_e\mathbf1_{e\in M})
\le\exp\left(\sum_ez_ea_e\right)
\quad(a\ge0).\tag{1.1}
$$

Let $\kappa_r(G)$ be the largest $t\in[0,1]$ such that $tx$ is Poisson-admissible for every $x\in\mathcal Q_r(G)$. Lemma 2.5 proves that this largest factor exists. The two uses of allocation lead to the following locality statements.

**Main Theorem A (two block locality statements; Proposition 2.7 and Theorem 2.8).** A graph is universally rational if and only if all its blocks are universally rational. For arbitrary real exponents $r_B\ge2$, the universally admissible block retention factors are exactly

$$
\prod_{B\in\mathcal B(G)}[0,\kappa_{r_B}(B)].
$$

In particular, $\kappa_r(G)=\min_B\kappa_r(B)$ for a common exponent $r\ge2$, with value one for an edgeless graph. The rationality equivalence is a consequence of the block-assignment identity from Paper III [3], recorded here together with its proof. The matching assertion uses the same vertex budgets and the product expansion of the allocation law.

**Main Theorem B (rational optimization and its boundary; Theorems 3.4–3.5 and Proposition 3.6).** If every block is a book or triangle-free, every rational quadratic objective can be optimized in polynomial time with a rational optimal squared-coordinate vector. For a chordal graph, universal rationality is equivalent to every block being a book, or equivalently to the absence of induced $K_4$ and gems. Beyond chordal graphs, the house has an integer-weight objective with exact optimum $20-12\sqrt2$ despite containing neither obstruction.

**Main Theorem C (exact local laws and finite thresholds; Theorems 4.6–4.7 and Propositions 4.8 and 5.1).** The square has sharp quadratic retention factor $7/8$. For every $r\ge2$,

$$
\kappa_r(C_4)=\min_{0\le y\le1/2}
\left[(1-2y+2y^2)^{2/r}+y^{2/r}\right]^{r/2}.
$$

This factor increases strictly until a unique full-retention threshold $r_0\approx2.458$. The pentagon has factor one for every $r\ge2$, and each $K_{2,m}$ with $m\ge2$ has the square's curve. More generally, a graph has a finite full-retention threshold if and only if it is triangle-free; that threshold is at most four and is the maximum of its block thresholds.

Section 2 gives the allocation construction and both locality statements. Section 3 supplies the rational block oracle and the irrational obstructions. Sections 4 and 5 determine local matching laws and assemble their global consequences. Corollary 5.3 illustrates the two uses on the same graph class, and Table 1 records the local inputs. The formal companion and the remaining questions follow in Sections 6 and 7.

### 1.1. Relation to the series and earlier work

Paper I, *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*, studies compatible diagonal reserves and attained duality. Paper II, *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*, identifies the quadratic convexified image of a triangle-free sparse PSD cone with its matching polytope. Paper III, *Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity*, classifies geometric behavior, proves a block decomposition, and establishes exact optimization and hardness results [1–3]. The present paper uses this block structure for rational optimization and for the matching laws studied in the Poisson series [12].

The quadratic book problem is a structured biquadratic optimization over two unit spheres. Ling, Nie, Qi, and Ye [9] study general biquadratic optimization and tractable special cases. Their Theorem 3.3(ii) assumes that one variable group occurs only through squares. The term $c(u^Tv)^2$ used here contains mixed products in both groups when $c\ne0$; Lemma 3.1 exploits the diagonal quadratic terms and this coupling. Yang and Yang [11, Theorems 2.1–2.2] establish equivalence with a bilinear semidefinite formulation under sign assumptions and develop approximation methods in their Section 3. The local result here is a two-coordinate maximizer together with its rational triangular reconstruction.

Contention resolution schemes provide a related framework for constructing feasible random sets from independent samples. Feige and Vondrák [15] give fair conditional retention for contention over one item, and Chekuri, Vondrák, and Zenklusen [16] develop a general framework and composition rules for several constraints. For bipartite matchings, Bruggmann and Zenklusen [17] determine the optimal balance among monotone schemes; Nuti and Vondrák [18] obtain stronger marginal guarantees with nonmonotone schemes.

The balance of a contention resolution scheme controls each element's conditional survival probability. The requirement in (1.1) specifies the output marginals and bounds the generating function at those same marginals for every nonnegative activity vector. Independent thinning converts marginal lower bounds into exact marginals, while the product comparison requires an additional joint estimate. The composition theorem is formulated for matching laws carrying this simultaneous estimate.

## 2. Block allocation and exact locality

Let $\mathcal B$ be a finite family of subgraphs, possibly with shared edges. Assign nonnegative numbers $\alpha_{vB}$, setting $\alpha_{vB}=0$ when $v\notin V(B)$, such that

$$
\sum_{B\ni v}\alpha_{vB}\le1.
$$

Independently for each vertex $v$, choose a label $C_v=B$ with probability $\alpha_{vB}$, or choose no block with the remaining probability. For $e=uv\in B$, let

$$
K_{eB}=\mathbf1_{\{C_u=C_v=B\}}.
$$

**Lemma 2.1 (allocation moments).** The first moment is

$$
\mathbb E K_{eB}=\alpha_{uB}\alpha_{vB}.
$$

If $F$ is a matching and $\phi(e)$ chooses an available block for each $e\in F$, then

$$
\mathbb E\prod_{e\in F}K_{e,\phi(e)}
=\prod_{e=uv\in F}\alpha_{u,\phi(e)}\alpha_{v,\phi(e)}.\tag{2.1}
$$

**Proof.** A matching has pairwise disjoint endpoint sets. All vertex choices in the product are therefore distinct independent random variables. Each endpoint contributes its prescribed label probability. The first-moment formula is the one-edge case. $\square$

### 2.1. Deterministic selection

Choose local supported Gram matrices and retain $S_B=\{v\in V(B):C_v=B\}$. The retained vertex sets are disjoint. Taking the direct sum of their Gram realizations and adding independent unit vectors for every unused vertex produces a valid global matrix for every assignment, including assignments of probability zero.

The first-moment identity expresses the desired scaled local vector as the expectation of these realizable vectors. For any real objective coefficients, some assignment has value at least its expectation. No positivity condition on the objective is needed. This is the deterministic use of Lemma 2.1.

### 2.2. Composition of matching laws

Suppose each block samples a matching $M_B$ satisfying (1.1) with marginal vector $m^B$. These local samples are independent across blocks and independent of all vertex labels. Retain $uv\in M_B$ when $C_u=C_v=B$, and take the union of the retained edges.

**Theorem 2.2 (categorical composition).** The output is a matching, satisfies (1.1), and has exact marginals

$$
z_{uv}=\sum_{B\ni uv}\alpha_{uB}\alpha_{vB}m^B_{uv}.\tag{2.2}
$$

**Proof.** A vertex chooses at most one block, and the selected edges inside that block form a matching. An edge shared by several blocks has disjoint possible origins, giving (2.2).

For the product bound, first fix all local matchings. Regard a candidate edge together with its block label as one object. Candidates in the same block have disjoint endpoint sets. A set of candidates with a vertex demanded by different block labels cannot survive. Every compatible set survives with probability equal to the product of its endpoint probabilities, by independence. Thus all inclusion probabilities are at most the products of the individual candidate probabilities. Expanding the finite product gives

$$
\mathbb E_C\prod_{e\text{ retained}}(1+a_e)
\le\prod_B\prod_{e=uv\in M_B}(1+\alpha_{uB}\alpha_{vB}a_e).
$$

The projection from retained labeled candidates to original edges is injective: two different labels for the same edge cannot both be selected. Averaging the displayed inequality over the independent local laws factors its right side into local generating polynomials. Applying their bounds yields

$$
\prod_B\exp\left(\sum_{e=uv\in B}m_e^B\alpha_{uB}\alpha_{vB}a_e\right)
=\exp\left(\sum_ez_ea_e\right).
$$

This proves (1.1). $\square$

The local laws constructed below on graphs of matching number at most two satisfy the homogeneous inequalities

$$
\mathbb E\sum_{\substack{F\subseteq M\\|F|=k}}\prod_{e\in F}a_e
\le\frac1{k!}\left(\sum_e z_ea_e\right)^k
\qquad(k\ge0,\ a\ge0).\tag{2.3}
$$

Corollary 2.3 preserves these inequalities under the same composition. Condition (1.1) itself allows positive correlations: the uniform law on the two perfect matchings of $C_4$ satisfies it, although an opposite pair has probability $1/2$ and marginal product $1/4$.

**Corollary 2.3 (homogeneous composition).** If every local law satisfies (2.3), then so does the output of Theorem 2.2.

**Proof.** Before evaluating the activities, the candidate expansion in the proof of Theorem 2.2 gives the coefficientwise polynomial comparison

$$
Z_M(a)\le_{\mathrm{coef}}\prod_B Z_{M_B}((\alpha_{uB}\alpha_{vB}a_{uv})_{uv}).
$$

Each coefficient on the left sums compatible surviving origins; the right side includes these terms and additional nonnegative terms. Substitute $a\mapsto\tau a$ and compare the coefficient of $\tau^k$. Write $\mu_B=\sum_{uv}m^B_{uv}\alpha_{uB}\alpha_{vB}a_{uv}$. The local bounds and the multinomial identity give

$$
[\tau^k]Z_M(\tau a)
\le\sum_{\sum_B k_B=k}\prod_B\frac{\mu_B^{k_B}}{k_B!}
=\frac{(\sum_B\mu_B)^k}{k!}.
$$

By (2.2), $\sum_B\mu_B=\sum_ez_ea_e$. $\square$

The conditional candidate step also follows from closure of negative association under independent unions and increasing functions on disjoint coordinate sets [10]. Averaging the local outcomes uses their generating functions.

**Example 2.4 (the admissible marginal set need not be convex).** Label the edges of a four-cycle cyclically by $0,1,2,3$. Each deterministic perfect matching is Poisson-admissible: for its incidence vector $x$,

$$
\prod_{e:x_e=1}(1+a_e)\le \exp\!\left(\sum_e x_ea_e\right)
\qquad(a\ge0).
$$

Nevertheless, the convex combination

$$
z=\tfrac34(1,0,1,0)+\tfrac14(0,1,0,1)
 =(\tfrac34,\tfrac14,\tfrac34,\tfrac14)
$$

is not Poisson-admissible. Any matching law with these marginals has expected size two. Since every matching of the four-cycle has size at most two, the law must be supported on its two perfect matchings, with masses $3/4$ and $1/4$. Set $a_1=a_3=4t$ and $a_0=a_2=0$, where $t\ge0$. The claimed product bound would give

$$
1+2t+4t^2\le e^{2t}.
$$

Subtracting $1+2t$, dividing by $t^2$, and letting $t\downarrow0$ would give $4\le2$, a contradiction. Thus no law with this marginal vector can satisfy the product bound. This establishes nonconvexity of the set of admissible marginal vectors, as well as failure of the displayed mixture. Categorical composition is therefore a distinct closure operation.

### 2.3. Closure and PSD budgets

Let $\mathcal P(G)$ denote the set of Poisson-admissible marginal vectors defined by (1.1). For a real exponent $r>0$, define

$$
\mathcal A_r(G)
 =\{t\in[0,1]:t\mathcal Q_r(G)\subseteq\mathcal P(G)\},
\qquad
\kappa_r(G)=\sup\mathcal A_r(G).
\tag{2.4}
$$

The set $\mathcal Q_r(G)$ is the powered image before convexification. Every edge belongs to exactly one block.

**Lemma 2.5 (closure, thinning, and attained retention).** For every finite simple graph $G$, the set $\mathcal P(G)$ is compact and downward closed within the nonnegative orthant in the coordinatewise order. Restriction of a Poisson matching law to any edge subgraph preserves its product bound and its marginals on the retained edges. For every $r>0$,

$$
\mathcal A_r(G)=[0,\kappa_r(G)].
$$

If $G$ is edgeless, then $\kappa_r(G)=1$.

**Proof.** Write $\mathcal M(G)$ for the finite set of matchings, including the empty matching. Suppose $z^{(n)}\in\mathcal P(G)$ and $z^{(n)}\to z$. Choose a law $\mu_n$ for each $z^{(n)}$. The probability simplex on $\mathcal M(G)$ is compact, so some subsequence of these laws converges to a probability law $\mu$. Exact marginals pass to the limit because each marginal is a finite sum of masses. For every fixed $a\ge0$, the generating function is also a finite sum, and hence

$$
Z_\mu(a)=\lim_n Z_{\mu_n}(a)
\le \lim_n\exp\!\left(\sum_ez_e^{(n)}a_e\right)
=\exp\!\left(\sum_ez_ea_e\right)
$$

along the chosen subsequence. Thus $z\in\mathcal P(G)$. Since every marginal lies in $[0,1]$, the set $\mathcal P(G)$ is compact.

For downward closure, let $0\le y\le z$ and let $M$ have a Poisson law with marginals $z$. Independently retain each edge of $M$ with probability

$$
\theta_e=\begin{cases}y_e/z_e,&z_e>0,\\0,&z_e=0.\end{cases}
$$

The retained set $M'$ is a matching, has marginals $y$, and satisfies

$$
Z_{M'}(a)=Z_M((\theta_ea_e)_e)
\le\exp\!\left(\sum_ez_e\theta_ea_e\right)
=\exp\!\left(\sum_ey_ea_e\right).
$$

The zero-marginal case uses $y_e=0$ and entails no division. Restriction is the special case $\theta_e\in\{0,1\}$, or follows by setting the omitted activities to zero.

The empty matching realizes zero marginals, so $0\in\mathcal A_r(G)$. Downward closure makes $\mathcal A_r(G)$ an initial interval. For each fixed $x\in\mathcal Q_r(G)$, the set of $t\in[0,1]$ with $tx\in\mathcal P(G)$ is closed. Intersecting these closed sets over all $x$ shows that $\mathcal A_r(G)$ is closed. It therefore contains its supremum and equals the stated interval. When $G$ is edgeless, its edge-coordinate space has one vector and the empty matching realizes it for every $t\in[0,1]$. $\square$

**Lemma 2.6 (PSD splitting and the heterogeneous exponent adapter).** Let $G$ be a finite simple graph, let $R\in\mathcal R(G)$, and let $\mathcal B(G)$ be its graph-theoretic blocks containing an edge. Each edge belongs to exactly one of these blocks. There are PSD matrices $M^B$, each supported on $B$, and a nonnegative diagonal matrix $D$, such that

$$
R=D+\sum_{B\in\mathcal B(G)}\operatorname{embed}_B M^B,
\qquad
d_{vB}:=(M^B)_{vv}\ge0,
\qquad
\sum_{B\ni v}d_{vB}\le1.
\tag{2.5}
$$

For each block there is a supported correlation matrix $R^B\in\mathcal R(B)$ with

$$
R_{uv}=\sqrt{d_{uB}d_{vB}}\,R^B_{uv}
\qquad(uv\in E(B)).
$$

Given any real exponents $r_B\ge2$, set $\alpha_{vB}=d_{vB}^{r_B/2}$ for $v\in V(B)$, and set $\alpha_{vB}=0$ otherwise. Then

$$
\sum_B\alpha_{vB}\le1,
\qquad
|R_{uv}|^{r_B}
 =\alpha_{uB}\alpha_{vB}|R^B_{uv}|^{r_B}
\qquad(uv\in E(B)).
\tag{2.6}
$$

**Proof.** The splitting argument also covers singular pieces. Work one connected component at a time. If a component has more than one block, choose a leaf block $B$, write $v$ for its unique cut vertex, and put $U=V(B)\setminus\{v\}$. There are no edges from $U$ to vertices outside $B$. With those other vertices indexed by $W$, the current PSD matrix therefore has the form

$$
\begin{pmatrix}
A&b&0\\
b^T&d&c^T\\
0&c&C
\end{pmatrix}
$$

in the order $U,v,W$. Positive semidefiniteness implies $b\in\operatorname{range}A$: every vector in $\ker A$ must be orthogonal to $b$, as follows by varying the cut-vertex coordinate in the quadratic form. Choose $u$ with $Au=b$. The leaf piece

$$
M^B=\begin{pmatrix}A&b\\b^T&b^Tu\end{pmatrix}
$$

is PSD, because its quadratic form at $(x,t)$ is $(x+tu)^TA(x+tu)$. After subtracting this piece, the remaining matrix on $v,W$ is PSD: its quadratic form at $(t,w)$ is the original quadratic form at $(-tu,t,w)$. This preserves every edge entry on its respective side and splits the diagonal at $v$ into nonnegative parts. The argument also covers $A=0$, when positive semidefiniteness forces $b=0$ and one may take $u=0$.

Remove $U$ and repeat. A remaining component with one block becomes its final PSD piece. Any remaining isolated diagonal entries form $D$. The finite iteration proves (2.5), including the diagonal budget bounds, because the original diagonal entries are one.

For normalization, the PSD inequality

$$
|M^B_{uv}|^2\le d_{uB}d_{vB}
$$

shows that a zero diagonal entry forces the corresponding row and column to vanish. Normalize a Gram vector at each vertex with positive diagonal mass to unit length. At each zero-diagonal vertex, insert a new unit vector orthogonal to all normalized vectors and to all other inserted vectors. The resulting matrix belongs to $\mathcal R(B)$, and the displayed factorization of the edge entries holds even when a diagonal mass is zero. Unique ownership of each edge identifies its entry in $M^B$ with its entry in $R$.

Finally, (2.5) gives $0\le d_{vB}\le1$. Since $r_B/2\ge1$,

$$
0\le d_{vB}^{r_B/2}\le d_{vB}.
$$

Summing this inequality proves the categorical budget bound, and raising the absolute-value factorization to the positive real power $r_B$ proves (2.6). $\square$

### 2.4. The two locality statements

Equation (2.6) supplies the vertex budgets for both constructions above. First moments transfer signed objectives; matching moments transfer exact marginals and the product bound.

**Block assignment.** The first-moment construction recovers the block-assignment identity proved in Paper III [3]:

$$
\Phi_G(w)=
\max_{\substack{S_B\subseteq V(B)\text{ for every block }B\\
S_B\cap S_{B'}=\varnothing\ (B\ne B')}}
\sum_B\Phi_{B[S_B]}(w|_{E(B[S_B])}).\tag{2.7}
$$

Here an empty or one-vertex induced graph has value zero. To recall why the identity is valid for signed weights, split an arbitrary feasible matrix into its block pieces and normalize them as above. Independent vertex allocations produce feasible direct sums whose expected squared-coordinate vector is the original one. Some allocation has objective at least that expectation, and its selected principal matrices have value at most the corresponding right-side terms. Conversely, optimal matrices on pairwise disjoint selected vertex sets can be combined by direct sum, with independent unit vectors on all unused vertices. This realizes every candidate on the right. No sign condition enters either direction.

**Proposition 2.7 (locality of universal rationality).** A finite simple graph $G$ is universally rational if and only if every block $B\in\mathcal B(G)$ is universally rational.

**Proof.** Universal rationality is hereditary under induced subgraphs. Indeed, let $H=G[S]$ and extend a rational objective on $E(H)$ by zero on all other edges. Restricting a feasible correlation matrix to $S$ gives one inequality between the two optima; extending a feasible matrix on $H$ by an identity matrix on $V(G)\setminus S$ gives the reverse inequality. The optima are therefore equal. Since each block is induced, universal rationality of $G$ implies that of every block.

Conversely, suppose every block is universally rational. Each induced subgraph $B[S_B]$ is then universally rational by the same argument. For a rational objective, every term on the right side of (2.7) is rational. There are only finitely many allocations, so their maximum is rational. If $G$ is edgeless, the optimum is zero and the block condition is vacuous. $\square$

The second locality statement uses the matching moments of the same allocation.

**Theorem 2.8 (exact blockwise retention region).** Let $G$ be any finite simple graph, and let $\mathcal B(G)$ be its graph-theoretic blocks containing an edge. Each edge of $G$ belongs to exactly one of these blocks. Assign a real exponent $r_B\ge2$ to every block $B\in\mathcal B(G)$. The set of factor vectors $t=(t_B)_{B\in\mathcal B(G)}\in[0,1]^{\mathcal B(G)}$ for which, for every $R\in\mathcal R(G)$, the target

$$
z_{uv}=t_B|R_{uv}|^{r_B}
\qquad(uv\in E(B))
$$

is Poisson-admissible is exactly

$$
\prod_{B\in\mathcal B(G)}[0,\kappa_{r_B}(B)].
\tag{2.8}
$$

**Proof.** Suppose $0\le t_B\le\kappa_{r_B}(B)$ for every block. Fix $R\in\mathcal R(G)$, and use Lemma 2.6 to obtain normalized local matrices $R^B$ and categorical budgets $\alpha_{vB}$. By Lemma 2.5, each endpoint $\kappa_{r_B}(B)$ is admissible. Thus there is a local Poisson matching law with exact marginals

$$
m^B_{uv}=t_B|R^B_{uv}|^{r_B}.
$$

Apply Theorem 2.2 to independent local laws and the budgets $\alpha$. Because an edge has one block of origin, its resulting marginal is

$$
\alpha_{uB}\alpha_{vB}m^B_{uv}
=t_B|R_{uv}|^{r_B}.
$$

The constructed law satisfies the product bound, proving sufficiency for each matrix, including matrices whose pieces have zero diagonal masses.

For necessity, fix a block $B$ and an arbitrary matrix $T\in\mathcal R(B)$. Extend it to $V(G)$ by the direct sum of $T$ on $V(B)$ and the identity matrix on the other vertices. This extension belongs to $\mathcal R(G)$. Every edge outside $B$ has zero matrix entry: entries between the two vertex sets are zero, entries between distinct new vertices are zero, and entries on pairs inside $V(B)$ that are not edges of $B$ are zero by the support condition on $T$. Consequently the assumed global property gives a matching law whose marginals on $E(B)$ are $t_B|T_e|^{r_B}$. Restrict the sampled matching to $E(B)$, and set all other activities to zero in its product bound. This yields the local Poisson property for every $T\in\mathcal R(B)$, so $t_B\in\mathcal A_{r_B}(B)=[0,\kappa_{r_B}(B)]$.

When there are no blocks containing an edge, the factor vector is the unique vector indexed by the empty set; both sides of (2.8) consist of that vector. $\square$

**Corollary 2.9 (exact locality of the uniform constant).** For every finite simple graph $G$ and every real $r\ge2$,

$$
\ \kappa_r(G)=\min_{B\in\mathcal B(G)}\kappa_r(B)\ ,
\tag{2.9}
$$

where the minimum over the empty family is defined to be one.

**Proof.** Apply Theorem 2.8 with every exponent equal to $r$ and every retention factor equal to $t$. The universally admissible factors are precisely those in all intervals $[0,\kappa_r(B)]$. Lemma 2.5 identifies their right endpoint with $\kappa_r(G)$. $\square$

The lower bound on the exponents is substantive. On a path with two edges, take its two leaf vectors to be orthonormal and its central vector to be their normalized sum. Both edge magnitudes are $1/\sqrt2$. For $0<r<2$, their powered sum is $2^{1-r/2}>1$, whereas a matching of this path contains at most one edge. Full retention therefore fails, although each individual bridge has retention constant one. Theorem 2.8 is stated for the range in which the diagonal budgets remain categorical budgets.

If the local laws also satisfy (2.3), Corollary 2.3 preserves those homogeneous bounds. This additional local property is used in Corollary 5.3.

The splitting and factorization in Lemma 2.6 use graph blocks and their unique edge ownership. With several PSD pieces contributing to the same edge, the edge entry is a sum before taking its absolute power, so (2.6) is not supplied by that decomposition.

For a graph obtained by joining a book $B_m$, $m\ge1$, and a square at one vertex, a vertex allocation assigns the shared vertex to at most one of those blocks. The same choices therefore give the allocation states used in exact optimization and the compatible edge sets used in a matching law. The local calculations below give quadratic block factors $1/3$ and $7/8$, respectively. The full blockwise region is their product of intervals, while the uniform graph factor is $1/3$. Universal rationality follows from the two local oracles. This example also explains why a uniform factor can conceal information retained by the blockwise statement.

## 3. Rational optimization and irrational obstructions

### 3.1. Two-coordinate support

The book oracle rests on a support reduction. The argument applies to coefficients of either sign. It preserves one eigenvalue while improving a linear objective; global optimality supplies the final comparison.

**Lemma 3.1 (two-coordinate support).** Let $n\ge1$, let $D_a=\operatorname{diag}(a_1,\ldots,a_n)$ and $D_b=\operatorname{diag}(b_1,\ldots,b_n)$ be real diagonal matrices, and let $c\in\mathbb R$. The maximum

$$
\Psi(D_a,D_b,c)=\max_{\|u\|=\|v\|=1}
\bigl(u^TD_a u+v^TD_b v+c(u^Tv)^2\bigr)\tag{3.1}
$$

has a maximizing pair for which $|\operatorname{supp}u\cup\operatorname{supp}v|\le2$.

**Proof.** Compactness gives a maximizing pair. If $n=1$, the assertion is immediate. If $c=0$, choose $u$ and $v$ separately among the coordinate vectors maximizing the corresponding diagonal entries. Hence assume $n\ge2$ and $c\ne0$.

First suppose the entries $b_i$ are distinct. Take a global maximizer $(u,v)$. For this fixed $u$, the vector $v$ must be a unit eigenvector for the largest eigenvalue $\mu$ of

$$
M=D_b+cuu^T.
$$

The optimal value is therefore $u^TD_a u+\mu$. Put $\eta=u^Tv$. The eigenvector equation is

$$
(\mu-b_i)v_i=cu_i\eta\qquad(1\le i\le n).
$$

Suppose first that $\mu\notin\{b_1,\ldots,b_n\}$. In this case $\eta\ne0$, since otherwise the displayed equation would force $v=0$. Taking the inner product with $u$ after solving for $v_i$ gives

$$
\sum_i p_i=1,\qquad
\sum_i\frac{p_i}{\mu-b_i}=\frac1c,\qquad p_i=u_i^2\ge0.\tag{3.2}
$$

Keep $\mu$ fixed and maximize $\sum_i a_i p_i$ over the polytope defined by (3.2). This polytope is nonempty and compact. An extreme maximizer $p'$ has at most two positive coordinates: if three coordinates were positive, a nonzero vector supported on those coordinates could annihilate both equality rows, and sufficiently small perturbations in both directions would contradict extremality.

Define

$$
u'_i=\sqrt{p'_i},\qquad
w=(\mu I-D_b)^{-1}u',\qquad v'=\frac{w}{\|w\|}.
$$

The vector $w$ is nonzero, and (3.2) yields $c\,u'^Tw=1$. Consequently

$$
(D_b+cu'u'^T)w=D_b w+u'=\mu w.
$$

Both $u'$ and $v'$ are supported on the at most two positive coordinates of $p'$, and

$$
u'^TD_a u'+v'^TD_b v'+c(u'^Tv')^2
=\sum_i a_i p'_i+\mu
\ge u^TD_a u+\mu.
$$

The new pair is feasible for (3.1), whose global maximum is the rightmost expression. Thus equality holds and $(u',v')$ is a global maximizer.

Now suppose $\mu=b_j$. If $\eta\ne0$, coordinate $j$ of the eigenvector equation gives $u_j=0$. If $\eta=0$, that equation gives $(D_b-b_jI)v=0$; distinctness of the $b_i$ implies $v=\pm e_j$, and again $u_j=0$. Choose $i\ne j$ maximizing $a_i$ among the remaining indices. Then

$$
e_i^TD_a e_i+e_j^TD_b e_j+c(e_i^Te_j)^2
=a_i+b_j\ge u^TD_a u+\mu.
$$

Feasibility and global optimality again force equality. This gives a maximizer supported on $\{i,j\}$.

Finally, allow repeated entries of $D_b$. Let $\Psi_2(D_a,D_b,c)$ denote the maximum in (3.1) restricted to pairs with union of supports of size at most two. The restricted feasible set is a finite union of compact sets. For either the unrestricted or restricted maximum, replacing $D_b$ by $\widetilde D_b$ changes the value by at most

$$
\max_i|b_i-\widetilde b_i|,
$$

because $\|v\|=1$. Approximate $D_b$ by diagonal matrices with distinct entries. The equality $\Psi=\Psi_2$ just proved passes to the limit, and the restricted maximum is attained. $\square$

The diagonal-coupling extension, with $c(u^TD_0v)^2$ in place of $c(u^Tv)^2$, is stated and proved in Lemma C.1. It supplies the finite-branch reduction for the house.

### 3.2. An exact rational book oracle

Write the hubs of $B_m$ as $x,y$ and its leaves as $1,\ldots,m$. Give the edges $xi$, $yi$, and $xy$ weights $a_i$, $b_i$, and $c$, respectively. In every supported Gram representation, the leaf vectors are orthonormal. The residual parts of the two hub vectors span a space of dimension at most two. Choosing an orthonormal basis in that residual space gives the exact representation

$$
\Phi_{B_m}(a,b,c)=\Psi(D_a,D_b,c),
\qquad
D_a=\operatorname{diag}(a_1,\ldots,a_m,0,0),\quad
D_b=\operatorname{diag}(b_1,\ldots,b_m,0,0).
$$

Conversely, any unit vectors $u,v\in\mathbb R^{m+2}$, together with the first $m$ standard basis vectors as leaves, give a supported Gram representation of the book. Thus the two additional coordinates are actual residual directions in this equivalence. In particular, $m=0$ gives a two-dimensional problem; the bridge has value $\max(0,c)$.

Let

$$
\mathcal E_3=
\left\{(r,s,t):
\begin{pmatrix}1&r&s\\r&1&t\\s&t&1\end{pmatrix}\succeq0\right\},
\qquad
h(\alpha,\beta,\gamma)=\max_{(r,s,t)\in\mathcal E_3}
(\alpha r+\beta s+\gamma t).
$$

**Proposition 3.2 (rational book oracle and reconstruction).** Extend $a,b$ by two zero entries. For every $m\ge0$ and every real choice of coefficients,

$$
\Phi_{B_m}(a,b,c)
=\max_{1\le i<j\le m+2}
\frac{a_i+a_j+b_i+b_j+c+h(a_i-a_j,b_i-b_j,c)}2.\tag{3.3}
$$

For rational input, the value and a maximizing vector in $\mathcal Q_2(B_m)\cap\mathbb Q^{E(B_m)}$ are computable using $\binom{m+2}{2}$ fixed-size rational oracle calls and polynomial bit time.

**Proof.** On the coordinate plane indexed by $i,j$, write

$$
u=(\cos\theta,\sin\theta),\qquad
v=(\cos\phi,\sin\phi).
$$

The objective is

$$
\frac{a_i+a_j+b_i+b_j+c
+(a_i-a_j)\cos(2\theta)
+(b_i-b_j)\cos(2\phi)
+c\cos(2\theta-2\phi)}2.
$$

The three correlations in this expression form a point of $\mathcal E_3$ with a planar Gram representation. Every linear objective on $\mathcal E_3$ has such a maximizer. To verify this and record the exact arithmetic used here, choose two unit vectors with inner product $t$. Maximizing the inner product of a third unit vector with their linear combination gives

$$
h(\alpha,\beta,\gamma)
=\max_{-1\le t\le1}
\left(\sqrt{\alpha^2+\beta^2+2\alpha\beta t}+\gamma t\right).\tag{3.4}
$$

The maximizing third vector can be chosen in the same plane, including when the linear combination vanishes. The corresponding three-spin Heisenberg ground-state problem is treated by Schmidt [20, Section III, equations (61) and (65)–(67)]; reversing the coupling signs gives this support-function formulation. Paper III [3] uses the same $3\times3$ elliptope calculation. The derivation is included here to cover zero coefficients and ties and to give an explicit rational reconstruction.

For completeness, (3.4) has the following finite rational oracle. Its endpoint candidates are

$$
(t,H)=(-1,|\alpha-\beta|-\gamma),\qquad
(t,H)=(1,|\alpha+\beta|+\gamma).
$$

If $\alpha\beta\gamma<0$, also form

$$
t_*=
\frac{(\alpha\beta/\gamma)^2-\alpha^2-\beta^2}{2\alpha\beta}.
$$

When $t_*\in[-1,1]$, include the candidate

$$
\left(t_*,
-\frac{\alpha\beta}{2\gamma}
-\frac{\gamma(\alpha^2+\beta^2)}{2\alpha\beta}\right).
$$

These exhaust the possibilities: an interior maximum with $\alpha\beta\gamma\ne0$ satisfies

$$
\frac{\alpha\beta}{\sqrt{\alpha^2+\beta^2+2\alpha\beta t}}+\gamma=0,
$$

which requires $\alpha\beta\gamma<0$ and gives $t=t_*$. If any coefficient in that product is zero, an endpoint suffices. Select a candidate of largest value $H$, and set $\sigma=H-\gamma t\ge0$. If $\sigma>0$, put

$$
r=\frac{\alpha+\beta t}{\sigma},\qquad
s=\frac{\beta+\alpha t}{\sigma}.
$$

If $\sigma=0$, put $r=1$ and $s=t$. In either case $(r,s,t)$ is an optimal planar point of $\mathcal E_3$. Indeed, for unit vectors $Y,Z$ with $Y^TZ=t$, take $X=(\alpha Y+\beta Z)/\sigma$ when $\sigma>0$ and $X=Y$ when $\sigma=0$. These are the correlations $r=X^TY$, $s=X^TZ$, and $t=Y^TZ$. All displayed numbers are rational when the input is rational.

Conversely, rotate a planar realization of $(r,s,t)$ so that $X=(1,0)$, and write the arguments of $Y,Z$ as $2\theta,2\phi$. The corresponding half-angle vectors $u,v$ realize the value in (3.3). Lemma 3.1 shows that some coordinate pair attains the unrestricted book optimum, proving the formula.

For a maximizing pair $i<j$ and its rational planar maximizer $(r,s,t)$, the optimal squared coordinates are

$$
\begin{aligned}
z_{xi}&=(1+r)/2,&z_{xj}&=(1-r)/2,\\
z_{yi}&=(1+s)/2,&z_{yj}&=(1-s)/2,\\
z_{xy}&=(1+t)/2.
\end{aligned}\tag{3.5}
$$

Set the other hub–leaf squares to zero and omit every coordinate involving a dummy leaf. The half-angle realization proves that this vector lies in $\mathcal Q_2(B_m)$ itself. The Gram entries need not be rational; the claimed rational output consists of their squares.

Each candidate requires a bounded number of rational arithmetic operations, sign tests, and comparisons. Numerator and denominator lengths remain bounded by a constant times the input coefficient length. Taking the maximum over $\binom{m+2}{2}$ candidates therefore takes polynomial bit time, with no approximation parameter. $\square$

For example, $B_1$ with $(a_1,b_1,c)=(1,1,-1)$ has value $5/4$ and optimal squares $(3/4,3/4,1/4)$. On the diamond $B_2$, the weights $a=(1,0)$, $b=(0,1)$, and $c=1$ give value $9/4$, hub–leaf squares $(3/4,1/4)$ and $(1/4,3/4)$, and central square $3/4$.

### 3.3. The convex hull and a lift by matrices of order three

For $1\le i<j\le m+2$, let $L_{ij}:\mathcal E_3\to\mathbb R^{E(B_m)}$ be the affine map defined by (3.5), with the same zero and dummy-coordinate conventions.

**Proposition 3.3 (affine elliptope hull and semidefinite lift).** The quadratic convexified image of a book is

$$
\mathcal H_2(B_m)
=\operatorname{conv}\left(
\bigcup_{1\le i<j\le m+2}L_{ij}(\mathcal E_3)
\right).\tag{3.6}
$$

It has an explicit semidefinite lift with $\binom{m+2}{2}$ positive semidefinite blocks of order three and $O(m^2)$ scalar variables as $m\to\infty$.

**Proof.** Every rank-at-most-two point of $\mathcal E_3$ has the planar realization used above, so its image under $L_{ij}$ lies in $\mathcal Q_2(B_m)$. Every point of $\mathcal E_3$ is a convex combination of such points. One elementary way to see this is to perturb a positive definite matrix in a nonzero symmetric direction with zero diagonal. The feasible parameter interval is closed and bounded, and its endpoints are singular. The original matrix is a convex combination of those endpoints. A matrix that is already singular needs no decomposition. It follows that $L_{ij}(\mathcal E_3)\subseteq\mathcal H_2(B_m)$.

Conversely, Proposition 3.2 says that the two sides of (3.6) have the same support function for every real weight vector. Both sides are compact and convex, so they are equal.

For the lift, introduce one matrix $M^{ij}\in\mathbb S_+^3$ and one scalar $\lambda_{ij}$ for each pair, with

$$
\operatorname{diag}M^{ij}
=(\lambda_{ij},\lambda_{ij},\lambda_{ij}),
\qquad
\sum_{i<j}\lambda_{ij}=1.\tag{3.7}
$$

Replace the quantities in (3.5) by their homogeneous forms

$$
\begin{aligned}
\widehat z^{ij}_{xi}&=(\lambda_{ij}+M^{ij}_{12})/2,&
\widehat z^{ij}_{xj}&=(\lambda_{ij}-M^{ij}_{12})/2,\\
\widehat z^{ij}_{yi}&=(\lambda_{ij}+M^{ij}_{13})/2,&
\widehat z^{ij}_{yj}&=(\lambda_{ij}-M^{ij}_{13})/2,\\
\widehat z^{ij}_{xy}&=(\lambda_{ij}+M^{ij}_{23})/2,
\end{aligned}
$$

again omitting dummy coordinates and setting other coordinates to zero. The projection is $z=\sum_{i<j}\widehat z^{ij}$. Positive semidefiniteness implies $\lambda_{ij}\ge0$. When $\lambda_{ij}>0$, the normalized matrix $M^{ij}/\lambda_{ij}$ belongs to $\mathcal E_3$ and contributes the appropriate convex-combination term. When $\lambda_{ij}=0$, all rows and columns of $M^{ij}$ vanish. Thus the projection is exactly (3.6). $\square$

### 3.4. Exact optimization with book or arbitrary triangle-free blocks

For arbitrary triangle-free blocks, Paper II [2] identifies the quadratic convexified image with the matching polytope and supplies the local oracle.

**Theorem 3.4 (exact rational optimization by blocks).** Suppose every block of a finite simple graph $G$ is a book or a triangle-free graph. For every rational edge-weight vector $w$, one can compute $\Phi_G(w)$ and a maximizing vector in $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$ exactly in time polynomial in the binary encoding of $G$ and $w$.

**Proof.** The construction proceeds through allocation states, local computations, and a bit bound.

**Allocation states.** Use the block-assignment identity (2.7). The following dynamic program evaluates its maximum without enumerating all allocations.

Work in one connected component and root its block–vertex incidence tree at a graph vertex. For a vertex $v$, let $\mathcal B^+(v)$ be its child blocks. Define $F_v^0$ as the optimal descendant value when $v$ is free to be allocated to at most one child block, and $F_v^1$ as the optimal descendant value when $v$ is already allocated to its parent block and is unavailable to its child blocks. At a leaf vertex both values are zero. Always

$$
F_v^0\ge F_v^1,\qquad \Delta_v:=F_v^1-F_v^0\le0.
$$

For a block $B$ with parent vertex $p$ and child vertices $U=V(B)\setminus\{p\}$, let $G_B^t$ be the optimal value in that block and its descendants, with $p$ allocated to $B$ exactly when $t=1$. Then

$$
G_B^t=\sum_{v\in U}F_v^0+
\max_{\substack{S\subseteq V(B)\\\mathbf1_{\{p\in S\}}=t}}
\left[\Phi_{B[S]}(w)+\sum_{v\in S\cap U}\Delta_v\right].\tag{3.8}
$$

Allocation to $B$ does not require a nonzero incident edge: the row of an allocated vertex may be isolated. This convention is essential when $t=1$.

Once the child-block messages have been computed, the vertex recurrence is

$$
\begin{aligned}
F_v^1&=\sum_{B\in\mathcal B^+(v)}G_B^0,\\
F_v^0&=F_v^1+
\max\left(0,\max_{B\in\mathcal B^+(v)}(G_B^1-G_B^0)\right),
\end{aligned}\tag{3.9}
$$

where the maximum of the empty collection together with $0$ is $0$. A vertex can allocate itself to no child block or to one of them. The value for the component is $F_r^0$ at its root $r$; sum these values over components.

**Triangle-free blocks.** Every induced subgraph $B[S]$ is triangle-free, so $\Phi_{B[S]}(w)$ equals its maximum matching weight, with the empty matching permitted [2]. For any such matching, selected child vertices outside its endpoint set can be released: they contribute no edge value, and their charges $\Delta_v$ are nonpositive. A required parent vertex is retained even if unmatched. Therefore set $\Delta_p=0$ and give each edge the modified weight

$$
\widetilde w_{uv}=w_{uv}+\Delta_u+\Delta_v.\tag{3.10}
$$

The maximum in (3.8) is exactly the maximum matching weight for $\widetilde w$ on $B-p$ when $t=0$, and on $B$ when $t=1$. If $M$ is an optimal matching, take $S=V(M)$ when $t=0$ and $S=V(M)\cup\{p\}$ when $t=1$. This proves both inequalities needed for the reduction. These are ordinary maximum-weight matching calls on arbitrary triangle-free graphs; the graphs need not be bipartite.

**Book blocks.** Suppose $B=B_m$ has hub set $\{x,y\}$ and leaf set $L_B$. For each parent state $t$, enumerate

$$
S=H\cup L\cup P_t,
\qquad
H\subseteq\{x,y\},\quad
L\subseteq L_B,\quad |L|\le2,
\qquad
P_t=\begin{cases}\varnothing,&t=0,\\\{p\},&t=1,\end{cases}
$$

and retain only sets with $\mathbf1_{\{p\in S\}}=t$. There are at most $4(1+m+\binom m2)$ candidates per parent state, and each has at most five vertices.

These candidates suffice for (3.8). If an arbitrary selected set contains both hubs, apply Lemma 3.1 to its induced book. There is a local optimizer whose nonzero hub–leaf correlations involve at most two actual leaves. Release every other selected leaf except a required parent vertex. The edge value is preserved and the nonpositive charges can only improve. If the selected set has one hub, its induced graph is a star, so its matching optimum uses at most one edge; release all other selected leaves except a required parent. If it has no hub, it has no edges and all selected leaves except a required parent can be released. This produces a set in the stated list with no smaller value.

For each candidate set, precompute

$$
V_{B,S}=\Phi_{B[S]}(w)
$$

and one rational optimal squared vector. With both hubs present this is a book with at most three leaves, handled by Proposition 3.2. With at most one hub it is a star or an independent set, handled by a single-edge or empty matching. The local comparison in (3.8) then uses $V_{B,S}+\sum_{v\in S\cap U}\Delta_v$. The constants $V_{B,S}$ depend only on the original edge weights; the descendant charges are added after the local oracle is evaluated.

**Bit complexity.** Let $\ell$ bound the binary lengths of the numerators and positive denominators of the input weights, written in reduced form. There are polynomially many candidate book states. Each has at most five vertices, so its value and reconstructed squared coordinates use a bounded number of rational operations on a bounded number of input coefficients. Their numerator and denominator lengths are $O(\ell+1)$, with an absolute constant independent of the size of $G$.

Let $\mathcal K$ consist of all input weights and all precomputed book-state values, and let $N=|\mathcal K|$. Choose the positive integer

$$
D=\prod_{q\in\mathcal K}\operatorname{den}(q).
$$

Then $\log_2 D=O(N(\ell+1))$, which is polynomial in the input size. After multiplication by $D$, all precomputed values are integers. Recurrences (3.8)–(3.10) use only addition, subtraction, comparison, and sums of matching-edge weights, so every subsequent message and every modified matching weight is also an integer at this scale. No new denominator is introduced.

Their magnitudes are also controlled. Put $W=\sum_{e\in E(G)}|w_e|$. By their optimization meanings, all unscaled messages lie in $[0,W]$: the all-zero edge vector is feasible under every state, and every squared edge coordinate lies in $[0,1]$. Hence $|\Delta_v|\le W$ and $|\widetilde w_e|\le3W$. Since $W\le |E(G)|2^\ell$, the scaled quantities have binary length

$$
O\bigl(\log D+\ell+\log(|E(G)|+1)\bigr).
$$

There are polynomially many states and two polynomial-time integer-weight matching calls per triangle-free block. Thus both arithmetic counts and operand lengths are polynomial. The block decomposition and recognition of the two permitted local classes are polynomial as well.

Finally, backtrack the maximizing states. Use the precomputed rational squared vector on each chosen book state and the matching incidence vector on each chosen triangle-free state; put zero on every other edge. The selected vertex sets are disjoint by construction. Their Gram realizations combine by direct sum, with independent unit vectors on unused vertices, so the resulting rational vector belongs to $\mathcal Q_2(G)$ and attains the computed value. This also proves the asserted output claim. $\square$

Theorem 3.4 supplies the optimization assertion of Corollary 5.3 and also covers graphs with larger triangle-free blocks. The chordal classification below uses its special case in which every block is a book.

### 3.5. The exact chordal boundary

**Theorem 3.5 (universal rationality on chordal graphs).** For a finite chordal graph $G$, the following are equivalent:

1. $\Phi_G(w)$ is rational for every rational weight vector $w$.
2. For every rational $w$, an optimum belongs to $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$.
3. Every block of $G$ is a book.
4. $G$ has no induced $K_4$ and no induced gem $K_1\vee P_4$.

When these conditions hold, Theorem 3.4 computes the value and an optimal squared-coordinate vector in polynomial time. When they fail, weights in $\{-1,0,1\}$ already give an irrational value.

**Proof.** Theorem 3.4 proves $3\Rightarrow2$, and evaluating a rational objective at a rational optimizer proves $2\Rightarrow1$. The remaining implications require a structural fact and two explicit witnesses.

First, a two-connected chordal graph with clique number at most three is a 2-tree. For three vertices it is a triangle. For a larger graph, choose a simplicial vertex $v$. Two-connectivity gives $\deg(v)\ge2$, and the clique bound gives $\deg(v)\le2$. Its two neighbors $a,b$ are adjacent. Deleting $v$ preserves two-connectivity: if $z$ were a cut vertex of $G-v$, adding $v$ could not join distinct components of $(G-v)-z$, because its remaining neighbors lie in one component. This would make $z$ a cut vertex of $G$. Induction therefore expresses $G-v$ as a 2-tree, and adjoining $v$ on the edge $ab$ completes the construction.

Next, every non-book 2-tree contains an induced gem. After the first four vertices, the graph is a diamond; fix its central edge $ab$. As long as new vertices are added on $ab$, the graph is a book. At the first addition on a different edge, write that edge as $au$, with $u$ an existing leaf, and call the new vertex $z$. Choose another old leaf $v$. The five vertices $\{a,b,u,v,z\}$ have exactly the edges

$$
ab,\ au,\ bu,\ av,\ bv,\ az,\ uz.
$$

The vertex $a$ is universal, and the other four induce the path $v-b-u-z$. Later 2-tree insertions do not add edges between existing vertices, so this induced gem persists. Conversely, a book contains neither $K_4$ nor a gem: its clique number is at most three, and any five-vertex induced subgraph containing both hubs has two universal vertices, whereas a gem has only one. An induced subgraph with at most one hub is a star or an independent set.

Every block of a chordal graph is induced and chordal. The preceding two paragraphs prove $4\Rightarrow3$. Conversely, an induced $K_4$ or gem lies in a single block because it is two-connected, so $3\Rightarrow4$.

It remains to show that failure of condition 4 contradicts condition 1. If $F$ is induced in $G$, extend weights on $F$ by zero on all other edges. Restricting a feasible matrix to $F$ gives
$\Phi_G\le\Phi_F$. Extending a Gram realization on $F$ by mutually orthogonal unit vectors outside it gives the reverse inequality. Thus the optimum on an induced obstruction transfers exactly.

On the complete support graph $K_4$, use

$$
w_{12}=w_{23}=w_{34}=1,\qquad w_{14}=-1,\qquad w_{13}=w_{24}=0.
$$

The two zero-weight edges remain allowed Gram coordinates. Fix unit vectors $u_1,u_3$ and set $t=|\langle u_1,u_3\rangle|$. The choices of $u_2,u_4$ are independent. The largest eigenvalues of $P_1+P_3$ and $P_3-P_1$, where $P_i=u_iu_i^T$, are $1+t$ and $\sqrt{1-t^2}$. Both can be attained, so

$$
\Phi_{K_4}(w)=\max_{0\le t\le1}\bigl(1+t+\sqrt{1-t^2}\bigr)=1+\sqrt2.
\tag{3.11}
$$

Cauchy–Schwarz proves the last bound, with equality at $t=1/\sqrt2$. For example, planar vectors at angles $0,\pi/8,\pi/4,3\pi/8$ attain it.

For the gem, Appendix A proves that apex weights $(-1,1,1,-1)$ and path weights $(1,-1,1)$ have exact optimum $\Phi$ satisfying

$$
4\Phi^4+171\Phi^3-1367\Phi^2+3684\Phi-3436=0,
\qquad \frac94<\Phi<\frac52.
\tag{3.12}
$$

The reduced denominator of a rational root would divide four, and no such rational lies in this open interval. Both obstructions therefore have irrational values for integer weights. Their induced-subgraph extensions contradict condition 1. This proves the equivalence. $\square$

The chordal and gem-free graphs are the classical ptolemaic graphs [4]. Thus Theorem 3.5 characterizes universal rational output on chordal graphs as the $K_4$-free ptolemaic property. Complexity with algebraic output is a separate question.

### 3.6. Beyond chordal graphs: the house

**Proposition 3.6 (irrationality of the house).** Let $H$ have cycle $1$–$2$–$3$–$4$–$1$ and roof vertex $5$ adjacent to $1$ and $2$. For the integer weights

$$
w_{14}=w_{23}=1,\qquad w_{34}=0,\qquad
w_{12}=-1,\qquad w_{15}=w_{25}=2,
$$

the exact optimum is

$$
\Phi_H(w)=20-12\sqrt2>3.
\tag{3.13}
$$

In particular, the house is not universally rational.

**Proof.** Appendix C reduces every feasible Gram representation to three coordinate branches. Two have maxima at most three. The remaining branch is

$$
S(t,p,q)=3-pq-(p+q+pq)t^2+2t\sqrt{pq(1-p)(1-q)},\qquad 0\le p,q\le1.
$$

Put $V=20-12\sqrt2$, $y=(3\sqrt2-4)/2$, $D=p+q+pq$, and $B=\sqrt{pq(1-p)(1-q)}$. The sum-of-squares identity (C.7),

$$
D(V-S(t,p,q))=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2,
$$

gives $S(t,p,q)\le V$ when $D>0$. If $D=0$, then $p=q=0$ and $S=3<V$. The explicit five-vector representation (C.8) attains $V$. $\square$

The house is a nonchordal block with neither an induced $K_4$ nor an induced gem. Thus excluding these two induced subgraphs does not characterize universal rationality beyond chordal graphs. Induced-subgraph heredity also shows that every universally rational graph is induced-house-free.

Combining the positive class with the induced obstructions gives

$$
\begin{aligned}
&\{G:\text{each block is a book or triangle-free}\}\\
&\quad\subseteq\{G:G\text{ is universally rational}\}\\
&\quad\subsetneq\{G:G\text{ has no induced }K_4\text{ or gem}\}.
\end{aligned}
$$

The left inclusion is Theorem 3.4. The right inclusion follows from induced-subgraph heredity, proved in Proposition 2.7: an irrational objective on an induced $K_4$ or gem retains its value after zero extension. The house proves strictness.

![Three irrationality obstructions and the open wheel case](figures/rationality-obstructions.svg)

**Figure 1.** The graphs $K_4$, the gem, and the house admit irrational optima for integer weights. The house shows that excluding induced $K_4$ and gems does not characterize universal rationality. Universal rationality of the five-vertex wheel $W_4$ remains open.

## 4. Exact Poisson laws at matching number at most two

The finite criterion in this section turns the product bound into pair-capacity constraints. Books, the square, the pentagon, and the width-two complete bipartite graphs then provide explicit inputs for block composition.

### 4.1. Books and bridges

**Proposition 4.1 (exact book constants).** For every real $r\ge2$, $\kappa_r(B_m)=1/3$ when $m\ge1$, and $\kappa_r(K_2)=1$.

**Proof.** For a supported book Gram representation, Bessel's inequality gives one unit budget at each hub for its correlations with the orthonormal leaves. The central edge square is at most one. Hence

$$
\sum_{e\in E(B_m)}R_e^2\le3.
$$

Since $|R_e|\le1$ and $r\ge2$, the inequality $|R_e|^r\le R_e^2$ holds. Assign mass $|R_e|^r/3$ to each singleton edge and the residual mass to the empty matching. The resulting law has the required marginals and

$$
Z_M(a)=1+\sum_e\frac{|R_e|^r}{3}a_e
\le\exp\left(\sum_e\frac{|R_e|^r}{3}a_e\right).
$$

For $m\ge1$, realize the two hubs and one leaf by the same unit vector, and realize the remaining leaves by orthonormal vectors perpendicular to it. All three edge magnitudes on that triangle are one. A matching contains at most one of those three edges, so any universal factor $t$ must satisfy $3t\le1$. This proves sharpness. On a bridge, a Bernoulli law realizes any powered edge coordinate in $[0,1]$ and satisfies (1.1), proving factor one. $\square$

### 4.2. A finite pair-capacity criterion

For a finite simple graph $G$, write $\nu(G)$ for its matching number and let

$$
\mathcal D(G)=\{\{e,f\}\subseteq E(G):e\text{ and }f\text{ are disjoint}\}.
$$

Each element of $\mathcal D(G)$ is an unordered pair and is counted once. When $\nu(G)\le2$, the possible matching outcomes are exactly the empty matching, single edges, and pairs in $\mathcal D(G)$.

The next inequality is the clique-number-two case of Motzkin–Straus [8, Theorem 1]; see also [5, equation (1)]. A short compression proof follows.

**Lemma 4.2 (the weighted compatibility inequality).** If $\nu(G)\le2$, then, for all nonnegative numbers $b_e$,

$$
\sum_{\{e,f\}\in\mathcal D(G)}b_eb_f
\le\frac14\left(\sum_{e\in E(G)}b_e\right)^2.
\tag{4.1}
$$

**Proof.** Form the compatibility graph whose vertices are the edges of $G$, with adjacency meaning disjointness. It has no triangle, because three pairwise disjoint edges would be a matching of size three. Let $F(b)$ be the left side of (4.1), and keep $S=\sum_e b_e$ fixed.

If two nonadjacent vertices $e,f$ have positive weights, there is no term $b_eb_f$ in $F$. With the other coordinates fixed, $F$ has the form $b_eA_e+b_fA_f+C$, where the coefficients are independent of $b_e,b_f$. Moving their combined weight to the endpoint with the larger coefficient does not decrease $F$, preserves $S$, and reduces the number of positive coordinates. Repeat until the positive support is a clique. This process terminates because the number of positive coordinates decreases at every step. A triangle-free graph has cliques of size at most two. At the final vector, $F$ is either zero or the product of two nonnegative numbers with sum $S$, which is at most $S^2/4$. Since the transformations never decreased $F$, the same upper bound holds for the original vector. This also covers $S=0$. $\square$

**Theorem 4.3 (exact pair-capacity criterion).** Let $G$ be a finite simple graph with $\nu(G)\le2$, and let $z\in\mathbb R_{\ge0}^{E(G)}$. Then $z$ is Poisson-admissible if and only if there are numbers $q_{ef}$, indexed by $\{e,f\}\in\mathcal D(G)$, satisfying

$$
\begin{aligned}
0\le q_{ef}&\le2z_ez_f
&& (\{e,f\}\in\mathcal D(G)),\\
\sum_{f:\{e,f\}\in\mathcal D(G)}q_{ef}&\le z_e
&& (e\in E(G)),\\
\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}&\ge\sum_{e\in E(G)}z_e-1.
\end{aligned}
\tag{4.2}
$$

For fixed $z$, this is a finite linear feasibility problem. It applies to arbitrary nonnegative marginal data; the data need not come from a PSD matrix or a preexisting matching law.

**Proof.** First suppose a law $\mu$ realizes $z$ and satisfies (1.1). Define

$$
q_{ef}=\Pr_\mu(M=\{e,f\}).
$$

Because every matching has size at most two, the singleton mass at $e$ and the empty mass are necessarily

$$
p_e=z_e-\sum_{f:\{e,f\}\in\mathcal D(G)}q_{ef},
\qquad
p_\varnothing=1-\sum_ez_e+\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}.
\tag{4.3}
$$

Their nonnegativity gives the second and third lines of (4.2), while $q_{ef}\ge0$ is immediate.

To obtain the pair cap, fix a disjoint pair. If $z_e=0$ or $z_f=0$, then $0\le q_{ef}\le\min(z_e,z_f)=0$, so the cap holds. Otherwise choose activities $a_e=t/z_e$, $a_f=t/z_f$, and zero on all other edges. Exact marginals and the two-coordinate expansion give

$$
1+2t+\frac{q_{ef}}{z_ez_f}\,t^2\le e^{2t}
\qquad(t\ge0).
$$

For $t>0$, subtract $1+2t$ and divide by $t^2$. The elementary limit

$$
\lim_{t\downarrow0}\frac{e^{2t}-1-2t}{t^2}=2
$$

gives $q_{ef}\le2z_ez_f$.

Conversely, suppose (4.2) is feasible. Assign mass $q_{ef}$ to each two-edge matching $\{e,f\}$, mass $p_e$ from (4.3) to $\{e\}$, and mass $p_\varnothing$ from (4.3) to the empty matching. All masses are nonnegative. Each pair is counted twice in the sum of the edge incidence totals, so these masses sum to one. Their marginal at $e$ is exactly $z_e$.

For $a\ge0$, put $s=\sum_ez_ea_e$. The generating function of this law is exactly

$$
Z_\mu(a)=1+s+\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}a_ea_f.
$$

The pair caps and Lemma 4.2 with $b_e=z_ea_e$ give

$$
\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}a_ea_f
\le2\sum_{\{e,f\}\in\mathcal D(G)}(z_ea_e)(z_fa_f)
\le\frac{s^2}{2}.
$$

Since $s\ge0$, the exponential series gives $1+s+s^2/2\le e^s$. This proves (1.1) for every nonnegative activity vector. $\square$

**Corollary 4.4 (rational laws and homogeneous bounds).** Under the hypotheses of Theorem 4.3:

1. If $z$ is rational and Poisson-admissible, it has a matching law whose mass at every matching is rational. Such a law can be obtained from a rational solution of (4.2), using (4.3).
2. Every Poisson matching law with marginals $z$ satisfies the homogeneous bounds (2.3).

**Proof.** For the first assertion, (4.2) has rational coefficients and rational right sides. Its feasible region is a bounded polytope, since every coordinate lies between zero and $2z_ez_f$. A nonempty bounded rational polytope has a rational vertex: at a vertex, a full-rank set of active linear constraints determines the coordinates by a rational linear system. Substituting that point into (4.3) gives rational singleton and empty masses. If $\mathcal D(G)$ is empty, there are no pair coordinates and the same formulas already give a rational law. With $m=|E(G)|$, the LP has $|\mathcal D(G)|\le\binom m2$ variables and $2|\mathcal D(G)|+m+1$ scalar inequalities, so this also gives a finite exact construction by rational linear programming.

For the second assertion, start from any law satisfying (1.1). Necessity in Theorem 4.3 bounds its actual pair masses. The sufficiency argument therefore bounds its own quadratic homogeneous term by $s^2/2$. Its constant and linear terms are exactly $1$ and $s$, and all higher terms vanish. These are precisely (2.3) for every degree. $\square$

The theorem includes all degenerate cases. If $\mathcal D(G)=\varnothing$, its criterion reduces to $\sum_ez_e\le1$ and the constructed law uses only empty and singleton outcomes. If $E(G)=\varnothing$, the zero-dimensional marginal vector is realized by the empty matching with probability one. No separate assumptions such as $z_e\le1$ or the original graph's vertex-capacity inequalities are needed: when the LP is feasible, they follow from the explicit matching law.

The homogeneous conclusion in Corollary 4.4 is not a multivariate coefficientwise bound by $\exp(\sum_ez_ea_e)$. For example, the law assigning mass $1/2$ to each perfect matching of a four-cycle has all marginals $1/2$ and satisfies Theorem 4.3. An opposite-pair monomial has coefficient $1/2$ in its generating polynomial and coefficient $1/4$ in that exponential. The homogeneous inequality controls the sum of all terms of a given degree after the nonnegative activity vector is fixed.

### 4.3. The square and its powered curve

**Corollary 4.5 (the four-cycle capacity criterion).** For the cyclic edge labeling $0,1,2,3$ and any $z\ge0$,

$$
z\in\mathcal P(C_4)
\quad\Longleftrightarrow\quad
\min(z_0,z_2,2z_0z_2)
+\min(z_1,z_3,2z_1z_3)
\ge\sum_{i=0}^3z_i-1.
\tag{4.4}
$$

**Proof.** The only pair variables are $q_{02}$ and $q_{13}$. Their capacity and incidence constraints are independently equivalent to

$$
0\le q_{02}\le\min(z_0,z_2,2z_0z_2),
\qquad
0\le q_{13}\le\min(z_1,z_3,2z_1z_3).
$$

Their maximal possible sum is the left side of (4.4), so the remaining normalization constraint in Theorem 4.3 is feasible exactly under (4.4). Choosing both variables at their displayed upper bounds supplies an explicit law through (4.3). $\square$

**Theorem 4.6 (sharp retention on the square).** Every point $x$ of the matching polytope of $C_4$ has $(7/8)x$ Poisson-admissible. No larger uniform factor works. The obstruction is realized by a supported Gram matrix, so the same sharp constant holds on $\mathcal Q_2(C_4)$.

**Proof.** Let $u=\max(x_0,x_2)$ and $v=\max(x_1,x_3)$. The four vertex budgets imply $u+v\le1$. The vector is dominated by $(u,v,u,v)$, and independent thinning preserves Poisson-admissibility.

Increase $u$ to $1-v$ if necessary and then apply downward closure. It therefore suffices to treat $u+v=1$. Put $t=7/8$, and assume by symmetry that $v\le1/2$. If both $tu$ and $tv$ are at most $1/2$, the difference in (4.4) is

$$
2[(tu-1/2)^2+(tv-1/2)^2]\ge0.
$$

Otherwise $tu>1/2$ and the criterion is

$$
1-t(u+2v)+2t^2v^2
=\frac78-t+2(tv-1/4)^2\ge0.\tag{4.5}
$$

For sharpness fix $(u,v)=(5/7,2/7)$. The left side of (4.5) equals

$$
\frac{(8t-7)(t-7)}{49}<0\qquad(7/8<t\le1).
$$

To realize the obstruction as a Gram matrix, choose orthonormal vectors $e,f$, set $\alpha=\sqrt{5/7}$ and $\beta=\sqrt{2/7}$, and take

$$
(v_0,v_1,v_2,v_3)=(e,\alpha e+\beta f,f,\beta e-\alpha f).
$$

All four vectors are unit, the two nonedge inner products vanish, and the edge squares are $(5/7,2/7,5/7,2/7)$. $\square$

For bipartite matchings, Gandhi et al.'s property P3 concerns subsets of edges incident to one vertex [6]. Chekuri et al.'s Theorem II.3, in the matroid-intersection setting, controls a family within one equivalence class of one of the matroids [7]. These are the relevant scopes when comparing them with the all-edge product test (1.1).

**Theorem 4.7 (the exact powered retention curve of the square).** For
$r\ge2$, put $\rho=r/2$ and, for $0\le\theta\le1/2$, write
$U_\rho(\theta)=(1-\theta)^\rho$ and
$V_\rho(\theta)=\theta^\rho$. Then

$$
\kappa_r(C_4)=
\frac{2}{\displaystyle\max_{0\le\theta\le1/2}
\left[U_\rho(\theta)+2V_\rho(\theta)+
\sqrt{U_\rho(\theta)^2+4U_\rho(\theta)V_\rho(\theta)-4V_\rho(\theta)^2}\right]}.
\tag{4.6}
$$

Equivalently,

$$
\kappa_r(C_4)=\min_{0\le\eta\le1/2}
\left[(1-2\eta+2\eta^2)^{2/r}+\eta^{2/r}\right]^{r/2}.
\tag{4.7}
$$

There is a unique threshold $r_0=2\rho_0>2$ for full retention. The pair
$(\rho_0,\theta_0)$ is the unique solution with $\rho_0\ge1$ and
$0<\theta_0<1/2$ of

$$
\begin{aligned}
(1-\theta_0)^{\rho_0}+2\theta_0^{\rho_0}-2\theta_0^{2\rho_0}&=1,\\
(1-\theta_0)^{\rho_0-1}
&=2\theta_0^{\rho_0-1}(1-2\theta_0^{\rho_0}).
\end{aligned}
\tag{4.8}
$$

The function $r\mapsto\kappa_r(C_4)$ is continuous, increases strictly
from $7/8$ to $1$ on $[2,r_0]$, and equals $1$ for every $r\ge r_0$.
For $2\le r<r_0$, the maximum in (4.6) has a unique interior maximizer.
At $r=r_0$, its maximizers are exactly $0$ and $\theta_0$; for $r>r_0$,
only $0$ maximizes it. Appendix B gives the arithmetic enclosure
$2.457914286470267<r_0<2.457914286470268$.

**Proof.** In a supported unit Gram representation of $C_4$, the two
neighbors of each vertex are orthogonal. Bessel's inequality gives
$R_i^2+R_{i+1}^2\le1$ for every cyclic pair of edges. Consequently

$$
u=\max(R_0^2,R_2^2),\qquad v=\max(R_1^2,R_3^2)
$$

satisfy $u+v\le1$: any edge in one opposite pair is incident with any
edge in the other. Interchange the pairs so that $v\le u$, then increase
$u$ to $1-v$. Every point of the raw image $\mathcal Q_r(C_4)$ is
therefore dominated by
$(U_\rho(\theta),V_\rho(\theta),U_\rho(\theta),V_\rho(\theta))$
for some $\theta\in[0,1/2]$. Conversely, every such vector belongs to
the raw image: take orthonormal vectors $e,f$ and the four unit vectors

$$
e,\quad\sqrt{1-\theta}\,e+\sqrt\theta\,f,\quad f,\quad
\sqrt\theta\,e-\sqrt{1-\theta}\,f.
$$

Their two nonedge inner products vanish and their edge squares are
$(1-\theta,\theta,1-\theta,\theta)$. Downward closure from Lemma 2.5
thus makes this family necessary and sufficient for universal retention.

Fix $\theta$, abbreviate $U=U_\rho(\theta)$, $V=V_\rho(\theta)$,
and let $0\le t\le1$. Since $tV\le1/2$, Corollary 4.5 is equivalent to

$$
J_{\rho,t}(\theta):=tU+2tV-2t^2V^2\le1.
\tag{4.9}
$$

When $tU>1/2$, this follows by direct substitution in (4.4). When
$tU\le1/2$, the capacity slack is
$2[(tU-1/2)^2+(tV-1/2)^2]\ge0$, and (4.9) also holds because
$tU\le1/2$ and $2tV-2(tV)^2\le1/2$.
The left side of (4.9) increases strictly with $t\in[0,1]$, since
$U+2V-4tV^2>0$. The smaller root of its boundary equation gives the
maximal admissible factor on this ray:

$$
T_\rho(\theta)=\min\{1,\tau_\rho(\theta)\},\qquad
\tau_\rho(\theta)=
\frac{2}{U+2V+\sqrt{U^2+4UV-4V^2}}.
\tag{4.10}
$$

Here $U\ge V$ implies that the radicand is at least $U^2>0$.
As $\tau_\rho(0)=1$, minimizing (4.10) over $\theta$ gives (4.6)
without further truncation.

For the second formula put $D(\eta)=1-2\eta+2\eta^2$. On the smaller-root
boundary, $\eta=tV$ and $tU=D(\eta)$, so
$t=[D(\eta)^{1/\rho}+\eta^{1/\rho}]^\rho$.
Conversely $\eta\in[0,1/2]$ parametrizes all these roots: the ratio
$\eta/D(\eta)$ increases from zero to one because
$D(\eta)-\eta D'(\eta)=1-2\eta^2>0$, and the derivative of
$1-t(U+2V)+2t^2V^2$ at the associated root is
$(2\eta^2-1)/t<0$. This proves (4.7). For $\rho=1$ its objective is
$7/8+2(\eta-1/4)^2$, recovering the sharp value $7/8$.

Set $F_\rho(\theta)=J_{\rho,1}(\theta)$. For
$0<\theta\le1/2$ and $\rho\ge1$,

$$
\partial_\rho F_\rho(\theta)
=(1-\theta)^\rho\log(1-\theta)
+2\theta^\rho(1-2\theta^\rho)\log\theta<0.
\tag{4.11}
$$

Thus the exponents $\rho\ge1$ for which $F_\rho\le1$ everywhere form
a closed upper interval. This interval is nonempty, because
$F_2(\theta)=1-2\theta+3\theta^2-2\theta^4<1$ for
$0<\theta\le1/2$. Its endpoint $\rho_0$ exceeds one, because
$F_1(1/4)=9/8$. There is an interior contact at $\rho_0$.
Indeed, uniformly for $\rho$ in a compact subinterval of $(1,\infty)$,
$F_\rho(\theta)\le1-\theta+2\theta^\rho<1$ for sufficiently small
positive $\theta$, while $F_{\rho_0}(1/2)<1$. If there were no interior
contact, compactness away from zero and continuity would give full
retention for an exponent below $\rho_0$.

To prove uniqueness, for $\rho>1$ and $0<t\le1$ define

$$
\ell_{\rho,t}(\theta)
=(\rho-1)\log\frac{1-\theta}{\theta}
-\log\bigl(2(1-2t\theta^\rho)\bigr).
$$

The sign of $\partial_\theta J_{\rho,t}$ is opposite to the sign of
$\ell_{\rho,t}$. The sign of $\ell'_{\rho,t}$ is that of
$N_{\rho,t}$, where

$$
\begin{aligned}
N_{\rho,t}(\theta)
&=2t\theta^\rho(2\rho-1-\rho\theta)-(\rho-1),\\
N'_{\rho,t}(\theta)
&=2t\rho\theta^{\rho-1}
\bigl(2\rho-1-(\rho+1)\theta\bigr)>0
\qquad(0<\theta<1/2).
\end{aligned}
\tag{4.12}
$$

Since $\ell_{\rho,t}(\theta)\to+\infty$ as $\theta\downarrow0$,
this sign pattern allows at most one interior local maximum of
$J_{\rho,t}$; any earlier critical point is a local minimum.
At $t=\kappa_{2\rho}(C_4)<1$, (4.9) must be tight at an interior point:
its endpoint values are strictly below one, and otherwise compactness
would permit a larger factor. The maximizing point is therefore unique.
For $\rho=1$, the same conclusion follows directly from
$J_{1,t}(\theta)=t+t\theta-2t^2\theta^2$.
At $\rho_0$, the interior contact is likewise unique. Below $\rho_0$
the unique interior local maximum of $F_\rho$ exceeds one, whereas
any local minimum is below one; above $\rho_0$, (4.11) gives
$F_\rho(\theta)<1$ for every positive $\theta$. These observations
prove uniqueness in (4.8) and all the asserted maximizer statements.

Finally, (4.7) is a compact minimum of a jointly continuous function,
so its value is continuous. For fixed $\eta>0$, its objective increases
strictly with $\rho$: writing
$w=D(\eta)^{1/\rho}/[D(\eta)^{1/\rho}+\eta^{1/\rho}]$,
the logarithmic derivative is
$-w\log w-(1-w)\log(1-w)>0$.
Below the threshold, the minimum is less than one and hence its
minimizer has $\eta>0$. Comparing at a minimizer for the larger exponent
proves strict increase. The value reaches one at $r_0=2\rho_0$ and is
constant thereafter. $\square$

**Remark (raw and convexified retention).** Let $P_M(C_4)$ denote
the matching polytope. For every $r\ge2$,

$$
\mathcal H_r(C_4)=P_M(C_4),\qquad
\sup\{t\in[0,1]:t\mathcal H_r(C_4)\subseteq\mathcal P(C_4)\}=7/8.
\tag{4.13}
$$

For the first inclusion, the dominating alternating vector in the proof
of Theorem 4.7 has $U_\rho+V_\rho\le1$. It is the marginal vector of
a law giving masses $U_\rho,V_\rho$ to the two perfect matchings and
the remaining mass to the empty matching; thinning handles the
dominated raw vector. Conversely, every matching incidence vector
belongs to $\mathcal Q_r(C_4)$: assign the same unit vector to the
endpoints of each matched edge and use mutually orthogonal vectors
for distinct pairs and unmatched vertices. Convexification gives
the reverse inclusion. The second identity is Theorem 4.6. Thus the
improvement with the exponent in Theorem 4.7 is lost upon convexification
of the marginal domain, consistent with the nonconvexity of
$\mathcal P(C_4)$ established in Example 2.4.

![The four-cycle retention curve and the constant convexified-domain value](figures/c4-retention-curve.svg)

**Figure 2.** The powered-image retention curve from Theorem 4.7 reaches one at $r_0$, while retention on the convexified domain remains $7/8$. The curve is drawn from numerical evaluations of the exact formula; the rigorous enclosure of the transition is certified in Appendix B.

### 4.4. The pentagon and complete bipartite blocks of width two

The pair-capacity criterion also determines the exact curves of two further block families. Their behavior differs already at the quadratic exponent.

**Proposition 4.8 (pentagon and width-two curves).** For every real $r\ge2$,

$$
\kappa_r(C_5)=1,\qquad
\kappa_r(K_{2,m})=\kappa_r(C_4)\quad(m\ge2).
\tag{4.14}
$$

Consequently, $r_{\mathrm{full}}(C_5)=2$ and $r_{\mathrm{full}}(K_{2,m})=r_0(C_4)$ for $m\ge2$.

**Proof.** Appendix D reduces the dual of (4.2) to binary tests for the bipartite compatibility graph of $K_{2,m}$, and to those tests together with one all-half test for $C_5$. For the pentagon, the principal path minors and the quadratic matching-polytope constraint prove every test; thinning gives the larger exponents. For $K_{2,m}$, convexity reduces each binary test to two nonzero coordinates in each row. The resulting configurations are controlled by the square's exact curve and one elementary three-column inequality. An induced square gives the reverse bound. $\square$

**Corollary 4.9 (triangle-free blocks of matching number at most two).** Suppose every block $B$ of $G$ is triangle-free and has $\nu(B)\le2$. Then, for $r\ge2$,

$$
\kappa_r(G)=
\begin{cases}
\kappa_r(C_4),&\text{if some block is }K_{2,m}\text{ with }m\ge2,\\
1,&\text{otherwise}.
\end{cases}
\tag{4.15}
$$

**Proof.** A nontrivial 2-connected triangle-free graph with matching number at most two is either $C_5$ or $K_{2,m}$, $m\ge2$, as proved in Appendix D. The other blocks are bridges. Apply Proposition 4.8, the bridge constant, and Corollary 2.9. $\square$

These results concern the raw powered images. In particular, full retention on $\mathcal Q_2(C_5)$ does not extend to its convex hull; Appendix D gives an explicit obstruction. The next section places these exact curves in the general finite-threshold theory.

### 4.5. A concentration consequence

The product comparison gives the usual Poisson form of the Chernoff upper-tail bound.

**Corollary 4.10 (Chernoff bound).** Suppose a matching law satisfies (1.1). For $0\le c_e\le1$, put $X=\sum_e c_e\mathbf1_{e\in M}$ and $\mu=\mathbb EX=\sum_e c_ez_e$. Then

$$
\mathbb E e^{\lambda X}\le\exp\bigl((e^\lambda-1)\mu\bigr)
\qquad(\lambda\ge0).\tag{4.16}
$$

For $\mu>0$ and $\delta\ge0$,

$$
\Pr\{X\ge(1+\delta)\mu\}
\le\left(\frac{e^\delta}{(1+\delta)^{1+\delta}}\right)^\mu.
$$

**Proof.** In (1.1), substitute $a_e=e^{\lambda c_e}-1$. Convexity gives $e^{\lambda c_e}-1\le c_e(e^\lambda-1)$, proving (4.16). Apply Markov's inequality and choose $\lambda=\log(1+\delta)$. If $\mu=0$, then $X=0$ almost surely. $\square$

## 5. Retention thresholds and global consequences

Exact block laws determine selected graph families. The same allocation theorem also separates a general structural question—whether full retention occurs at any finite exponent—from the computation of its optimal threshold.

### 5.1. Full-retention exponents

Define the full-retention threshold in the range of the block theorem by

$$
r_{\mathrm{full}}(G)
=\inf\{r\ge2:\kappa_r(G)=1\},
\qquad \inf\varnothing=\infty.
\tag{5.1}
$$

**Proposition 5.1 (finite threshold and exact locality).** A finite simple graph has a finite full-retention threshold if and only if it is triangle-free. In that case,

$$
2\le r_{\mathrm{full}}(G)\le4,
\qquad
\kappa_r(G)=1\quad(r\ge r_{\mathrm{full}}(G)),
\tag{5.2}
$$

and

$$
r_{\mathrm{full}}(G)
=\max_{B\in\mathcal B(G)}r_{\mathrm{full}}(B),
\tag{5.3}
$$

where the maximum over no blocks is two.

**Proof.** Suppose $G$ is triangle-free, $R\in\mathcal R(G)$, and $r\ge4$. Independently at each vertex $u$, propose the edge $uv$ with probability $|R_{uv}|^{r/2}$, or propose no edge with the remaining probability. These probabilities satisfy the vertex budgets because

$$
\sum_{v\in N(u)}|R_{uv}|^{r/2}
\le\sum_{v\in N(u)}|R_{uv}|^2\le1
$$

by Bessel. Keep an edge precisely when both endpoints propose it. The output is a matching and has exact marginal $|R_e|^r$. For a matching $F$, its endpoint choices are independent, so its inclusion probability is $\prod_{e\in F}|R_e|^r$. A nonmatching set has inclusion probability zero. Expanding the product therefore gives

$$
Z_M(a)
\le\prod_e(1+a_e|R_e|^r)
\le\exp\!\left(\sum_e a_e|R_e|^r\right).
$$

This construction also proves all the homogeneous bounds (2.3). Hence full retention holds for every $r\ge4$.

If $G$ contains a triangle, assign its three vertices the same unit vector and assign all other vertices mutually orthogonal unit vectors perpendicular to it. The resulting supported correlation matrix has all three triangle coordinates equal to one. Every matching uses at most one triangle edge, so $\kappa_r(G)\le1/3$ for every $r>0$. Thus the threshold is infinite.

For any fixed graph, the full-retention exponents form an upper interval: if $r'\ge r$, then $|R_e|^{r'}\le|R_e|^r$, and admissibility is preserved by thinning. The interval is closed in $[2,\infty)$, because for each fixed $R$ the powered vector varies continuously with $r$, and $\mathcal P(G)$ is closed by Lemma 2.5. Thus a finite infimum is attained. The block-locality identity in Corollary 2.9 says that an exponent belongs to the global interval exactly when it belongs to every block interval, proving (5.3). $\square$

Forests have threshold two, while the four-cycle has the strictly larger threshold computed in Theorem 4.7. If
$r_{\mathrm P}=\sup_{G\text{ triangle-free}}r_{\mathrm{full}}(G)$ is the uniform threshold over all finite triangle-free graphs, the current bounds give

$$
r_0(C_4)\le r_{\mathrm P}\le4.
$$

Proposition 4.8 gives the exact thresholds of $C_5$ and $K_{2,m}$. Reducing the universal triangle-free interval remains open.

### 5.2. Local-minimum marginals and instance bounds

For the quadratic exponent, the local-minimum construction supplies a universal factor of $1/2$ on triangle-free graphs. Its exact marginal formula also gives an instance-dependent bound. The probabilistic ingredient is the read-two case of Finner's generalized Hölder inequality [19].

**Proposition 5.2 (local-minimum law and instance retention).** Let $G$ be a finite simple graph and let $x\in\mathbb R_{\ge0}^{E(G)}$ be arbitrary. Put $d_x(v)=\sum_{e\ni v}x_e$. Give every positive-rate edge an independent exponential clock of rate $x_e$, and let $M_0$ contain precisely the edges whose clocks precede all conflicting clocks. Then $M_0$ is a Poisson matching law with exact marginals

$$
\lambda_{uv}=d_x(u)+d_x(v)-x_{uv},
\qquad
p_e=\begin{cases}x_e/\lambda_e,&x_e>0,\\0,&x_e=0.\end{cases}
\tag{5.4}
$$

Every vector $0\le z\le p$ is therefore Poisson-admissible. If $x\ne0$, define $\Lambda(x)=\max_{e:x_e>0}\lambda_e$ and

$$
\tau(x)=\min\{1,\Lambda(x)^{-1}\};
\qquad \tau(0)=1.
\tag{5.5}
$$

Then $\tau(x)x$ is Poisson-admissible. If $d_x(v)\le1$ for every vertex, then
$p_e\ge x_e/(2-x_e)$ and $\tau(x)\ge1/2$. Consequently,
$\kappa_r(G)\ge1/2$ for every triangle-free $G$ and every $r\ge2$.

**Proof.** Ignore zero-rate edges. The empty support gives the empty matching, so assume some rate is positive. Independent exponential clocks have no ties with probability one. Two conflicting edges cannot both have the smaller clock, so $M_0$ is a matching. The exponential race among an edge and its conflicts gives marginal $p_e=x_e/\lambda_e$, where $\lambda_e\ge x_e>0$. In a simple graph, summing the two endpoint degrees counts the edge twice and every other conflicting edge once, giving (5.4).

To prove the product bound, first consider an arbitrary matching law with positive marginals and put $b_e=p_ea_e$. Its generating function is multiaffine in $b$, has nonnegative coefficients, and has no monomial containing conflicting edges. For a conflicting pair with positive activities, hold their sum and all other coordinates fixed. The generating function is affine in this redistribution. Moving their combined mass to one endpoint cannot decrease it, preserves $\sum_e b_e$, and reduces the positive support. Repeating this operation reduces the test to activities supported on a matching $S$.

For $M_0$, fix such a support and condition on all clocks outside $S$. Let $R_i$ be the minimum conflicting clock for $i\in S$, with $R_i=\infty$ when there are no conflicts, and put $Q_i=1-e^{-x_iR_i}$. Conditional on the outside clocks, the selection events for the members of $S$ are independent. Hence

$$
Z_{M_0}(a)=\mathbb E\prod_{i\in S}(1+a_iQ_i).
$$

Each outside edge meets at most two members of $S$. Thus each independent outside clock affects at most two factors, and read-two Hölder gives

$$
\mathbb E\prod_i F_i\le\prod_i(\mathbb EF_i^2)^{1/2}.
$$

For this special case, integrate the independent variables successively and apply Cauchy–Schwarz to the at most two affected factors at each step, using the constant factor $1$ if only one factor is affected. Replace those factors by their conditional $L^2$ norms. This creates no new dependencies, and successive conditional norms become the original functions' full $L^2$ norms by Fubini.

Write $s_i=\lambda_i-x_i$. When $s_i>0$, the minimum $R_i$ is exponential with rate $s_i$, and direct integration gives

$$
\mathbb EQ_i=p_i,
\qquad
\mathbb EQ_i^2
=\frac{2x_i^2}{(s_i+x_i)(s_i+2x_i)}
\le2p_i^2.
$$

When $s_i=0$, $Q_i=p_i=1$ and the same inequality holds. Therefore

$$
Z_{M_0}(a)
\le\prod_{i\in S}\sqrt{1+2a_ip_i+2a_i^2p_i^2}
\le e^{\sum_i a_ip_i},
$$

because $e^{2b}\ge1+2b+2b^2$ for $b\ge0$. Compression proves the bound for every nonnegative activity vector, for this same fixed law.

Independent thinning proves admissibility of every $z\le p$. Since $\tau(x)\lambda_e\le1$, it applies to $z=\tau(x)x$. Under the degree budgets, $\lambda_e\le2-x_e\le2$, giving the stated improvements and the uniform half-retention bound. In particular, $\Lambda(x)\le1$ guarantees full retention for that input vector.

Finally take $R\in\mathcal R(G)$ for a triangle-free graph and choose unit Gram vectors $u_v$. The neighbors of each vertex are pairwise nonadjacent, so their vectors are orthonormal. For $r\ge2$, Bessel gives

$$
\sum_{v\in N(u)}|R_{uv}|^r
\le\sum_{v\in N(u)}|\langle u_u,u_v\rangle|^2\le1.
$$

Apply the degree-budget conclusion with $x_e=|R_e|^r$. $\square$

### 5.3. Optimization and retention on assembled blocks

**Corollary 5.3 (optimization and retention by blocks).** Suppose every block of $G$ is a book, a pentagon, or a complete bipartite graph $K_{2,m}$ with $m\ge2$. Then:

1. For every rational weight vector $w$, the value $\Phi_G(w)$ and an optimal vector in $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$ are computable exactly in polynomial time.
2. For every $R\in\mathcal R(G)$ and every real $r\ge2$, (1.1) can be realized with
   $$z_e=\rho_B(r)|R_e|^r\quad(e\in E(B)),$$
   where, simultaneously,
   $$
   \rho_B(r)=\begin{cases}
   1,&B=K_2\text{ or }C_5,\\
   \kappa_r(C_4),&B=K_{2,m},\ m\ge2,\\
   1/3,&B=B_m,\ m\ge1.
   \end{cases}\tag{5.6}
   $$
3. Each factor in (5.6) is best possible uniformly over matrices supported on its block. The full set of universally admissible factors constant on each block is the product of the corresponding closed intervals $[0,\rho_B(r)]$.

The resulting global law also satisfies (2.3). At $r=2$, the factor on every $K_{2,m}$ is $7/8$.

**Proof.** Proposition 4.1, Theorem 4.7, and Proposition 4.8 identify the local constants. Theorem 2.8 gives their full product of admissible intervals, and Corollary 2.9 gives the uniform constant for the graph. Every listed block has matching number at most two, so Corollary 4.4 shows that its local Poisson law satisfies (2.3). Apply the PSD budgets in (2.6) and Corollary 2.3 to preserve these homogeneous bounds in the assembled law. The optimization assertion follows from Theorem 3.4 because all nonbook blocks in the statement are triangle-free. $\square$

If the supplied matrix $R$ has rational entries and $r=2$, the construction has a compact rational description. The leaf-block splitting solves $Au=b$ over the rationals and allocates $b^Tu$; normalized local squares are $(M^B_{uv})^2/(d_{uB}d_{vB})$ when both diagonal factors are positive, and zero otherwise. Categorical probabilities are the rational diagonal budgets. Each local law is given by a singleton construction or a rational solution of the pair-capacity system. No square root or enumeration of all global matchings is needed.

### 5.4. Complete-graph constants and the Poisson series

In the notation of [12], the parameters called $r$ and $B$ correspond to $s$ and $2s-1$ in Corollary 5.4; here $r$ continues to denote the power exponent.

**Corollary 5.4 (complete-graph constants).** The constants below are independent of the exponent $r>0$. For $s\ge2$,

$$
\kappa_r(K_{2s-1})=\frac1{2s-1},
\qquad
\kappa_r(K_{2s})=\frac{\theta_s}{s(2s-1)},
\tag{5.7}
$$

where $\theta_s$ is the optimal expected matching size with Poisson comparison and common perfect-test means determined in [12, Theorems 3.1–3.2]. In particular,

$$
\kappa_r(K_4)=\frac{3-\sqrt3}{6},
\qquad
\kappa_r(K_5)=\frac15.
\tag{5.8}
$$

For even orders at least six, these constants are transcendental by [12, Theorem 3.2]. The bridge has $\kappa_r(K_2)=1$.

**Proof.** The all-ones correlation matrix belongs to $\mathcal R(K_n)$ and gives the all-ones powered vector for every $r>0$. Every other powered vector lies in the coordinate cube $[0,1]^{E(K_n)}$. Downward closure therefore gives the exact reduction

$$
\kappa_r(K_n)=\max\{t\in[0,1]:t\mathbf1\in\mathcal P(K_n)\}.
$$

For $n=2s-1$, a matching has at most $s-1$ edges, so uniform marginals $t$ require $\binom{2s-1}{2}t\le s-1$. Thus $t\le1/(2s-1)$. Sample a uniform perfect matching of $K_{2s}$ and remove the edge at one designated vertex. The remaining law has uniform marginals $1/(2s-1)$ and satisfies the full Poisson comparison by [12, Theorem 2.2 and Corollary 2.3]. This attains the bound.

For $n=2s$, uniform marginals $t$ give mass $s(2s-1)t$ and the same mean $st$ on every perfect test. The optimal-mass theorem in [12] bounds this mass by $\theta_s$ and constructs a Poisson law attaining it with uniform edge marginals. This proves (5.7).

On $K_4$, the value can also be seen directly from Theorem 4.3. A matching has size at most two, so $6t\le2$. Its three disjoint edge pairs have total mass at most $6t^2$, while normalization requires total pair mass at least $6t-1$. Hence

$$
6t^2-6t+1\ge0,\qquad 0\le t\le\frac13,
$$

which gives $t\le\tau:=(3-\sqrt3)/6$. At $t=\tau$, give each of the three two-edge matchings mass $2\tau^2$ and each of the six singleton matchings mass $\tau-2\tau^2$. Give the empty matching mass zero. These masses are nonnegative, sum to one, and meet the pair caps with equality, so Theorem 4.3 proves the Poisson bound. This recovers $\theta_2/6$ from [12].

For $K_5$, the uniform law on its fifteen two-edge matchings has edge marginal $1/5$ and pair mass $1/15\le2/25$, so Theorem 4.3 also gives a direct proof of the odd-order value. $\square$

Thus rational Poisson-admissible marginal data in Theorem 4.3 admit rational feasible laws, while the largest universal retention factor of a block can itself be irrational. Through Theorem 2.8, these complete-graph constants serve directly as local block factors alongside books and four-cycles.

### 5.5. Graphs with clique blocks

**Corollary 5.5 (clique-block graphs).** Suppose every block of $G$ is a clique and $G$ has an edge. Let $\omega$ be the largest block order. For every $r\ge2$,

$$
\kappa_r(G)=\min_{B\in\mathcal B(G)}\kappa_r(K_{|B|})
=\kappa_r(K_\omega).
\tag{5.9}
$$

Thus the constant is $1$ for $\omega=2$, is $1/\omega$ for odd $\omega$, is $(3-\sqrt3)/6$ for $\omega=4$, and is transcendental for even $\omega\ge6$. An edgeless graph has constant one.

**Proof.** The first identity is Corollary 2.9. The complete-graph constants are nonincreasing with the order: extend a matrix on $K_n$ to $K_m$, $m\ge n$, by a direct sum with an identity matrix, apply any universally valid law on $K_m$, and restrict its matching to the original vertices. This proves $\kappa_r(K_m)\le\kappa_r(K_n)$ and gives the second identity. The arithmetic assertions follow from Corollary 5.4. $\square$

**Table 1. Local rationality and retention results.** Retention entries use $r\ge2$; lower and upper bounds are labeled explicitly. Rational optimization refers to every rational objective and includes a rational optimal squared-coordinate vector.

| Block family | Rational quadratic optimization | Poisson retention |
|---|---|---|
| Bridge $K_2$ | Yes | $1$ |
| Book $B_m$, $m\ge1$ | Yes | $1/3$ |
| Four-cycle $C_4$ | Yes | Exact curve (4.7), from $7/8$ to $1$ |
| Pentagon $C_5$ | Yes | $1$ for every $r\ge2$ |
| Complete bipartite $K_{2,m}$, $m\ge2$ | Yes | The square curve $\kappa_r(C_4)$ |
| General triangle-free block | Yes | At least $1/2$; exactly $1$ for $r\ge4$ |
| Odd clique $K_{2s-1}$, $s\ge3$ | Not universally | $1/(2s-1)$ |
| Even clique $K_{2s}$, $s\ge2$ | Not universally | $\theta_s/[s(2s-1)]$ |
| Gem | Not universally (Appendix A) | At most $1/3$ |
| House | Not universally (Proposition 3.6) | At most $1/3$ |

Proposition 2.7 gives exact locality of universal rationality; Theorem 3.4 supplies rational optimizers and a polynomial-time algorithm for the positive rows. Theorem 2.8 combines retention factors through categorical matching laws. Thus the two columns use the same decomposition while retaining their distinct local hypotheses.

## 6. Formal companion

The Lean companion verifies the proved mathematical statements of this paper, from supported PSD matrices and the canonical blocks of a finite simple graph to the locality, optimization, and retention conclusions. It includes the recursive block extraction, both directions of the locality theorems, the exact rational optimizer with a polynomial bound on binary running time, the irrational graph optima, the powered retention curves, and the auxiliary claims in the examples and appendices. Table 2 lists the main endpoints. Declaration names have prefix `UnifiedPSD.`.

**Table 2. Main results in the formal companion.**

| Mathematical result | Lean declaration or module | Formal statement |
|---|---|---|
| Allocation and composition | `GraphAllocation`; `MatchingGenerating`; `GraphPoissonAllocation`; `GraphHomogeneousAllocation` | Supported matrix realization, signed deterministic selection, exact matching marginals, and product and homogeneous bounds for the same finite law |
| Recursive PSD extraction | `GraphBlockExtraction.exists_block_psd_decomposition`; `exists_block_adapter` | Every supported correlation matrix supplies its PSD pieces and diagonal budgets on the canonical blocks, including singular and zero-budget cases |
| Rationality locality | `GraphRationalityInduced.universallyRational_iff_induced_blocks` | Proposition 2.7 for the actual induced blocks of any finite graph |
| Retention locality | `GraphLocalityTheorems.heterogeneous_retention_iff_induced`; `kappa_eq_min_induced_blocks` | Theorem 2.8 with independent block exponents and Corollary 2.9 |
| Book oracle and lift | `BookRationalOracle`; `BookRealOracle`; `BookElliptopeHull`; `BookSemidefiniteLift` | The exact signed support formula, rational attaining squares, the convex hull identity, and its quadratic-size semidefinite lift |
| Global rational optimization | `BinaryGraphOptimizer.run_correct`; `run_computes`; `run_tm2`; `checked_correct` | On graphs whose blocks are books or triangle-free, the concrete optimizer receives only the graph and its rational weights, computes an optimum and realizing rational squares, and has polynomial binary running time |
| Chordal boundary and irrational obstructions | `GraphChordalRationality.chordal_four_conditions`; `GraphGemRationality.phi_integer_witness`; `GraphHouse.phi_integer_witness` | The chordal classification and the exact weighted optima of the graph witnesses |
| Pair capacities and dual tests | `GraphPairCapacity.graph_poisson_iff_pair_capacities`; `PairPackingDual`; `PairDualBinary` | The complete finite criterion, attained duality, and the binary and mass tests |
| Square curve and threshold | `GraphC4.kappa_square_two`; `C4CurveTheorem`; `C4ThresholdEnclosure` | The sharp quadratic factor, the full powered curve, all maximizing regimes, and the rational enclosure of the contact threshold |
| Exact block families | `GraphPentagon`; `GraphK2m`; `RankTwoBlockRetention`; `GraphCliqueArithmetic` | The pentagon, width-two, matching-number-two, and clique-block conclusions |
| Local minima and concentration | `LocalMinimumTheorem`; `LocalMinimumRetention`; `PoissonChernoff` | The actual finite matching law, exact marginals, instance retention bounds, and the stated concentration inequality |
| Thresholds and global laws | `GraphFullThreshold`; `GraphClassThresholds`; `GraphCommonBlockTheorem` | Finiteness and attainment of retention thresholds and the sharp homogeneous laws on the assembled class |
| Effective compact law | `RationalComputedSharpLaw.compute_correct` | For the block class of Corollary 5.3 at $r=2$, computed rational local tables and a compact matching law from a rational supported correlation matrix |
| Auxiliary examples and discussion | `SupplementalManuscriptAudit`; `MixedBookSquareAudit`; `TriangleCycleFamilyAudit` | The printed examples, wheel structure, infimum bounds, and the universal triangle-cycle family, including its conditional consequence under Conjecture 7.1 |

On the recognized class of graphs with book or triangle-free blocks, the optimizer transports rational squared coordinates and a feasible assignment of vertices to blocks. A real supported PSD matrix appears as an existential witness in its correctness theorem. The `checked` front end verifies membership in this class before returning a success tag. The local book routine applies unchanged to selected induced subgraphs by setting all other objective weights to zero, so the same argument covers negative weights. The triangle-free routine is a concrete exact weighted-matching algorithm; it receives no optimization or separation oracle.

The arithmetic proof uses one positive integer denominator for all dynamic-programming messages. If $m$ is the number of edges and $L$ bounds the binary lengths of the original rational weights, the formal construction gives

$$
0<D\le 2^{64(L+1)(m+32m^2)},
\qquad \operatorname{den}(M)\mid D
$$

for every intermediate dynamic-programming message $M$. Bounds for numerators, modified weights, internal matching computations, and output coordinates are proved separately. The final computational theorem is a bound on a binary Turing machine, with all local routines and graph preprocessing instantiated.

The [formal companion](../05_formalization/companion-en.md) gives the complete statement map and reproduction commands. The [source guide](../05_formalization/source/README.md) identifies the pinned Lean `4.35.0-rc3` and Mathlib versions. The final audit checks exact kernel types and transitive dependencies, permits only `propext`, `Classical.choice`, and `Quot.sound`, and binds the source and compiled-object hashes. The original 200 audited endpoints retain their historical identity; the added closure endpoints have a separate inventory. Conjecture 7.1 and the questions explicitly left open in Section 7 remain open.

## 7. Further questions

### 7.1. Rationality beyond chordal graphs

Proposition 2.7 reduces universal rationality to blocks. The positive class in Theorem 3.4 and the obstructions in Section 3 leave the following possibility.

**Conjecture 7.1.** A graph is universally rational if and only if each block is a book or triangle-free.

The house supports the necessity asserted in Conjecture 7.1 but does not establish it. The five-vertex wheel $W_4:=K_1\vee C_4$ is a further test: it is one nonchordal block with triangles, is not a book, and has no induced $K_4$, gem, or house. Universal rationality of $W_4$ would refute Conjecture 7.1; an irrational optimum would provide another obstruction.

A related family consists of a triangle and a chordless cycle $C_k$, $k\ge4$, sharing exactly one edge. The case $k=4$ is the house. Under Conjecture 7.1, these graphs would form an infinite family of minimal forbidden induced subgraphs: each is a two-connected graph with a triangle that is not a book, whereas every proper induced subgraph has only triangle-free blocks and possibly one triangle. The cases $k\ge5$ therefore offer a systematic extension of the house calculation.

### 7.2. Sharp retention constants and thresholds

For the quadratic exponent, Proposition 5.2 gives the lower bound below. The upper bound follows from the bipartite graph $C_4$ and its sharp value $\kappa_2(C_4)=7/8$ in Theorem 4.6:

$$
\frac12\le\inf_{G\text{ triangle-free}}\kappa_2(G)
\le\inf_{G\text{ bipartite}}\kappa_2(G)\le\frac78.
$$

The exact values of these infima, and whether they agree, remain open. Theorem 2.8 reduces each problem to blocks. Proposition 4.8 determines the curves of $C_5$ and $K_{2,m}$, and Corollary 4.9 covers every triangle-free graph whose blocks have matching number at most two. Further local obstructions must therefore involve blocks of larger matching number.

Proposition 5.1 settles when the full-retention threshold is finite. Proposition 4.8 gives threshold two for the pentagon and the square threshold for every $K_{2,m}$ with $m\ge2$. The sharp universal triangle-free threshold remains open. The current universal interval is $r_0(C_4)\le r_{\mathrm P}\le4$. Mixed exponents have a direct interpretation: a square block above its threshold has factor one, while another block can retain its own exponent and local factor in Theorem 2.8.

## Appendix A. The gem obstruction

This appendix gives the full upper bound, an attaining construction, and the arithmetic obstruction used in Theorem 3.5. The upper bound ranges over every feasible Gram representation.

Let the gem have apex $0$ and path $1-2-3-4$. Give its edges the weights

$$
w_{01}=-1,\quad w_{02}=w_{03}=1,\quad w_{04}=-1,
\qquad w_{12}=w_{34}=1,\quad w_{23}=-1.
$$

The prescribed nonedges are $13,14,24$.

**Proposition A.1 (exact gem optimum).** Define

$$
H(\lambda)=2+\lambda-\lambda^2+\frac{2\lambda^3}{(\lambda+2)^2},
\qquad P(\lambda)=2\lambda^4+9\lambda^3+6\lambda^2+4\lambda-8.
\tag{A.1}
$$

Then $\Phi=H(\lambda_*)$, where $\lambda_*$ is the unique positive root of $P$. Moreover $9/4<\Phi<5/2$, and $\Phi$ is irrational.

### A.1. Reduction of an arbitrary realization

Let $u_1,u_2,u_3,u_4$ be the path's unit Gram vectors. Successive sign changes along the path make

$$
x=\langle u_1,u_2\rangle\ge0,\qquad
y=\langle u_2,u_3\rangle\ge0,\qquad
z=\langle u_3,u_4\rangle\ge0.
$$

These sign changes preserve squared coordinates and the projectors $P_i=u_iu_i^T$. Put $\delta_1=1-x^2$ and $\delta_2=1-z^2$. Ordering the path vectors as $(u_1,u_4,u_2,u_3)$ gives an identity principal block on the first two coordinates. Its Schur complement is

$$
\begin{pmatrix}\delta_1&y\\y&\delta_2\end{pmatrix}\succeq0.
$$

Consequently,

$$
0\le \delta_1,\delta_2\le1,\qquad y\ge0,\qquad y^2\le \delta_1\delta_2.
\tag{A.2}
$$

For the apex, define $T=P_2+P_3-P_1-P_4$ and
$\lambda=\max\{0,\lambda_{\max}(T)\}$. A unit apex in a top eigendirection attains the positive eigenvalue; an extra orthogonal direction permits value zero. Thus optimizing the apex gives exactly

$$
2-\delta_1-\delta_2-y^2+\lambda.
\tag{A.3}
$$

The bound $T\preceq P_2+P_3\preceq2I$ implies $0\le\lambda\le2$. If $\lambda=0$, (A.3) is at most two. Suppose henceforth that $\lambda>0$.

### A.2. The spectral constraint and a uniform scalar bound

Write $U=[u_1,u_4]$ and $W=[u_2,u_3]$. The columns of $U$ are orthonormal, so $UU^T$ is an orthogonal projection and

$$
(\lambda I+UU^T)^{-1}
=\frac1\lambda I-\frac1{\lambda(\lambda+1)}UU^T.
$$

Set $K=\lambda I+UU^T\succ0$. Taking the two Schur complements of the block matrix $\begin{pmatrix}K&W\\W^T&I_2\end{pmatrix}$ shows that $WW^T\preceq K$ if and only if $W^TK^{-1}W\preceq I_2$. Hence

$$
T\preceq\lambda I
\quad\Longleftrightarrow\quad
W^T(\lambda I+UU^T)^{-1}W\preceq I_2.
$$

Substituting the path Gram entries and multiplying by $\lambda(\lambda+1)>0$ yields

$$
M(\lambda)=
\begin{pmatrix}
\lambda^2-\delta_1&-(\lambda+1)y\\
-(\lambda+1)y&\lambda^2-\delta_2
\end{pmatrix}\succeq0.
$$

At the actual positive largest eigenvalue, this matrix is singular. Indeed, if $T\xi=\lambda \xi$ with $\xi\ne0$, then $W^T\xi\ne0$: otherwise $\lambda\|\xi\|^2=-\|U^T\xi\|^2\le0$. Also
$\xi=(\lambda I+UU^T)^{-1}W(W^T\xi)$, so $W^T\xi$ is a nonzero kernel vector of $I_2-W^T(\lambda I+UU^T)^{-1}W$. Therefore

$$
\lambda^2\ge \delta_1,\delta_2,
\qquad
(\lambda^2-\delta_1)(\lambda^2-\delta_2)=y^2(\lambda+1)^2.
\tag{A.4}
$$

Let $\Delta=\delta_1+\delta_2$. Expanding (A.4) and using $\delta_1\delta_2\ge y^2$ gives

$$
\Delta=\lambda^2+\frac{\delta_1\delta_2-y^2(\lambda+1)^2}{\lambda^2}
\ge\lambda^2-y^2-\frac{2y^2}{\lambda}.
\tag{A.5}
$$

The arithmetic–geometric mean inequality applied to the nonnegative factors in (A.4) gives
$2\lambda^2-\Delta\ge2(\lambda+1)y$. Since $\Delta\ge2\sqrt{\delta_1\delta_2}\ge2y$, it follows that

$$
y\le\frac{\lambda^2}{\lambda+2}.
\tag{A.6}
$$

Combining (A.3), (A.5), and (A.6) gives the uniform upper bound

$$
2-\Delta-y^2+\lambda
\le2+\lambda-\lambda^2+\frac{2y^2}{\lambda}
\le H(\lambda).
\tag{A.7}
$$

### A.3. Attainment

For any $0<\lambda\le2$, set $y=\lambda^2/(\lambda+2)\in(0,1]$ and choose

$$
u_1=e_1,\quad u_4=e_2,\quad
u_2=\sqrt{1-y}\,e_1+\sqrt y\,e_3,\quad
u_3=\sqrt{1-y}\,e_2+\sqrt y\,e_3.
\tag{A.8}
$$

The vectors are unit and satisfy the required nonedge orthogonalities. Their path correlations give $\delta_1=\delta_2=y$, so (A.5)–(A.7) are equalities.

On the span of $(e_1+e_2)/\sqrt2$ and $e_3$, the operator $T$ is represented by

$$
\begin{pmatrix}
-y&\sqrt{2y(1-y)}\\
\sqrt{2y(1-y)}&2y
\end{pmatrix}.
$$

Its characteristic equation is $t^2-yt-2y=0$. Since $\lambda^2=y(\lambda+2)$, its positive eigenvalue is $\lambda$ and the other eigenvalue is $y-\lambda<0$. The perpendicular direction $(e_1-e_2)/\sqrt2$ has eigenvalue $-y$. An explicit apex is the normalization of

$$
\sqrt{y(1-y)}(e_1+e_2)+(\lambda+y)e_3.
$$

This vector is nonzero and is a $\lambda$-eigenvector. The resulting objective is $H(\lambda)$. At $\lambda=0$, take $u_1=u_2=e_1$, $u_3=u_4=e_2$, and an orthogonal apex; this gives $H(0)=2$. Hence

$$
\Phi=\max_{0\le\lambda\le2}H(\lambda).
\tag{A.9}
$$

### A.4. The maximizing root and irrationality

Differentiation gives

$$
H'(\lambda)=-\frac{P(\lambda)}{(\lambda+2)^3},
\qquad
P'(\lambda)=8\lambda^3+27\lambda^2+12\lambda+4>0
\quad(\lambda\ge0).
$$

Since $P(0)=-8$ and $P(2)=128$, $P$ has one positive root $\lambda_*$, and $H$ increases before that root and decreases afterward. In particular it is the unique maximizer in (A.9). Exact rational bounds are

$$
P(13/20)=-2909/80000<0<32/81=P(2/3).
$$

The polynomial of the optimum can be verified by a direct identity. Define

$$
Q(v)=4v^4+171v^3-1367v^2+3684v-3436
$$

and

$$
\begin{aligned}
J(\lambda)={}&\lambda^8-5\lambda^7-26\lambda^6-33\lambda^5
+43\lambda^4+84\lambda^3\\
&-156\lambda^2-496\lambda-416.
\end{aligned}
$$

For $\lambda\ne-2$, expansion gives

$$
(\lambda+2)^8Q(H(\lambda))=P(\lambda)^2J(\lambda).
\tag{A.10}
$$

One way to check (A.10) is to substitute
$H(\lambda)=(-\lambda^4-\lambda^3+2\lambda^2+12\lambda+8)/(\lambda+2)^2$ and clear the denominator. At $\lambda_*$ the right side vanishes, while $\lambda_*+2>0$, proving $Q(\Phi)=0$ without an irreducibility calculation or a numerical root identification.

Finally,

$$
H(2/3)=\frac{83}{36}>\frac94,
\qquad
\frac52-H(\lambda)
=\frac{2\lambda^4+2\lambda^3+(\lambda-2)^2}{2(\lambda+2)^2}>0
\quad(\lambda\ge0).
\tag{A.11}
$$

The numerator in the second expression is positive at zero and for every positive $\lambda$. Thus $9/4<\Phi<5/2$. A rational root of $Q$ in lowest terms has denominator dividing its leading coefficient four. Such numbers are integer multiples of $1/4$, and none lies strictly between $9/4$ and $10/4$. Therefore $\Phi$ is irrational. This proves Proposition A.1. $\square$

The construction is a five-vertex 2-tree with weights in $\{-1,1\}$. It gives an arithmetic obstruction to extending universal rational output beyond books within 2-trees.

**Corollary A.2 (the positive-root scalar endpoint).** The polynomial $P$ has exactly one nonnegative root. Every such root $\lambda$ satisfies

$$
\frac{13}{20}<\lambda<\frac23,
\qquad \frac94<H(\lambda)<\frac52,
\qquad H(\lambda)\notin\mathbb Q.
$$

**Proof.** Strict monotonicity of $P$ on the nonnegative half-line, its displayed endpoint values, and continuity give existence, uniqueness, and the interval for $\lambda$. On this entire interval,

$$
\begin{aligned}
4(\lambda+2)^2\bigl(H(\lambda)-9/4\bigr)
&=-4\lambda^4-4\lambda^3-\lambda^2+12\lambda-4\\
&>-4(2/3)^4-4(2/3)^3-(2/3)^2+12(13/20)-4\\
&=\frac{559}{405}>0.
\end{aligned}
\tag{A.12}
$$

This gives the strict lower bound without comparing $H(\lambda)$ with a maximum or with a witness value. The upper bound is (A.11). Identity (A.10) gives $Q(H(\lambda))=0$, and the rational-root argument above proves irrationality. $\square$

## Appendix B. An arithmetic certificate for the four-cycle threshold

This appendix encloses the threshold in Theorem 4.7 by exact rational arithmetic and explicit bounds for series remainders.

**Proposition B.1 (certified threshold enclosure).** The full-retention
threshold of the four-cycle satisfies

$$
2.457914286470267<r_0<2.457914286470268.
\tag{B.1}
$$

**Proof.** Use the notation $F_\rho(\theta)=J_{\rho,1}(\theta)$ from
the proof of Theorem 4.7. All the following terminating decimals denote
exact rational numbers:

$$
\begin{aligned}
r_-&=2.457914286470267,& r_+&=2.457914286470268,\\
\rho_-&=r_-/2,&\rho_+&=r_+/2,\\
\theta_w&=0.24289184930011182,\\
\theta_-&=0.24289184930011180707,&
\theta_+&=0.24289184930011180709.
\end{aligned}
\tag{B.2}
$$

The exact rational series bounds described below give

$$
\begin{aligned}
F_{\rho_-}(\theta_w)-1
&>2.3304\cdot10^{-16},\\
F'_{\rho_+}(\theta_-)/\rho_+
&>1.0785\cdot10^{-20},\\
F'_{\rho_+}(\theta_+)/\rho_+
&<-1.7278\cdot10^{-20},\\
(1-\theta_-)^{\rho_+}+2\theta_+^{\rho_+}
-2\theta_+^{2\rho_+}-1
&<-2.7023\cdot10^{-17}.
\end{aligned}
\tag{B.3}
$$

The first inequality rules out full retention at $r_-$. The next two
place an interior local maximum of $F_{\rho_+}$ in
$[\theta_-,\theta_+]$. The sign analysis in (4.12) shows that there is
at most one interior local maximum. On this entire interval,

$$
F_{\rho_+}(\theta)
\le(1-\theta_-)^{\rho_+}+2\theta_+^{\rho_+}
-2\theta_+^{2\rho_+}<1.
$$

Here the first summand decreases with $\theta$, and the function
$v\mapsto2v-2v^2$ increases on $[0,1/2]$. Together with
$F_{\rho_+}(0)=1$ and $F_{\rho_+}(1/2)<1$, this proves full retention
at $r_+$. In fact $F_{\rho_+}(\theta)<1$ for every positive
$\theta\le1/2$. Since Theorem 4.7 proves an interior contact at the
threshold itself, $r_0<r_+$. The lower inequality is also strict,
because the obstruction at $r_-$ has a strictly positive gap.
This proves (B.1). $\square$

### B.1. Exact power enclosures

For rational $0<q\le1$, set $z=(1-q)/(1+q)$ and
$L_n(z)=2\sum_{j=0}^{n-1}z^{2j+1}/(2j+1)$. The positive-term
expansion of the logarithm and a geometric tail give

$$
L_n(z)\le-\log q\le
L_n(z)+\frac{2z^{2n+1}}{(2n+1)(1-z^2)}.
\tag{B.4}
$$

For rational $y\ge0$ and $y<m+2$, write
$E_m(y)=\sum_{j=0}^{m}y^j/j!$ and
$R_m(y)=y^{m+1}/[(m+1)!(1-y/(m+2))]$. Since the ratios of successive
omitted terms are at most $y/(m+2)$,

$$
E_m(y)\le e^y\le E_m(y)+R_m(y).
\tag{B.5}
$$

If $0\le\ell\le-\log q\le u$, with rational endpoints $\ell,u$, and $\gamma\ge0$ is rational, with
$\gamma u<m+2$, reciprocation yields the entirely rational bounds

$$
\frac{1}{E_m(\gamma u)+R_m(\gamma u)}
\le q^\gamma\le\frac{1}{E_m(\gamma\ell)}.
\tag{B.6}
$$

The verifier uses $n=110$, $m=90$, and outward rounding to a rational
grid of spacing $10^{-60}$. All subsequent operations use exact
fractions. The cases $q=1$ or $\gamma=0$ return the exact value one.
The condition in (B.5) is checked for every evaluation.

For the derivative signs, the expression evaluated is

$$
F'_\rho(\theta)/\rho
=2\theta^{\rho-1}(1-2\theta^\rho)
-(1-\theta)^{\rho-1}.
$$

The factor $1-2\theta^\rho$ is positive at both test points, so the
interval products have their usual positive-factor bounds. For the
first and last lines of (B.3), monotonicity of $2v-2v^2$ on $[0,1/2]$
allows the lower or upper power bound to be substituted before evaluating
that polynomial. This avoids unnecessary loss from treating its two
terms independently.

### B.2. Exact computation

The supplementary script `verify_c4_power_curve.py` evaluates the rational bounds above with exact fractions and reconstructs all four strict inequalities in (B.3). It also checks the identity at $r=2$ underlying the value $7/8$. The resulting enclosures are recorded in `c4_power_curve_certificate.json`.

A separate high-precision evaluation gives $r_0\approx2.4579142864702678960$ and $\theta_0\approx0.2428918493001118200$, consistent with (B.1).

## Appendix C. The exact irrational optimum of the house

This appendix proves Proposition 3.6. It first gives a finite-branch reduction for arbitrary signed weights, then bounds the only branch that can exceed the two rational alternatives. All vector spaces in the argument are real.

### C.1. Diagonal coupling and two-coordinate support

The following form of the support argument from Section 3 permits a variable coupling between the two side directions of the house.

**Lemma C.1 (diagonal-coupling support).** Let $D_a,D_b,D_0$ be real diagonal matrices of the same positive order, and let $c\in\mathbb R$. The maximum

$$
\max_{\|u\|=\|v\|=1}
\left(u^TD_a u+v^TD_b v+c(u^TD_0v)^2\right)
\tag{C.1}
$$

has a maximizing pair whose combined coordinate support has size at most two.

**Proof.** Order one is immediate. If $c=0$, choose a maximizing coordinate separately for each diagonal quadratic form. Suppose $c\ne0$, and first assume the entries $b_i$ of $D_b$ are distinct. Choose a global maximizing pair $(u,v)$, with $v$ a unit top eigenvector of

$$
D_b+c(D_0u)(D_0u)^T,
$$

and write its eigenvalue as $\mu$. If $\mu\ne b_i$ for every $i$, the eigenvector equation, with $p_i=u_i^2$, gives

$$
\sum_i p_i=1,\qquad
\sum_i\frac{d_i^2p_i}{\mu-b_i}=\frac1c,
\qquad p_i\ge0,
\tag{C.2}
$$

where $d_i$ are the entries of $D_0$. Indeed, $\langle D_0u,v\rangle$ cannot vanish, since otherwise $v$ would be an eigenvector of $D_b$ with eigenvalue $\mu$.

Maximize $\sum_i a_ip_i$ on the nonempty polytope (C.2). An extreme maximizer $p'$ has at most two positive entries: three positive entries would admit a nonzero perturbation supported there that preserves both equalities. Set $u'_i=\sqrt{p'_i}$. The vector

$$
w=(\mu I-D_b)^{-1}D_0u'
$$

is nonzero by (C.2), and the same equality gives
$(D_b+c(D_0u')(D_0u')^T)w=\mu w$. Thus $v'=w/\|w\|$ has support contained in that of $u'$, and the objective of $(u',v')$ is

$$
\sum_i a_ip'_i+\mu\ge\sum_i a_ip_i+\mu.
$$

The right side is the original global maximum. The new pair is feasible, so equality holds. This comparison works for both signs of $c$; it does not require $\mu$ to remain the top eigenvalue after replacing $u$.

If $\mu=b_j$, the $j$th eigenvector equation implies $d_ju_j=0$. Otherwise it would force $\langle D_0u,v\rangle=0$, after which distinctness of the $b_i$ would give $v=\pm e_j$, a contradiction. Hence $e_j$ is also a top eigenvector of the original update. When $d_j\ne0$, one has $u_j=0$; choose $i\ne j$ maximizing $a_i$ and use $(u',v')=(e_i,e_j)$. When $d_j=0$, choose any $i$ maximizing $a_i$ and use the same pair. Its coupling is zero, and its objective is at least the original maximum, so it is again a global maximizer.

Finally, approximate $D_b$ by diagonal matrices with distinct entries. Changing its entries by at most $\varepsilon$ changes either the unrestricted maximum or the maximum over pairs with combined support of size at most two by at most $\varepsilon$. The latter domain is a finite union of compact sets. Equality of the two maxima therefore passes to the limit, and the restricted maximum is attained. $\square$

### C.2. Three branches for the house

Label the cycle of the house $1,2,3,4$ and join the roof vertex $5$ to $1,2$. Write

$$
(a,b,c,d,\alpha,\beta)
=(w_{14},w_{23},w_{12},w_{34},w_{15},w_{25}).
$$

Let $T(\alpha,\beta,c)$ denote the optimum on the triangle with edge weights $w_{15}=\alpha$, $w_{25}=\beta$, and $w_{12}=c$, as given by Proposition 3.2. Define

$$
M_{C_4}(a,b,c,d)=\max\{0,a,b,c,d,a+b,c+d\}
$$

and, for $0\le t,p,q\le1$, put

$$
\begin{aligned}
S_w(t,p,q)={}&dt^2+(1-t^2)(ap+bq)
+\alpha(1-p)+\beta(1-q)\\
&+c\bigl((1-p)(1-q)+t^2pq\bigr)
+2|c|t\sqrt{pq(1-p)(1-q)}.
\end{aligned}
\tag{C.3}
$$

**Proposition C.2 (finite-branch identity).** For every real weight vector,

$$
\Phi_{\mathrm{house}}(w)=
\max\left\{M_{C_4}(a,b,c,d),\;
T(\alpha,\beta,c)+\max(0,d),\;
\max_{0\le t,p,q\le1}S_w(t,p,q)\right\}.
\tag{C.4}
$$

**Proof.** Switch signs of the Gram vectors so that $R_{34}=t\ge0$. For $t<1$, choose

$$
u_3=e_1,\qquad u_4=te_1+\sqrt{1-t^2}\,e_2.
$$

The nonedges $13,24$ force the components of $u_1,u_2$ in this plane to lie, respectively, along $e_2$ and $\sqrt{1-t^2}e_1-te_2$. Their remaining components lie in a common orthogonal space. The nonedges $35,45$ place $u_5$ in that space. Choose $u_5$ as its first coordinate; two additional coordinates suffice for the remaining components of $u_1,u_2$.

Consequently, for fixed $t$, optimizing $u_1,u_2$ is exactly (C.1), plus $dt^2$, with

$$
\begin{aligned}
D_a&=\operatorname{diag}\bigl(a(1-t^2),\alpha,0,0\bigr),\\
D_b&=\operatorname{diag}\bigl(b(1-t^2),\beta,0,0\bigr),\\
D_0&=\operatorname{diag}(-t,1,1,1).
\end{aligned}
\tag{C.5}
$$

The first coordinate is the side direction, the second is the roof direction, and the last two are common additional directions. Conversely, every pair of unit coordinate vectors in (C.5) gives a feasible house representation. At $t=1$, the displayed construction remains feasible. An arbitrary feasible representation at this endpoint has $R_{14}=R_{23}=0$ and is represented by taking both side coordinates zero: after fixing $u_5$, at most two common additional directions are needed. Thus the endpoint is included without a limiting assumption.

Lemma C.1 leaves four types of coordinate pairs. A side direction with an additional direction, or two additional directions, makes the roof correlations zero. Its value is bounded by $M_{C_4}$. To see this bound directly, write the Gram matrix of the base square in bipartite form $\left(\begin{smallmatrix}I&C\\C^T&I\end{smallmatrix}\right)$. Positive semidefiniteness makes $C$ a contraction, so the squares of its entries form a nonnegative matrix with row and column sums at most one. They lie in the bipartite matching polytope. The maximum of any signed objective on that polytope is $M_{C_4}$, and every matching is realized by assigning one common unit vector to each matched pair and orthogonal vectors to all other vertices.

A roof direction with an additional direction gives zero side correlations. The triangle contributes at most $T(\alpha,\beta,c)$ and the bottom edge at most $\max(0,d)$. These values are attained simultaneously by putting the triangle and the two bottom vertices in orthogonal spaces.

For a side direction with the roof direction, let $p,q$ be the squared side coordinates of $u_1,u_2$. Their squared roof coordinates are $1-p,1-q$. The center correlation has the form
$-t\sqrt{pq}\pm\sqrt{(1-p)(1-q)}$. Choosing the relative sign to maximize its contribution with coefficient $c$ gives exactly (C.3). Conversely, every parameter triple in (C.3) is feasible, with that sign choice. This proves both inequalities in (C.4). $\square$

### C.3. One sum-of-squares certificate and an attaining configuration

For the weights in Proposition 3.6,

$$
(a,b,c,d,\alpha,\beta)=(1,1,-1,0,2,2),
$$

the square branch in (C.4) equals $2$. The triangle branch equals $3$: if $h=|\langle u_1,u_2\rangle|$, maximizing the roof vector gives $2(1+h)-h^2=3-(1-h)^2\le3$, with equality at $h=1$.

The remaining branch is

$$
S(t,p,q)=3-pq-(p+q+pq)t^2
+2t\sqrt{pq(1-p)(1-q)}.
\tag{C.6}
$$

Set $y=(3\sqrt2-4)/2$, $V=20-12\sqrt2$, $D=p+q+pq$, and $B=\sqrt{pq(1-p)(1-q)}$. A single identity gives the global bound:

$$
\ D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.\ 
\tag{C.7}
$$

To verify it, expand both sides and use $B^2=pq(1-p)(1-q)$, $2y^2=17-12\sqrt2$, and $8y=12\sqrt2-16$. For $D>0$, every term on the right is nonnegative, so $S(t,p,q)\le V$. If $D=0$, nonnegativity of $p,q$ forces $p=q=0$ and $S=3$. Since $\sqrt2<17/12$, one has $V>3$. Thus every branch of (C.4) is at most $V$, including the degenerate case.

Within the scalar branch, equality holds exactly when $p=q=y$ and $t=\sqrt2-1$. If $pq=0$, then $B=0$ and $S\le3<V$. Otherwise the positive coefficients in (C.7) force $p=q=y$ and $Dt=B$. Since $0<y<1$ and $(2+y)(\sqrt2-1)=1-y$, the latter equality gives $t=\sqrt2-1$. Conversely, these parameters make every term on the right of (C.7) zero.

To attain the bound, set $t=\sqrt2-1$ and use the following unit vectors in $\mathbb R^3$:

$$
\begin{aligned}
u_3&=e_1,&
u_4&=te_1+\sqrt{1-t^2}\,e_2,&
u_5&=e_3,\\
u_1&=\sqrt y\,e_2+\sqrt{1-y}\,e_3,\\
u_2&=\sqrt y\bigl(\sqrt{1-t^2}\,e_1-te_2\bigr)
+\sqrt{1-y}\,e_3.
\end{aligned}
\tag{C.8}
$$

Here $0<t,y<1$. The vectors have unit norms, and their inner products on $13,24,35,45$ vanish. Their relevant squared correlations are

$$
\begin{aligned}
R_{12}^2&=12-8\sqrt2,\\
R_{14}^2=R_{23}^2&=10-7\sqrt2,\\
R_{15}^2=R_{25}^2&=3-\tfrac32\sqrt2.
\end{aligned}
\tag{C.9}
$$

Thus the objective equals

$$
-(12-8\sqrt2)+2(10-7\sqrt2)
+4\left(3-\tfrac32\sqrt2\right)
=20-12\sqrt2.
$$

The Gram matrix of (C.8) belongs to $\mathcal R(\mathrm{house})$, so the upper bound is attained. The value is irrational because $\sqrt2$ is irrational. This proves Proposition 3.6. $\square$

## Appendix D. Exact retention on the pentagon and width-two blocks

### D.1. Binary tests from the pair-capacity dual

Let $G$ have matching number at most two, and let $z\ge0$. Its compatibility graph has vertex set $E(G)$, with adjacency when two edges are disjoint. Write $\mathcal D=\mathcal D(G)$. By Theorem 4.3, $z$ is Poisson-admissible precisely when the maximum of $\sum_{\{e,f\}\in\mathcal D}q_{ef}$, subject to

$$
0\le q_{ef}\le2z_ez_f,\qquad
\sum_{f:\{e,f\}\in\mathcal D}q_{ef}\le z_e,
$$

is at least $z(E)-1$. Linear programming duality writes this maximum as

$$
\min_{u\in[0,1]^{E(G)}}
\left(\sum_e z_eu_e+
2\sum_{\{e,f\}\in\mathcal D}z_ez_f(1-u_e-u_f)_+\right).
\tag{D.1}
$$

Indeed, use nonnegative variables $u_e$ for the incidence budgets and eliminate the variables for the pair caps. Replacing any $u_e>1$ by $1$ leaves its incident positive-part terms zero and cannot increase the objective.

The reduction to binary tests can also be obtained directly from finite
capacitated flow. Put $m=\sum_e z_e$ and
$c_{ef}=2z_ez_f$ for compatible edges, with $c_{ef}=0$ otherwise.
Double the edge index set and assign vertex budgets $z_e$ on both
sides. The max-flow/min-cut criterion, followed by symmetrization of the
flow, says that the required pair masses exist exactly when
$$
C(A,B):=z(E\setminus A)+z(B)+
\sum_{e\in A,\,f\notin B}c_{ef}\ \ge\ 2(m-1)
\qquad(A,B\subseteq E).
$$
This criterion also proves the attained primal-dual equality (D.1).
A binary dual vector is the complement of the indicator of a set
$S$; its dual inequality is precisely (D.2).

$$
F_z(S):=1-\sum_{e\in S}z_e+
2\sum_{\substack{\{e,f\}\in\mathcal D\\e,f\in S}}z_ez_f\ge0.
\tag{D.2}
$$

At the all-half vector it is $z(E)/2\ge z(E)-1$, or $z(E)\le2$. These tests imply feasibility of a single law through Theorem 4.3.

To round a doubled cut, let
$T=\{e:(e\in A)\Longleftrightarrow(e\in B)\}$.
Suppose the compatibility graph induced by $T$ is bipartite, with
color classes $T_0,T_1$, and set
$S_i=(A\setminus B)\cup T_i$.
Expanding the two binary slacks gives
$$
F_z(S_0)+F_z(S_1)\ \le\ C(A,B)-2(m-1).
$$
Indeed, the linear terms agree, while a compatible pair inside $T$
has opposite colors and contributes to neither quadratic term.
All other pair contributions are bounded by their corresponding cut
capacities. Thus the binary tests imply every cut inequality whenever
the compatibility graph is bipartite.

For the compatibility pentagon, the same rounding applies when
$A\ne B$: then $T$ omits a vertex, and the remaining compatibility
graph is bipartite. If $A=B$, nonnegative capacities give
$C(A,A)\ge m$, which is at least $2(m-1)$ when $m\le2$.
Consequently the binary tests suffice in the bipartite case; for the
pentagon they suffice together with the all-half test $m\le2$.
Necessity follows by evaluating (D.1) at those same dual vectors.
In both cases these finitely many tests therefore produce one law
satisfying all Poisson inequalities simultaneously, by Theorem 4.3.

### D.2. Full retention on the pentagon

Let $z$ be the cyclic vector of squared edge correlations of a matrix in $\mathcal R(C_5)$. Adjacent coordinates have sum at most one by Bessel's inequality. Also $z(E)\le2$, since the quadratic image lies in the matching polytope [2]. The compatibility graph is itself a pentagon. Thus the all-half test holds, and it remains to prove (D.2).

For $|S|\le1$, the result is immediate. For two meeting edges use the adjacent-sum bound. For two disjoint edges use

$$
1-u-v+2uv=(1-u)(1-v)+uv\ge0
\qquad(0\le u,v\le1).
\tag{D.3}
$$

Three consecutive edges, with squared correlations $a,b,c$, form an induced four-vertex path. Its principal determinant gives $1-a-b-c+ac\ge0$, which implies (D.2). Any other set of three edges consists of an adjacent pair and an edge disjoint from both; apply (D.3) to the pair's sum and the third coordinate.

For four successive edges $a,b,c,d$, put $x=1-b-c\ge0$. The two principal four-vertex path determinants give nonnegative slacks

$$
u=x-a(1-c),\qquad v=x-d(1-b).
$$

Writing $F=F_z(S)=x-a(1-2c)-d(1-2b)+2ad$, direct expansion gives

$$
xF=uv+acv+bdu+ad(1-3bc).
\tag{D.4}
$$

Every term is nonnegative, because

$$
1-3bc=\tfrac14+\tfrac34(b-c)^2
+\tfrac34(1-b-c)(1+b+c)\ge\tfrac14.
$$

If $x>0$, this proves $F\ge0$. If $x=0$ and $b,c<1$, the slack constraints force $a=d=0$, giving $F=0$. The two remaining endpoints are $b=1,c=0$, which forces $a=0$ and gives $F=d$, and $c=1,b=0$, which forces $d=0$ and gives $F=a$. Thus the four-edge test holds on the whole closed domain.

For all five edges, let $s$ be the largest adjacent sum. If $s\ge1/2$, label an adjacent pair attaining it as $b,c$. The four-edge expression above is nonnegative, and adding the remaining coordinate $e$ changes it by $e(2s-1)\ge0$. If $s\le1/2$, put $m=\sum_i z_i$, with indices read cyclically. A second identity gives the full-support test directly:

$$
\begin{aligned}
F_z(E(C_5))={}&(m-1)^2+\sum_i z_i^2\\
&+\sum_i(z_i+z_{i+1})
\bigl(\tfrac12-z_i-z_{i+1}\bigr)\ge0.
\end{aligned}
\tag{D.5}
$$

The last factors are nonnegative in this case. All dual tests therefore hold. Theorem 4.3 gives full quadratic retention, and independent thinning gives full retention for every $r\ge2$. Since retention factors are at most one, $\kappa_r(C_5)=1$.

The distinction from the convexified image is essential. On three successive edges take coordinates $(1/4,3/4,1/4)$ and set the other two coordinates to zero. This vector is the convex combination, with coefficients $1/4$ and $3/4$, of the matching on the two outer edges and the singleton middle edge. Thus it belongs to $\mathcal H_2(C_5)=P_M(C_5)$. Its only positive pair coordinate would have to be at least $1/4$, whereas its cap in (4.2) is $2(1/4)^2=1/8$. It is not Poisson-admissible.

### D.3. Reduction of width-two blocks to the square

Let the two rows of squared correlations on $K_{2,m}$ be $x=(x_i)$ and $y=(y_i)$. Orthogonality of the leaves and of the two hubs gives

$$
x_i,y_i\ge0,\qquad
\sum_i x_i\le1,\qquad\sum_i y_i\le1,\qquad
x_i+y_i\le1.
\tag{D.6}
$$

In fact the argument below applies to all data satisfying (D.6). Fix $p=r/2\ge1$ and $0\le t\le\kappa_r(C_4)$, and set $a_i=tx_i^p$, $b_i=ty_i^p$. Compatibility is bipartite: only opposite rows in unequal columns are compatible. For each binary test, setting the omitted entries to zero preserves (D.6). It therefore suffices to prove (D.2) on the entire remaining support. With $A=\sum_i a_i$ and $B=\sum_i b_i$, this amounts to

$$
T:=A+B-2AB+2\sum_i a_ib_i\le1.
\tag{D.7}
$$

Fix the first row. Then

$$
T=A+t\sum_i(1-2A+2a_i)y_i^p.
$$

Delete every second-row coordinate with a negative coefficient, which cannot decrease $T$. On the remaining polytope
$0\le y_i\le1-x_i$, $\sum_i y_i\le1$, the objective is convex, so a vertex attains its maximum. At a vertex, at most one positive coordinate lies strictly below its cap, since two such coordinates permit opposite perturbations. If two positive coordinates attain their caps, their sum is $2-x_i-x_j\ge1$, leaving no room for a third positive coordinate. Thus the second row can be replaced by a row with at most two positive entries without decreasing $T$. Apply the same argument to the first row with this second row fixed. Both rows now have at most two positive entries, and (D.6) still holds.

Always $A,B\le t\le1$. If the two supports are disjoint, then
$1-T=(1-A)(1-B)+AB\ge0$. If their union has size at most two, the unpowered data satisfy the budgets of a square. Let $u,v$ be the maxima of its two opposite pairs. Every cross-pair choice is adjacent, so $u+v\le1$. The data are therefore dominated by the alternating squared Gram vector $(1-v,v,1-v,v)$ from the proof of Theorem 4.7. Taking $p$th powers preserves domination. The square's curve and thinning prove (D.7).

The only remaining case has one shared column and one private column in each row. Denote the shared unpowered coordinates by $x,y$, so $x+y\le1$, and write $a=tx^p$, $b=ty^p$. If $U,V$ are the powered marginals in the private columns, then $1-T$ is separately affine on

$$
0\le U\le t(1-x)^p,\qquad
0\le V\le t(1-y)^p.
\tag{D.8}
$$

At any corner with $U=0$ or $V=0$, at most two columns remain and the square case applies. At the fourth corner, at least one of $x,y$ is at most $1/2$. Thus either $U\ge a$ or $V\ge b$. With $A=a+U$ and $B=b+V$, one has $AB\ge2ab$, and

$$
1-T=(1-A)(1-B)+AB-2ab\ge0.
\tag{D.9}
$$

Here $A,B\le1$ also at this corner, because $x^p+(1-x)^p\le1$ and its counterpart for $y$ hold for $p\ge1$. Separate affinity proves the whole rectangle. This finishes every binary test, giving $\kappa_r(K_{2,m})\ge\kappa_r(C_4)$.

For the reverse inequality, extend any supported square Gram matrix to $K_{2,m}$ by assigning each added leaf a new orthogonal unit vector. Restricting a matching law to the square preserves its marginals and all Poisson product inequalities. Hence $\kappa_r(K_{2,m})\le\kappa_r(C_4)$. This proves Proposition 4.8.

### D.4. The block classification

Let $B$ be a nontrivial 2-connected triangle-free graph with $\nu(B)\le2$. If it is nonbipartite, an odd cycle has length at least five and at most five, since a cycle of length at least seven contains a matching of size three. Thus $B$ contains $C_5$. A chord would make a triangle. An edge joining this cycle to an outside vertex, together with a perfect matching of the four remaining cycle vertices, would give a matching of size three. Connectivity therefore forces $B=C_5$.

If $B$ is bipartite, the bipartite matching theorem gives a vertex cover of size two. If its vertices lie on opposite sides, every edge is incident to one of two opposite centers, producing a forest, contrary to 2-connectivity. Thus the cover lies on one side. Every vertex on the other side has degree at least two and is adjacent to both cover vertices. No further vertex can lie on the cover's side, since it would be isolated. Hence $B=K_{2,m}$ with $m\ge2$. This proves the classification used in Corollary 4.9.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, formalizing the results in Lean, and preparing the manuscript, while Claude (Anthropic) helped audit the proofs and review the text. The author remains responsible for the arguments, references, code, and presentation. No AI system is listed as an author.

## References

1. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Paper I, Preprint 1.0.1. [DOI: 10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117).
2. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Paper II, Preprint 1.0. [DOI: 10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172).
3. J. P. Traverso Gianini. *Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity*. Paper III, Preprint 1.0. [DOI: 10.5281/zenodo.24989840](https://doi.org/10.5281/zenodo.24989840). [Versioned source](https://github.com/jtraverso/lovasz-theta/tree/paper-iii-v1.0/preprints/PSD-QUADRATIC-III).
4. E. Howorka. A characterization of ptolemaic graphs. *Journal of Graph Theory* **5**(3) (1981), 323–331. [DOI: 10.1002/jgt.3190050314](https://doi.org/10.1002/jgt.3190050314).
5. V. Nikiforov. *An extension of Maclaurin's inequality*. [arXiv:math/0608199](https://arxiv.org/abs/math/0608199).
6. R. Gandhi, S. Khuller, S. Parthasarathy, and A. Srinivasan. Dependent rounding and its applications to approximation algorithms. *Journal of the ACM* **53** (2006), 324–360. [DOI: 10.1145/1147954.1147956](https://doi.org/10.1145/1147954.1147956). [Author manuscript](https://www.cs.umd.edu/~srin/PDF/2005/depround-dec05.pdf).
7. C. Chekuri, J. Vondrák, and R. Zenklusen. Dependent randomized rounding via exchange properties of combinatorial structures. *Proceedings of FOCS 2010*, 575–584. [DOI: 10.1109/FOCS.2010.60](https://doi.org/10.1109/FOCS.2010.60). [Author manuscript](https://chekuri.cs.illinois.edu/papers/swap-rounding-focs.pdf).
8. T. S. Motzkin and E. G. Straus. Maxima for graphs and a new proof of a theorem of Turán. *Canadian Journal of Mathematics* **17** (1965), 533–540. [DOI: 10.4153/CJM-1965-053-6](https://doi.org/10.4153/CJM-1965-053-6).
9. C. Ling, J. Nie, L. Qi, and Y. Ye. Biquadratic optimization over unit spheres and semidefinite programming relaxations. *SIAM Journal on Optimization* **20**(3) (2009), 1286–1310. [DOI: 10.1137/080729104](https://doi.org/10.1137/080729104). [Institutional manuscript](https://ira.lib.polyu.edu.hk/bitstream/10397/4766/1/Ling_Biquadratic_optimization_unit.pdf).
10. K. Joag-Dev and F. Proschan. Negative association of random variables, with applications. *The Annals of Statistics* **11**(1) (1983), 286–295. [DOI: 10.1214/aos/1176346079](https://doi.org/10.1214/aos/1176346079).
11. Y. Yang and Q. Yang. On solving biquadratic optimization via semidefinite relaxation. *Computational Optimization and Applications* **53**(3) (2012), 845–867. [DOI: 10.1007/s10589-012-9462-2](https://doi.org/10.1007/s10589-012-9462-2). [Author-uploaded manuscript](https://www.researchgate.net/publication/257549040_On_solving_biquadratic_optimization_via_semidefinite_relaxation).
12. J. P. Traverso Gianini. *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0, December 7, 2026. [Versioned manuscript](https://github.com/jtraverso/poisson-matchings/blob/v1.0/preprints/POISSON/01_manuscript/poisson-matchings-en.md).
13. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25**(1) (1979), 1–7. [Original article](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf).
14. L. Lovász, M. Saks, and A. Schrijver. Orthogonal representations and connectivity of graphs. *Linear Algebra and its Applications* **114–115** (1989), 439–454. [DOI: 10.1016/0024-3795(89)90475-8](https://doi.org/10.1016/0024-3795(89)90475-8). [Original article](https://ir.cwi.nl/pub/10069/10069D.pdf).
15. U. Feige and J. Vondrák. Approximation algorithms for allocation problems: Improving the factor of $1-1/e$. *Proceedings of the 47th IEEE Symposium on Foundations of Computer Science (FOCS)*, 2006, 667–676. [Author manuscript](https://theory.stanford.edu/~jvondrak/data/alloc-focs.pdf).
16. C. Chekuri, J. Vondrák, and R. Zenklusen. *Submodular function maximization via the multilinear relaxation and contention resolution schemes*. [arXiv:1105.4593v5](https://arxiv.org/abs/1105.4593v5), 2014.
17. S. Bruggmann and R. Zenklusen. *An optimal monotone contention resolution scheme for bipartite matchings via a polyhedral viewpoint*. [arXiv:1905.08658v1](https://arxiv.org/abs/1905.08658v1), 2019.
18. P. Nuti and J. Vondrák. Towards an optimal contention resolution scheme for matchings. *Mathematical Programming* **210**(1) (2025), 761–792. [DOI: 10.1007/s10107-024-02178-w](https://doi.org/10.1007/s10107-024-02178-w). [arXiv:2211.03599v2](https://arxiv.org/abs/2211.03599v2).
19. H. Finner. A generalization of Hölder's inequality and some probability inequalities. *Annals of Probability* **20**(4) (1992), 1893–1901. [DOI: 10.1214/aop/1176989534](https://doi.org/10.1214/aop/1176989534).
20. H.-J. Schmidt. *Theory of ground states for classical Heisenberg spin systems III*. [arXiv:1707.06512v2](https://arxiv.org/abs/1707.06512v2) (2017).
