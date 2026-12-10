# Final retention and analytic review

**Paper IV · Preprint 1.0 · December 10, 2026**  
**Decision: CERT — no correction required in the results reviewed below.**

This review completes the analytic and probabilistic areas left outside the last independent reading: Theorem 4.7 and Appendix B, Proposition 5.2, and Corollaries 5.4–5.5. The mathematical baseline is commit `f0902fa31f29138f1a987f6a084b5801ded8ec7d`. The final editorial revision preserves these arguments. Here **CERT** means a checked mathematical argument or exact arithmetic check, with the kind of evidence specified; it does not mean every result is formalized in Lean. No random search or floating-point optimization is used as a proof.

## 1. The square curve and transition: CERT

Write $\rho=r/2$, $U=(1-\theta)^\rho$, and $V=\theta^\rho$, with $0\le\theta\le1/2$. The reduction to the alternating family is valid in the original powered image. Bessel gives an incident-pair square budget of one. Every edge in either opposite pair meets every edge in the other pair; consequently the maxima of the two pairs satisfy $u+v\le1$. Coordinatewise domination and the displayed four-vector Gram construction give necessity and sufficiency. Convexification is not used in this reduction.

The pair-capacity condition reduces to

$$
J_{\rho,t}(\theta)=tU+2tV-2t^2V^2\le1.
$$

The case $tU>1/2$ follows by direct substitution in the capacity expression. If $tU\le1/2$, both the capacity condition and the displayed inequality already hold: the capacity slack is a sum of two nonnegative squares. Thus the reduction covers the branch change rather than implicitly assuming an active branch everywhere.

For $0\le t\le1$, the derivative $U+2V-4tV^2$ is positive. The quadratic radicand $U^2+4V(U-V)$ is positive. Rationalizing the smaller root gives formula (4.6), including $V=0$. In the reparameterization $\eta=tV$, set $D(\eta)=1-2\eta+2\eta^2$. The boundary relation gives $tU=D(\eta)$ and

$$
t=\bigl(D(\eta)^{1/\rho}+\eta^{1/\rho}\bigr)^\rho.
$$

The ratio $\eta/D(\eta)$ is strictly increasing on the required interval, because $D-\eta D'=1-2\eta^2>0$. Its endpoint values cover the alternating-family ratios. The derivative of the boundary polynomial at this root has sign $2\eta^2-1<0$, so the parameterization selects the smaller root, including parameters whose untruncated root exceeds one. The endpoint $\eta=0$ gives one; minimizing therefore incorporates the truncation in (4.7).

For $F_\rho=J_{\rho,1}$, differentiation in $\rho$ is strictly negative at every positive $\theta$. Feasible exponents form a closed upper interval. The exhibited violation at $\rho=1$ and strict feasibility for positive $\theta$ at $\rho=2$ put its endpoint strictly between them.

The threshold has an interior contact. Uniformly for $\rho$ in a compact interval above one,

$$
F_\rho(\theta)\le1-\theta+2\theta^\rho<1
$$

for sufficiently small positive $\theta$. At $\theta=1/2$ the inequality is also strict for $\rho>1$. If there were no contact on the remaining compact interval, continuity would permit a smaller feasible exponent, contradicting the definition of the threshold.

The critical-point argument establishes uniqueness, not just numerical evidence for a single maximum. The derivative of $J$ has the opposite sign to

$$
\ell(\theta)=(\rho-1)\log\frac{1-\theta}{\theta}
-\log\bigl(2(1-2t\theta^\rho)\bigr).
$$

The sign of $\ell'$ is controlled by

$$
N(\theta)=2t\theta^\rho(2\rho-1-\rho\theta)-(\rho-1),
$$

whose derivative is

$$
N'(\theta)=2t\rho\theta^{\rho-1}
\bigl(2\rho-1-(\rho+1)\theta\bigr)>0
$$

for $\rho>1$ and $0<\theta\le1/2$. Thus $\ell$, initially positive and divergent, first decreases and may subsequently increase. There is at most one interior local maximum of $J$; any preceding critical point is a local minimum below the endpoint value. The case $\rho=1$ is the explicit concave quadratic. This proves the stated maximizer regimes and uniqueness of the solution of the contact system (4.8). In particular, a nonmaximal critical point cannot supply a spurious contact at height one.

The curve is continuous by the compact minimum formula. For an interior parameter, the logarithmic derivative in $\rho$ of the objective in (4.7) is the positive binary entropy of its two normalized summands. Evaluating at the minimizer for the larger exponent proves strict increase below the threshold; the endpoint objective equals one. The proof covers the flat full-retention portion and both endpoint cases.

## 2. The rational threshold certificate: CERT

The final check reran `03_reproducibility/verify_c4_power_curve.py` in an isolated temporary directory. It exited successfully and regenerated a certificate byte-identical to the delivered one. The exact result is

$$
2.457914286470267<r_0(C_4)<2.457914286470268.
$$

The checker uses rational arithmetic throughout: an atanh series with a geometric tail for the logarithm, a positive Taylor series with a geometric tail for the exponential, reciprocation of positive intervals, and outward rounding on a rational grid. Its treatment of $2v-2v^2$ uses the verified monotonicity on $[0,1/2]$. The two derivative signs and the maximum-box bound are combined with the preceding analytic uniqueness proof; a finite collection of point evaluations alone would not prove the global assertion. The upper enclosure is strict because the threshold itself has an interior contact.

Evidence: [exact replay receipt](RETENTION-C4-EXACT.json) and [transcript](RETENTION-C4-EXACT.log). This certificate is an exact arithmetic computation, not a Lean theorem. The proof does not assert an algebraic characterization of $r_0$.

## 3. The arbitrary-rate local-minimum law: CERT

For a positive-rate edge, its clock competes against every conflicting clock exactly once, because the graph is simple. Its total competition rate is $\lambda_e=d_x(u)+d_x(v)-x_e\ge x_e>0$. The exponential-race identity gives exactly $p_e=x_e/\lambda_e$. Edges of rate zero and empty support are handled separately.

The compression of activities preserves the fixed probability law and the required mean. With $b_e=p_ea_e$, the generating polynomial is multiaffine and has no monomial containing two conflicting edges. Fixing the sum of their two activities therefore makes the polynomial affine, so replacing them by a maximizing endpoint does not decrease the expression. The positive support strictly decreases until it is a matching. This step neither modifies the clock law nor assumes pairwise negative correlation.

Conditional on all clocks outside that matching, its selected-edge events are independent. Every outside clock appears in at most two of the resulting factors. The read-two bound follows from iterated Cauchy–Schwarz; all factors are nonnegative and bounded, and the nested conditional square norms combine by Fubini. This checks the exact hypotheses needed for the Finner step.

If $s$ is the total rate of a selected edge's competitors and $x$ is its own rate, the calculation is

$$
\mathbb E Q^2=\frac{2x^2}{(s+x)(s+2x)}\le2p^2.
$$

The case $s=0$ gives $Q=p=1$ and obeys the same bound. The elementary inequality $\sqrt{1+2b+2b^2}\le e^b$ completes the all-activity Poisson comparison. The same law works for every activity vector.

Independent thinning gives every prescribed marginal vector dominated by $p$. The sufficient instance factor satisfies $\tau(x)\lambda_e\le1$; the convention at $x=0$ is necessary and present. Degree budgets are used only afterward to deduce $\lambda_e\le2-x_e\le2$ and the uniform factor $1/2$. In the PSD application, triangle-freeness makes the neighbors of each vertex orthonormal, Bessel supplies the square budget, and $r\ge2$ transfers that budget to the powered coordinates. The arbitrary-rate statement itself does not need these additional hypotheses.

## 4. Complete graphs and clique blocks: CERT

The primary source was checked directly: the public `v1.0` manuscript of *Poisson bounds for marked matchings and the optimal retained mass*, blob `cc6cb1490a62203372b944968b887d75dd522d00`, at

<https://github.com/jtraverso/poisson-matchings/blob/v1.0/preprints/POISSON/01_manuscript/poisson-matchings-en.md>.

Its Theorem 2.2 proves the marked-support rank criterion. The proof of Corollary 2.3 provides the full product inequality after dummy-vertex deletion and thinning, although its displayed conclusion is phrased as an exponential moment bound. Theorem 3.1 gives the maximal even-order mass under common perfect-test means, and Theorem 3.2 gives the order-four value and transcendence in even orders at least six. These are the hypotheses required by Paper IV's uniform-marginal application.

For a complete graph, the all-ones correlation matrix forces the uniform marginal vector $t\mathbf1$. Conversely, every powered correlation coordinate lies in $[0,1]$, so downward closure makes feasibility of that uniform vector sufficient for every input and every $r>0$. Uniform marginals give common perfect-test means. On $K_{2s}$ the total mass is $s(2s-1)t$, matching the normalization of the cited $\theta_s$ theorem. The odd-order matching-size upper bound is attained by the dummy-vertex law.

The explicit $K_4$ and $K_5$ laws have nonnegative masses, total mass one, and the claimed edge marginals and pair bounds. The clique-order comparison extends a matrix by an identity block and then restricts the resulting matching law, giving $\kappa_r(K_m)\le\kappa_r(K_n)$ for $m\ge n$. Combining this monotonicity with block locality yields Corollary 5.5 and identifies the largest clique block as decisive. The bridge and edgeless conventions remain consistent. Transcendence is asserted exactly for largest even block order at least six.

## 5. Scope and remaining questions

No blocker was found in these areas. The review checks the full written deductions above and executes the exact rational threshold certificate. The preserved Lean evidence and the fresh Certo replay are documented separately in [FORMAL-FINAL-REVIEW.md](FORMAL-FINAL-REVIEW.md). The recursive graph adapter and complete graph reductions are still manuscript proofs. The open universal triangle-free threshold and the graph-rationality conjecture are research questions, not failed checks in this review.
