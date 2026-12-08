# Independent theta SDP core — checkpoint 2026-12-08

Status: **OPEN / candidate Lean source; no mechanical PASS yet**.

This branch extends the author's own Apache-2.0 Lovász-theta library. It does not
change the immutable submission of the original Shannon-capacity formalization
or the Mycielski preprint. No source from jinshanmu/LovaszTheta is copied. The
mathematical definitions follow the classical trace-one Lovász SDP, and the
proofs are independent constructions using Mathlib. The earlier Mycielski work
used the pinned external library; its attribution must be retained in the
historical provenance even after any eventual replacement.

## Dependency contract

Match the Mycielski package's Lean v4.36.0 and exact Mathlib pin
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The new library is at the
repository root (no Lake subDir). The original library's main branch and
registry commit remain untouched. CI builds only ThetaSDP; compatibility with
the historical Shannon-capacity modules on the new toolchain is not yet tested.

## Gate ledger

- G1: primal definitions, compactness and attainment — candidate Lean implementation.
- G2: weak duality / majorant bound — candidate Lean implementation.
- G3: abstract positive-objective supporting functional — candidate Lean implementation.
- G4: instantiate the separation theorem with a graph edge hypograph — mathematical proof below; Lean OPEN.
- G5: reconstruct the symmetric dual certificate — mathematical proof below; Lean OPEN.
- G6: enumerate the full downstream API and adapt all Mycielski imports without
  changing the independent Challenge or the compared theorem statements — OPEN.
- G7: clean build, kernel/axiom audit, immutable pin and official Palomar
  full verification including independent kernel — OPEN.

## Strong duality: independent proof plan

Choose a finite linear order on vertices. Let E be the set of unordered edges,
represented once by i<j, and let A(X) be the vector (X_ij) indexed by E.
Write p=theta(G), and J for the all-ones matrix. The desired conclusion is a
symmetric edge-supported Y with p I - J + Y positive semidefinite.

Let S be the hypograph of the achievable objective on the trace-one PSD slice:

    S = { (u,z) : ∃ X PSD, trace X=1, A(X)=u, z≤objective X }.

This is convex by convexity of PSD and linearity of the constraints and
objective. For every e={i,j}, let P_e^±=(e_i±e_j)(e_i±e_j)^T/2.
These have trace one, are PSD, project to ±1/2 of the e-coordinate
unit vector, and have objective respectively 2 and 0. A single
diagonal unit D is PSD, trace one, projects to zero, objective 1.
For every u with 2 sum_e |u_e|≤1, mix D with the P_e^sign(u_e) using
weights 1−2 sum_e |u_e| and 2|u_e|. This realizes u with a nonnegative
objective. Consequently S contains the open set
    { u : 2 sum_e |u_e|<1 } × (-∞,0).
It has nonempty interior and contains (a x,0) for sufficiently small a>0,
for every x in R^E. The empty-edge case is included (R^empty is the zero space).

Primal attainment gives (0,p)∈S and (0,p−1)∈S. The point (0,p) is not in
the interior, since any larger objective at edge projection zero contradicts
the definition of p. Apply geometric_hahn_banach_of_nonempty_interior_point.
The resulting nonzero linear functional f(u,z)=ell(u)+beta z supports S at
(0,p). The downward point implies beta≥0. If beta=0, testing small positive
multiples of x and -x forces ell(x)=0 for all x, contradicting f≠0.
Thus beta>0. The supporting inequality is
    objective X + ell(A(X))/beta ≤ p
for every trace-one PSD X.

Write ell(u)=sum_e c_e u_e in the coordinate basis, and set
Y_ij=Y_ji=-c_{ij}/(2 beta) for i<j an edge, and zero off the edges.
For any nonzero real vector v, apply the inequality to X=vv^T/(sum_i v_i²).
Multiply by sum_i v_i² to obtain v^T (p I - J + Y) v≥0. It also holds
for the zero vector, and the matrix is symmetric. Hence it is PSD by
Matrix.posSemidef_iff_dotProduct_mulVec. This proves attained duality using
only finite-dimensional convex separation. No minimax or SDP solver oracle
is required.

Reference: L. Lovász, On the Shannon capacity of a graph, IEEE TIT 25 (1979).
Mathlib's separation theorem: Analysis/LocallyConvex/Separation.lean.
External comparison target (not copied): original LovaszTheta dependency,
37019ecfa2c34ce22c8a9fe9f54e97efb01c71df.

## Mechanical policy

Only claim PASS after successful CI and an axiom audit. No sorry, added axioms,
or native_decide in the new library. Do not remove the original external
dependency from Mycielski before the interface is complete and tested.

## Checkpoint 2

G1: ThetaSDP.Primal built successfully on Lean 4.36 in run 48037254990; the full axiom audit was not reached. That run found three elaboration errors in G2/G3. This commit adds the missing DecidableEq binder and repairs product functional decomposition/extensionality. Reverification pending.

G4/G5: candidate Lean implementation in MatrixPairing, EdgeHypograph, StrongDuality. The construction uses the full ordered matrix coordinate space, not a chosen edge orientation. Symmetric averaging on edges leaves nonedges and antisymmetric directions free. With n>0, every u satisfying |u_ij|≤1/n² is realized on edges by X=I/n+edgePart(G,u). The perturbation is PSD because for every v, the absolute contribution of the perturbation is bounded by (1/n)∑v_i² using 2|v_i v_j|≤v_i²+v_j². The open box times (-∞,0) lies in the hypograph. Supporting separation gives a positive objective coefficient; if C is the edge-masked matrix of coefficients and β is the positive objective coefficient, Y=−(C+Cᵀ)/(2β). Testing on every PSD trace-one matrix and then normalizing rank-one matrices gives the desired PSD certificate at theta(G).

G4/G5 are **OPEN mechanically**, no placeholders or additional axioms in candidate files. The new CI audits ten declarations. Do not substitute the external dependency until this run and subsequent interface tests pass.

## Downstream interface inventory

All 51 Mycielski modules were scanned for qualified LovaszTheta references. Excluding the module name Duality, the required public symbols are exactly the following 15: theta, Feasible, objective, allOnes, objective_smul, objective_le_theta, one_le_theta, exists_theta_maximizer, theta_le_of_majorant, exists_dual_certificate, theta_le_card, posSemidef_allOnes, objective_allOnes, pairing, pairing_vecMulVec (15 symbols total). Bounds.lean supplies the three extra cardinality/all-ones results. The trace-one SDP and objective definitions are deliberately definitionally equivalent to the independently stated Mycielski Challenge. Pairing convention matches the downstream real dot product (no star on v). Static interface inventory is complete; actual substitution remains OPEN until compilation and axiom audit pass. Audit now contains 13 queries. No third-party source copied.

## Second mechanical checkpoint

Run 48038408489 compiled Primal, WeakDuality and Separation successfully under Lean 4.36. Thus G1–G3 kernel-build PASS at 3dc8885; their axiom audit remains pending because MatrixPairing failed to elaborate. This patch unfolds Matrix.of in pairing_vecMulVec and uses the verified Mathlib statement Matrix.posSemidef_iff_dotProduct_mulVec.mpr rather than a namespace-mismatched helper. No proof assumptions or mathematical statements are changed. G4/G5 remain OPEN until the next build.

## Third mechanical checkpoint

Run 48038965526 passed the independent G1–G3 axiom audit: five audited declarations use only propext, Classical.choice, Quot.sound. MatrixPairing and EdgeHypograph also compiled, so G4 kernel-build PASS; G4 audit awaits the complete audit. Bounds and StrongDuality exposed remaining elaboration errors (all-ones matrix coercion; DecidableEq for coordinate singles; nested coordinate sum; pointwise zero and symmetry). This patch corrects those without changing the mathematical proof or theorem conclusions. G5/G6 remain OPEN until verified.

## Certified checkpoint — G1–G5 PASS

Immutable verified source: 4c1348ac923434e5f783338a85e6f704577c8b0e.
CI: https://github.com/jtraverso/lovasz-theta/actions/runs/48040045634 (success).
All ThetaSDP modules compiled. The independent five-query core audit and the full thirteen-query audit both passed; all thirteen distinct declarations depend only on propext, Classical.choice, Quot.sound. This includes exists_dual_certificate, exists_theta_maximizer and theta_le_of_majorant. G1–G5 are certified by Lean's kernel and the stated audit. This is not a Palomar registry ID or independent-kernel acceptance.

G6: candidate integration in jtraverso/generalized-mycielski-theta branch palomar-own-sdp, commit 2c1b2c26ea874008913644de1ebedced9bc8b09b. The package pins this verified source at the repository root, with matching Mathlib dependency pins; the historical nested package is removed from the candidate. The 17 affected Lean modules use ThetaSDP. The Challenge, Solution, Comparator and frozen release are unchanged. Official Palomar preflight https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48040518660 was started; full 76-query downstream audit follows only after successful preflight. G6/G7 remain OPEN until verified and registration completed. This documentation-only commit leaves the certified source pin unchanged.

## Research-note extension (OPEN mechanically)

The certified distribution a5cacd79836e585003ecd54e814c4436cb5282cf remains frozen and is used by Mycielski. The research-note branch extends, but does not replace, that proof library. GeneralObjective develops arbitrary symmetric objective matrices, with both primal and dual attainment; the only new analytic ingredient is a lower bound on the trace-one PSD slice so the same edge-box separation can be used after shifting the objective. RobustPSD proves the exact interval-envelope equivalence: for symmetric nonnegative W, all symmetric |Z_ij|<=W_ij satisfy cI+Z PSD iff cI-W PSD. Graph specialization reduces the box test to a single matrix. The spectral-radius reformulation is a mathematical corollary for nonnegative symmetric adjacency matrices; the code currently targets the stronger direct matrix equivalence, not yet a formal eigenvalue identity. These are classical mathematical facts; the research-note contribution is the direct modular, reusable proof and formal certification, not a claim of priority. All new statements require CI and three-axiom audits before manuscript freeze.

## Research-note certified checkpoint

Revision b59078552224526c06b5d43229495ab8034ca3c4 passed the complete Lean build and the 21 distinct declaration audit in https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286. General symmetric matrix objectives and the exact robust PSD interval criterion are certified. The graph spectral-radius reformulation is a classical mathematical corollary, not a separately audited Lean declaration. The earlier Mycielski library dependency stays frozen. Mycielski main advanced by fast-forward to certified commit f0464861030c54f1021b1955b4e84526e2f72be9 after Comparator and all 76 axiom queries passed. Its published release is unchanged. Bilingual author-review draft sources are in preprints/THETA-SDP; no DOI or publication yet.

## Abstract Slater extension (same research-note branch; OPEN mechanically)

Draft 0.4 and DOI reservation 10.5281/zenodo.24973117 remain in Git history; no preprint release. ConicSlater.lean introduces a local-lift theorem for any convex cone with attained primal optimum, then derives finite-dimensional Slater for a compact equality-constrained section. The equality map may have redundant rows: restrict to its range, obtain a linear section by a basis, apply separation there, and extend the multiplier to the original codomain. Homogeneity forces c(X)<=y(A X) for every cone element and equality at an optimum. QuantitativeSupport.lean derives the l1 bound from a sign-aligned point of the full perturbation box. These are candidate formal proofs; all new declarations need mechanical verification. Next: instantiate on the symmetric-matrix subspace, show positive definiteness implies interior there, then derive Max-Cut and graph-specific bounds. The earlier 21-query certified pin is unchanged; no manuscript theorem promotion before verification.

## Matrix Slater instantiation (OPEN mechanically)

MatrixSlater.lean uses the real symmetric submodule as ambient space. A positive definite point has a positive spectral margin (minimum eigenvalue); the existing entrywise perturbation bound proves interior in the symmetric cone. The general conic theorem is instantiated for arbitrary finite families of symmetric equality matrices D_i. The resulting multiplier y gives the explicit PSD dual slack sum_i y_i D_i - C, with objective equality. No independent-row hypothesis. Compactness of the feasible section is the remaining primal hypothesis. This revision adds four axiom queries (30 total). Max-Cut compact elliptope instantiation follows after elaboration feedback. All new claims are candidate until CI passes.

First extension CI run 48059408005 reached the new modules, with elaboration errors confined to the affine identity, qualified Module.Basis name, range coercion and orientation of a division inequality. This patch addresses those exact errors; no mathematical statement changed. Awaiting full build.

## Max-Cut application (OPEN mechanically)

MaxCut.lean defines the elliptope and diagonal rows. Compactness follows by scaling its matrices to trace one. The identity is positive definite and feasible. The new diagonal-duality theorem calls attained_matrix_slater, yielding an attained optimizer and a diagonal PSD certificate; the Goemans--Williamson objective is one quarter of the weighted graph Laplacian. No new separation proof is used. This adds three axiom queries (33 total). Candidate sources only until CI. Formal identification with the sign-vector cut objective and the standard approximation guarantee are not yet claimed.

## Second extension CI

Run 48060068044 compiled ConicSlater and QuantitativeSupport after the preceding fixes. MatrixSlater was blocked only by the elementwise norm coercion from the symmetric submodule. The scalar-margin lemma and the remaining proof bodies elaborated, but a successful full module build is required. This patch makes the subtype coercion explicit. Max-Cut candidate is in the same branch. The full 33-query audit has not yet run successfully.

## Quantitative certificate strengthening (OPEN mechanically)

The norm bound is stronger than just bounding the selected separating functional: all dual multipliers at a common objective satisfy it when the full right-hand-side perturbation box is realized with a common lower bound. In the theta application take the sign array opposite to Y; the robust box criterion guarantees X=I/n+edgePart(G,u) is PSD. Evaluating the dual slack against X yields delta sum_ij |Y_ij| <= t-L. For theta take L=0 and the attained t=theta(G). With the classical sharp radius delta=1/(n rho(A_G)) this gives n rho(A_G) theta(G). The formal theorem currently takes the exact matrix inequality for the radius, so the eigenvalue conversion is still a separate goal. The new source raises the audit target to 36 declarations. Full compilation and audit are required before promoting manuscript claims.

## Certified abstract Slater and Max-Cut; graph reuse extension

CI https://github.com/jtraverso/lovasz-theta/actions/runs/48060540052 at e2ccd3002966312373abeb3a63d34e63266e1c78 passed full build and all 33 distinct axiom queries, each exactly propext, Classical.choice, Quot.sound. This certifies the general finite-dimensional conic theorem including redundant equality rows, the matrix theorem, and the Max-Cut application. GraphSlater.lean is a candidate second application of the SAME theorem to the theta SDP and general graph matrix objective. Its row family contains both orientations of each edge, zero rows off the edges, and a trace row. The compactness and positivity hypotheses use existing lemmas. The multiplier reduces to t=y(none) and the edge-supported correction Y from the remaining rows. QuantitativeEdge and GraphSlater remain OPEN mechanically until the full 39-query CI. The Draft 0.4 text and the Mycielski frozen dependency pin are still unchanged.

## Certified quantitative bound and spectral extension

Run https://github.com/jtraverso/lovasz-theta/actions/runs/48060855311 at a6f317c89a520fc0d9660e69334adba1d94a40dc passed all 36 distinct axiom queries with exactly the three standard axioms, including the graph-specific bound using the exact robust matrix hypothesis on delta. SpectralRadius.lean is the candidate formal conversion to the maximum absolute eigenvalue: spectrum translation and the robust interval theorem give the positive and negative eigenvalue bounds, then the precise radius 1/(n rho) and the resulting theta multiplier norm. This adds six audit queries (45 total). The graph-to-Slater application and spectral conversion still require full CI.

The graph specialization's initial CI (48061355011) failed because adjacency decidability was not available in the definition and theorem statement. The subsequent errors were cascading elaboration failures. Use a local classical instance and the explicit transpose identity for the elementary rows. No changes to the already verified 36 declarations are required except imports in Audit.lean.

The first spectral build (48061756592) reported just one spectral-module elaboration error: the implicit finite set in the application of Finset.le_max' did not determine its index type. Make the finite image explicit. The previous graph errors belonged to the revision before its adjacency-decidability repair. Recheck both in the combined build.

## Certified closure — 45/45 PASS

Immutable source revision: 85b0293af886f92526d6a1ad1b881678538b447c. Full CI: https://github.com/jtraverso/lovasz-theta/actions/runs/48062293623 (success). Full library build completed successfully (6880 jobs); all 45 distinct declarations in ThetaSDP/Audit.lean depend exactly on propext, Classical.choice, Quot.sound. The graph application of the general matrix Slater theorem, the exact spectral-radius threshold for the edge-coordinate box, and the spectral theta dual multiplier bound are now certified. The previous 21-query manuscript proof and 36-query checkpoint remain reproducible at their historical pins. No change to the frozen Mycielski dependency, no manuscript promotion, and no Zenodo publication. The 0.4 manuscript remains unchanged and the next manuscript revision can describe the certified extension. The exact axiom log is recorded in preprints/THETA-SDP/04_integrity/axiom-audit-45.txt. Earlier OPEN markers above are historical and superseded by this checkpoint for these 45 declarations.

## Review extension: elementary bounds and localized box (OPEN mechanically)

The reviewer correctly identified the oriented-edge bound for C=J. In fact if L bounds the objective from below on the entire trace-one PSD slice, then C-LI is PSD by the normalized rank-one test. Adding it to the dual slack proves (t-L)I+Y is PSD, giving |Y_ij|<=t-L on edges and ||Y||_1<=2m(t-L). Thus the global spectral bound is dominated for every symmetric objective, not just theta. The local-box version needs L only on the explicit perturbed matrices and is retained as a potentially useful different hypothesis. Added general entry bound, edge counting using mathlib's degree sum, and equality-implies-regular proof. The 45-query pin remains certified; expanded 57-query CI is pending. No manuscript promotion until PASS.

First 57-query CI (48067556199) reached ElementaryBounds and reported two identical elaboration goals for the spectral comparison, caused by the local adjacency abbreviation not unfolding. The entrywise and global objective proofs, counting identity, and local-box proof have no reported errors; this does not yet certify the module. The repair changes the two goals to 1 * rho <= rho. Full CI remains required.

## Review extension — 57/57 PASS; manuscript draft 0.6

Immutable Lean source 983de49d28fa22916d2d4923854ed8a03c193dbb, CI https://github.com/jtraverso/lovasz-theta/actions/runs/48068021072: full build completed successfully (6914 jobs), all 57 distinct axiom queries exactly propext, Classical.choice, Quot.sound. This certifies the twelve review additions (entrywise PSD bound, uniform global objective lower bound, counting of oriented edges, elementary theta norm bound, mean-degree spectral comparison and equality implies regularity, and local-box estimate). All previous declarations retained. The new result shows that the global lower-bound spectral estimate is dominated by 2m(t-L) for any symmetric C; the localized hypothesis of edge_dual_l1_bound_local is the version used in Draft 0.6. Draft 0.6 compares Qatlib and Chen accurately, corrects Rendl section numbering, simplifies notation, relocates the original graph-specific proof to Appendix A, and retains author acknowledgments with the requested Oxford commas and updated AI disclosure. The 57-query log is stored in preprints/THETA-SDP/04_integrity/axiom-audit-57.txt. No source changes in this documentation commit, no new DOI, no release or Zenodo publication. Prior OPEN markers about this extension are historical and superseded.

## Optimization round — finite supremum Slater (OPEN)

Refactor the two conic separation declarations as wrappers of finite-supremum versions. Replace a primal optimizer by upper bound plus arbitrarily close feasible values. The downward comparison needs only a witness within one unit of p; homogeneity removes the separate zero-in-cone hypothesis and the final equality uses near maximizers. RelaxedSlater derives a local lift with finite-dimensional equality space but arbitrary normed primal space and continuous objective. Range restriction handles redundant rows. MatrixSlater consequence assumes only bounded-above objective; it asserts dual, not primal, attainment. Existing interfaces preserved. Six new axiom queries, 63 total. Full CI required; no manuscript change.

## Optimization round — exact weighted trace budget and geometric mean (OPEN)

Generalize the scalar-center interval proof to arbitrary diagonal centers, keeping the scalar statement as a wrapper. A weighted symmetric nonnegative envelope W admits a robust diagonal center of trace B iff sum_ij W_ij<=B. The witness is the row sums plus uniform nonnegative slack; the weighted Laplacian is PSD by a sum-of-squares estimate. At full budget the center is unique. For a graph, the optimal radius with adaptive diagonal and no nonedge perturbations is 1/(2m), compared to 1/(n rho(A)); equality boundary included. LP exploration: diagonal-dominant constraints d_i>=delta*deg(i), sum d_i=1, maximize delta. HiGHS returned 1/(2m) for complete, star, path, matching, and cycle at n=4,10,30 (15 cases). For stars radius gain n/(2 sqrt(n-1)); at n=30 about 2.78543. The analytic PSD necessity tests the all-negative envelope against the all-ones vector, so LP is not relied on for proof. Additional geometric-mean dual entry estimate via Cauchy-Schwarz and nlinarith, with no nonempty assumption. Audit target 74. No manuscript change pending CI.

The first relaxation CI at c7e6349235db4f61cfc99d326d4d5d3f3dcec13d passed 63/63 axioms with exactly the standard three (run 48070072266). The next refinement drops continuity of the objective on the whole domain: c composed with the selected finite-dimensional linear section is continuous, so only that restriction is needed for the local lift. The same six new declarations have strictly weaker hypotheses; full combined CI required.

Combined build 48070528500 compiled the generalized interval criterion and geometric entry bounds, and found just one elaboration failure in the trace-budget sum: the inner summation absorbed the scalar slack because of notation precedence. Parenthesize the inner sum explicitly. The updated Slater theorem without global objective continuity and the complete 74-query audit remain to be verified.

## Optimization round — sparse PSD correction (OPEN)

If S=aI+Y is PSD and Y is edge-supported, test v=a e_i-row_i(Y) at a vertex with independent neighborhood. All cross terms among the neighbors vanish, so a(a^2-sum_j Y_ij^2)>=0; zero a is handled by the PSD entry bound. Cauchy-Schwarz bounds the row norm by a sqrt(deg(i)). On triangle-free graphs this gives ||Y||_1<=a sum_i sqrt(deg(i)); take a=theta(G) using S=dual slack+J. This is stronger than 2m theta on triangle-free graphs with some degree>=2. The local row lemma needs independence only at the chosen vertex. Four new axiom queries, 78 target. Candidate until CI.

## Certified 74-query pin and fractional cover optimization (OPEN extension)

Run https://github.com/jtraverso/lovasz-theta/actions/runs/48071103121 at 1fbc65135ba5c7ea9ff78403073234b3745c28ca passed full build (6920 jobs) and all 74 queries, exactly the three classical axioms. This includes Slater without compactness, primal attainment, source finite-dimensionality, or global continuity of c, and the optimized diagonal trace-budget theorem, uniqueness, graph radius, and geometric entry estimates. Subsequent SparseBounds adds four candidate queries. CoverBounds further uses any nonnegative fractional vertex cover u and symmetric supported Y with row bounds r: sum_ij |Y_ij| <= 2 sum_i u_i r_i. On triangle-free graphs choose r_i=theta sqrt(deg i), optimize with an LP; use Lean's generic inequality to check the certificate. HiGHS numerical exploration on stars, paths, cycles for n=4,10,30,100 found e.g. star n=100 factor 2 sqrt(99) versus 198, improvement sqrt(99). Both sparse and cover extensions pending full 80-query CI. No mathematical novelty claim or manuscript update.

Sparse-bound CI 48071570952 exposed three elaboration issues: beta-reduce a matrix row application, obtain the Nonempty instance from the chosen vertex (no new hypothesis), and state the commuting product explicitly. These are corrected; recheck the combined 80-query target, including the new cover bound.

## Optimization round — certified closure 80/80 PASS

Immutable source dbc746123a85fa7d2a85a14d0f48720dfaf04ca4; full CI https://github.com/jtraverso/lovasz-theta/actions/runs/48072104411. Build completed successfully (6924 jobs), all 80 distinct declarations in Audit.lean match the actual audit output and use exactly propext, Classical.choice, Quot.sound. The finite-supremum Slater theorem does not require compactness, primal attainment, finite dimension of the primal space, or global continuity of the linear objective or constraint map. The local lift uses the continuous restriction to a finite-dimensional section. Dual attainment only is asserted without compactness. The old attained versions reuse the generalized separation proof. The general diagonal interval theorem and exact weighted trace budget are certified, including uniqueness at full budget; graph radius 1/(2m) applies to a fixed diagonal of trace one with zero off-edge entries, not arbitrary PSD completions. The geometric entry bound is certified. The independent-neighborhood rank-one test, square-root degree bound, and the generic fractional vertex-cover certificate have also passed. Twelve LP cover examples have feasible half-integral certificates checked using integer inequalities, and 15 diagonal LP examples reproduce the exact graph radius. Reproduction scripts: preprints/THETA-SDP/03_reproducibility/optimize_diagonal_radius.py and optimize_fractional_cover.py. LP optimality on arbitrary instances is not a Lean premise. For star n=100 the uniform elementary bound factor is 198, row factor about 108.95, cover factor 2 sqrt(99) about 19.90; the factor sqrt(99) compares upper bounds, not the actual maximum norm of all certificates. All 23 new audit queries relative to Draft 0.6 are certified. The exact audit is in preprints/THETA-SDP/04_integrity/axiom-audit-80.txt. Earlier OPEN flags for these modules are superseded. Manuscript Draft 0.6 and frozen Mycielski pin remain unchanged. No priority, release, or DOI publication claimed.

## Reserve-first extension (OPEN)

The exact weighted trace budget has an additive reserve version: require D+Z-diag(r) PSD for all admissible Z; existence with trace B iff sum W+sum r<=B. Fixing a PSD margin before corrections is the analogue of reserving capacity before a residual (not a reduction to combinatorial absorption). Next allow free nonedge completions, rather than fixed zero entries: for a specified off-diagonal star row r, PSD completion of positive trace B exists iff sum_{j!=i} r_j^2<=B^2/4. Necessity sums the squared PSD entry inequalities and optimizes a(B-a) by nlinarith; sufficiency reserves a=B/2 at the center, uses rank one with coordinates 1,r_j/a and adds residual trace on the center. This implies exact weighted box budget and uniform radius 1/(2 sqrt(m)) for a star on m+1 vertices, versus 1/(2m) with leaf-leaf entries fixed zero. These five declarations are candidates until the 85-query CI. No priority claim; classical PSD completion literature is relevant.

Strengthen the reserve order: fix the full diagonal for the whole weighted star box before seeing the row. If Q=sum_{j!=i}w_j^2 and Q<=B^2/4, take a=B/2, d_i=B-Q/a>=a and d_j=w_j^2/a. Every requested r is completed by a rank-one witness with central value d_i and nonnegative diagonal residual; hence the same exact radius works with a completely reserved diagonal. Adds two declarations, target 87. Pending CI.

Initial reserve CI 48073769517 reported two sum-notation precedence errors in the additive reserve statement's proof; explicit parentheses added. The first star-completion declarations reported no other errors, but still require the combined audit. Full fixed-diagonal version is in the same branch.

The combined prior build 48074103350 added one trace/diag coercion error in fixed diagonal necessity; explicitly unfold trace to its entry sum. All other proof bodies had no reported errors. Full CI pending.

## Reserve-first closure — 87/87 PASS; Draft 0.7

Immutable Lean source dc77814a68f5f826a846863b1aa7575efb98370b, full CI https://github.com/jtraverso/lovasz-theta/actions/runs/48074737559: 6926 jobs, 87 distinct audited declarations, exactly propext, Classical.choice, Quot.sound. The seven new reserve/completion declarations all pass. Exact reserve budget sum W + sum r <= B, star row squared bound B^2/4, weighted free completion, fixed-diagonal completion before the request, and the uniform star squared radius condition are certified. For m leaves the radius is 1/(2 sqrt(m)), compared to 1/(2m) with zero nonedges and 1/((m+1)sqrt(m)) with scalar center. The model changes only by allowing nonedge entries to complete. The fixed reserve retains the quantifier order of a resource chosen before residual; the analogy to Postle's refined absorption and the author's published Triangle decompositions III is conceptual, not a reduction. The English Draft 0.7 includes all 87 audit declarations, finite-supremum Slater, diagonal and geometric estimates, triangle-free row bounds, fractional covers, and the new exact reserve/completion results, with references to classical completion literature. No priority claim. Audit log: preprints/THETA-SDP/04_integrity/axiom-audit-87.txt. The 0.6 draft and Mycielski release are unchanged in their frozen revisions. No release or DOI publication.

## Compositional reserve extension (OPEN)

For a nonnegative directed envelope W, reserve d_j=sum_i (a_i if j=i else W_ij^2/a_i) where a_i=||W_i||_2. Each local rank-one witness plus nonnegative diagonal residual has this reserved diagonal and correct incident edges; it contributes zero on every other prescribed edge if its nonzero leaf support is independent. Summation gives a common diagonal for all requests with |T_ij|<=W_ij+W_ji on edges. Cost 2 sum_i ||W_i||_2. Triangle-free graphs have automatic compatibility for edge-supported W. Uniform split gives radius >=1/(2 kappa(G)), where kappa=min sum row l2 over nonnegative edge splits summing to 1. This is a sufficient radius, not an assertion of optimality for general graphs. Candidate 94-query CI. Classical PSD completion, cone inclusion numbers (Nae vd al/Woerdeman 1998), and latent group lasso (Obozinski et al. 2011) are relevant prior art; no claim of mathematical priority.

## Compositional dual estimate (OPEN)

A trace-B completion of every unit edge request is a certificate that every supported PSD correction aI+Y has ||Y||_1<=aB, by testing the opposite sign request and Schur pairing. Applying the compatible reserve theorem gives ||Y||_1<=2a sum row-l2(W), including all optimal theta corrections (a=theta) on triangle-free graphs. This also works for graphs with triangles when the individual nonzero leaf supports are independent. A fractional vertex cover u induces W_ij=u_i/(u_i+u_j) on edges, so row-l2(W)<=u_i sqrt(deg i); the optimal split bound cannot be worse than the LP cover bound. This last comparison is currently mathematical, not a separate Lean theorem. Numerical SciPy/HiGHS LP and SLSQP epigraph optimization: P4 factor 4.828427 (cover) vs 4.472136 (split); exact directed split (0,1/2,1) along path edges, hence 2 sqrt(5). Path n=10 numerical split ~12.806248 vs LP 13.313709; SLSQP did not report convergence for that case, so treat only as feasible candidate, not optimum. Star n=10 yields 6 for both. 98-query combined audit pending. No manuscript or publication changes.

Initial compatible reserve build 48077529339 had a single error: the empty sum of PSD patches needed the explicit PosSemidef.zero lemma. The other proof bodies reported no errors; the full audit still requires a successful build.

## Indexed compatible patches and LP dominance (OPEN)

An arbitrary finite patch index P with a center map P->V permits repeated centers and multiple independent leaf subsets per vertex. The compatible star composition proof extends without triangle-free assumption on G; edges receive the sum of their designated incident requests. In particular, single-edge patches always work. Also formalize the map from any feasible fractional vertex cover u to a nonnegative exact split W_ij=u_i/(u_i+u_j) on edges, with every row Euclidean norm <=u_i sqrt(deg i). The old LP upper bound is therefore dominated by the optimized split on triangle-free graphs. Two additional declarations, 100 target. No claim that a split is the best possible completion, even on forests; the classical chordal completion criterion yields strictly better results on P4 (trace cost 4 for unit edge box, versus split cost 2 sqrt5).

CI 48078125138 compiled CompatibleReserves and found only a Nonempty V requirement from a reused symmetry helper in SplitBounds. Replace that helper by its elementary entrywise proof, so the new statement also holds on the empty vertex type. No extra hypothesis.

## Exact free completion duality (OPEN)

For every finite nonempty graph and B>0, every symmetric unit edge request has a PSD completion of trace B (diagonal may depend on request) iff every edge-supported Y with I+Y PSD has entrywise l1 <= B. Necessity tests opposite signs. Sufficiency separates the masked target T/B from the compact convex trace-one PSD projection. Symmetrize the masked functional into D; strict separation at u>0 gives uI-D PSD, so Y=-D/u is a normalized sparse correction whose norm contradicts separation. This characterizes the exact adaptive completion budget via a compact sparse PSD maximum, rather than asserting that the star construction is globally optimal. It is a form of classical cone polarity applied to this budget; bibliographic gate includes sparse PSD and completion cone duality (Zheng et al., Math Prog 2020), Nævdal--Woerdeman 1998, and chordal completion. The common-diagonal budget is a distinct optimization with the quantifiers reversed. Target 104 queries. Candidate until verified.

Initial exact-budget CI 48079571918 reported a constant-map continuity goal, missing adjacency decidability in the functional expansion statement, and one masked matrix smul simplification. Use explicit continuous_const, local classical decidability, and the two masked zero entries. All previous 100 queries passed at 08fb67458fa9b097e1955d23825a2060a9de0a23 (run 48078825867, 6932 jobs), including indexed composition and LP dominance. The full 104-query extension is pending.

## Compatible-reserve exploration — 104/104 PASS

Immutable source e97bfe259f4c906e6ae6c0686c4227f90f9b8a57; full CI https://github.com/jtraverso/lovasz-theta/actions/runs/48080228269, 6934 jobs, all 104 distinct queries matched, each exactly propext, Classical.choice, Quot.sound. The 17 new declarations relative to Draft 0.7 certify compatible star patches, exact Euclidean patch budget, repeated centers, fractional cover dominance, theta norm improvement, and the exact adaptive trace completion budget iff normalized sparse PSD l1 bound. Research proof and novelty gate: research/compatible-reserves/RESULTS.md. The fixed-diagonal polar characterization, forest equality, exact K_{2,m} formulas (strict reserve price iff m odd >=3), and general complete bipartite partial-Hadamard equality criterion are MATH, not yet separately Lean-certified. The exact reserve price is a promising graph-theoretic question; related matrix max-/trace-norm theory and cone inclusion numbers prevent a premature priority claim. Numerical script is stored alongside the research note. Draft 0.7 and the reserved DOI remain unchanged. No new publication. Earlier OPEN flags for the 104 declared theorems are historical.

## Fixed-diagonal polarity extension (OPEN)

Use compact trace-one diagonal-plus-edge projection rather than closedness of an unbounded cone. Separation at positive trace yields a supported PSD test uI-D, contradicting nonnegative pairing. Consequently a common diagonal is feasible for all unit edge requests iff its pairing with the diagonals of all supported PSD tests dominates their off-diagonal absolute mass. Candidate 110 queries. Existing 104-query pin unchanged.

## Forest reserve equality (OPEN)

Use bridge-cut sign functions, then PSD convex combinations of two rank-one correlations to realize one edge while preserving all others. Finite Schur products realize every real unit request on forests with diagonal one. Hadamard product with a single all-positive completion preserves its entire diagonal for every request, including weighted boxes. Six further queries, 116 target. This avoids explicit sign-corner interpolation and chordal completion infrastructure.

## Two-hub exact sign patterns (OPEN)

For normalized sign patterns on Bool ⊕ J, the exact trace cost is 2 sqrt(2k)+2 sqrt(2l), where k,l count the two leaf types. Lower bound via Gram factorization of any PSD completion, Cauchy--Schwarz on sum and difference of hub columns, and AM--GM. Upper bound via two explicit rank-one patches with independent supports in the type coordinates, including empty types. Five additional declarations, 121 target. Robust maximization over sign patterns and common-diagonal optimality remain separate steps.

Fixed diagonal polarity passed at 3e3164df7612d6d31c674400db4d38144aa2b032 (110 queries, run 48082856386). Forest build 48083560781 reported two errors, both repaired by an explicit nonreachability hypothesis and a definitional change for the all-ones empty product. Two-hub exact sign patterns have been added, so next full audit target 121.

## Adaptive two-hub budget (OPEN)

Use mathlib convexHull_pi / mem_convexHull_pi to pass from sign corners to the full real unit box. Sign switching normalizes the first hub row without changing trace. The exact integer balanced bound is derived from k*l<=floor(m/2)*ceil(m/2), with a supplied balanced partition yielding the reverse inequality. Seven declarations, 128 target. Fin m balanced partition existence and common-diagonal lower bound are next.

CI 48084195665 built ForestReserves; TwoHubPatterns failed only on sum/multiplication normalization and an unavailable Bool-univ lemma. The repairs expand the multiplication before simplification and use a decidable explicit enumeration of Bool. Combined audit pending.

## Exact reserved two-hub budget (OPEN)

General indexed compatible stars give B_res(K_p,q)<=2p sqrt(q) directly. For two hubs, a mixed pair of prescribed sign columns and the same Cauchy--Schwarz argument give H+(m/2)(d_j+d_k)>=4 sqrt(m), where H is the reserved hub diagonal sum. Average over distinct ordered pairs, obtaining the same bound for H+sum_j d_j without assuming a uniform diagonal. This proves the exact common-diagonal budget for m>=2. Four new declarations, target 132. Requires full CI.

## Two-hub exact parity separation (OPEN)

Existence of a balanced sign partition follows from Finset.exists_subset_card_eq. The exact adaptive budget is then unconditional. The sum-of-squares comparison gives equality with 4 sqrt(m) iff m is even, and strict inequality iff odd. Combined with twoHub_reserved_exact this proves the gap for all m>=2 once the build passes. Five added queries, target 137.

CI 48084805391 built the forest and exact sign pattern modules. TwoHubAdaptive had two trivial sign-normalization errors, now corrected with simp/norm_num. The full audit includes the reserved two-hub lower bound and exact parity comparison (137 target).

CI 48085526760 built both the exact sign-pattern and adaptive modules. BipartiteReserves reached the two-hub pair averaging; the reported errors were the new Std.Symm/Std.Irrefl structure fields, a local cardinality abbreviation, the cast of one, and 2*2 normalization. Corrected. Full 137-query CI pending.

## Manuscript Draft 0.8

The manuscript is updated in English Markdown, now titled Robust positive semidefinite completion: compatible reserves and attained duality in Lean. The certified immutable source is 3e3164df7612d6d31c674400db4d38144aa2b032; CI 48082856386, 110 distinct declarations, exactly propext, Classical.choice, Quot.sound. The 104- and 110-query closures establish the compatible compositions and the two exact budget criteria. The forest and two-hub extensions are implemented; the combined 137-query CI is still pending or not yet successful. Their prose proofs are included with explicit scope in Appendix A. General complete-bipartite trace/max-norm identities and partial Hadamard criterion remain mathematical proofs. No DOI publication or changes to frozen Mycielski release. Prior Draft 0.7 is preserved in history.

CI 48086238371 compiled all extension modules through BipartiteReserves. The only reported error is the elementary natural-number division inequality in the balanced partition existence lemma. Replaced simp by explicit card_univ followed by omega. No theorem statement changed. Final 137-query build required before promotion of the audit reference.

## Draft 0.8 — certified two-hub and forest closure, 137/137 PASS

Immutable source 9c2bcd720c509b1bf6e27fb1ae47b89ab9618e06; https://github.com/jtraverso/lovasz-theta/actions/runs/48087301623; full build completed successfully (6986 jobs), all 137 distinct axiom queries matched the declarations in Audit.lean and use exactly propext, Classical.choice, Quot.sound. All six forest declarations, exact two-hub corner cost, convex box, balanced partition, exact adaptive and reserved thresholds and odd-even separation passed. In particular, m>=2: B_ad(K_2,m)=2sqrt(2 floor(m/2))+2sqrt(2 ceil(m/2)), B_res=4sqrt(m), strict iff m odd. The manuscript's Appendix A and source reference now include all 137 audited declarations. General complete bipartite upper construction is certified; general trace/max-norm identities and full partial Hadamard criterion remain mathematical prose. No claim of priority, DOI publication, or release; Mycielski frozen dependency unchanged. Exact audit stored at preprints/THETA-SDP/04_integrity/axiom-audit-137.txt. Earlier OPEN markers for the 137 declarations are historical and superseded.


## Draft 0.10 — chordal equality and improved Hadamard threshold

The English manuscript incorporates the reviewer’s weighted chordal extension: choose a completion of the all-negative envelope, use the diagonal-center interval criterion on each maximal clique, and invoke classical chordal completion (with a compactness limit for the PSD boundary). It records the exact clique SDP and the unweighted complete-graph budget. For complete bipartite graphs the identity B_res(K_p,q)=2 sqrt(pq)(1+q_R(K_p,q)) is derived from partwise diagonal averaging and congruence / max-norm factorization, with explicit credit to Nævdal–Woerdeman [23], Section 4. The strengthened Hadamard threshold q>=2^ceil(log2 p) uses the first p rows of a Sylvester Hadamard and does not require divisibility of q by its order. For p>=3, q not divisible by four implies strict inequality in this range. The introduction now foregrounds the budget comparison, compatible composition, and equality/separation results. All new extensions are MATH, not additional CERT. The frozen source 9c2bcd720c509b1bf6e27fb1ae47b89ab9618e06 and historical 137-query CI 48087301623 remain unchanged; every declaration still has exactly the three classical axioms. No new Lean build or publication; DOI remains reserved.

## Paper I final formalization — sparse elimination (OPEN)

A direct PSD pivot residual is obtained by projecting Gram columns orthogonally to a pivot column. Sparse elimination on an active finite set uses a simplicial vertex and gives a nonnegative pairing with any matrix PSD on each clique. The induced-subgraph simplicial-vertex property is the graph hypothesis; no cross-toolchain import of the registered chordal library. Candidate 140-query audit. Full verification required.

Candidate clique completion and weighted reserve theorem added over simplicial elimination, plus the order-to-elimination adapter. Audit target 143. No publication change.

## Complete-split and reciprocal clique constraints (OPEN)

Candidate direct PSD proof for diag(a)-J iff sum 1/a<=1 for positive a. For a complete-split graph, all-negative request forces squared norm of summed hub Gram vectors A=H-k(k-1), and leaf trace L satisfies A L>=m k^2. AM-GM yields exact lower k(k-1)+2k sqrt(m). Upper construction adds the robust clique diagonal k-1 and indexed cross-star reserves which do not touch hub edges. Target 146 queries. Pending CI.

## Clique budgets (OPEN)

Derive split elimination without external graph library. On elimination graphs, exact common-diagonal and adaptive feasibility agree at every positive trace budget. The common diagonal d>=0, sum d>0 is feasible iff every clique has sum_i 1/(d_i+1)<=1. Three further audit queries, target 149.

## Split profile scalar elimination (OPEN)

For fixed clique coordinates x and neighbor masses s_j<1, eliminate each independent variable y_j by y_j=1-s_j. The lower bound and attained minimum are explicit, including isolated leaves s_j=0. The inverse coordinate transform d_i=1/x_i-1 is also formalized for 0<x_i<=1. Four declarations, audit target 153.

## Paper I freeze — Draft 0.11

Source pin 9460d59b70e47223df9cefe4007eb7cf21932eff, run 48109226887 PASS, 149 distinct axiom queries each exactly propext, Classical.choice, Quot.sound. Verified sparse PSD pivot elimination, clique completion under perfect/simplicial elimination, weighted reserve, reciprocal clique constraints, complete-split exact bounds. The manuscript integrates reciprocal chordal and split programs, the exact complete-split formula, and a classical cycle completion consequence with a direct adaptive lower bound. Appendix A distinguishes separate mathematical arguments from audited theorems. No paper II content, no publication, no change to the frozen Mycielski package. See preprints/THETA-SDP/04_integrity/FREEZE.md.

## Paper I definitive formal core freeze — 153/153 PASS

Certified immutable source 33586aeee4a7133917566e8211d2c3f6302a6051, tree 83d5c80118e7f6c56c73f802c1a8cf4834666f5f, full CI https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891, 6994 jobs. All 153 distinct declarations use exactly propext, Classical.choice, Quot.sound; no sorryAx in audited dependencies. SplitProfiles is now certified, including the attained independent-side objective and inverse coordinate map. The earlier 149-query freeze record is superseded. The final manuscript Draft 0.11 contains 77 numbered equations and 26 references; Appendix A lists all 153 declarations. General factorization-norm identities, Hadamard and cycle formula, and cross-toolchain equivalence remain mathematical scope as explicitly stated. No code change in this documentation commit, no release or DOI deposit. Paper II remains separate.

## Paper I editorial review — Draft 0.13

Current manuscript and review records are synchronized under preprints/THETA-SDP. Draft 0.12 (fc3dc30) normalized the numbering and editorial style; Draft 0.13 specifies the real cycle cone inclusion normalization of Nævdal–Woerdeman [23, (16) and Theorem 4.4] and explicitly delimits the Lean scope in the abstract. The 77 numbered equations, Table A.1 and 26 references are retained. CERT: immutable Lean source 33586aeee4a7133917566e8211d2c3f6302a6051, historical CI 48111519891, 153 declarations with the three standard axioms. MATH: general matrix-norm/cone-inclusion identities, partial Hadamard criterion and arithmetic obstruction, cycle formula, and auxiliary consequences not separately audited. OPEN: exhaustive priority review, PDF rendering/inspection, Zenodo verification and author-approved release. No new Lean build, no code changes, no DOI publication, and no PSD–Edmonds additions.
