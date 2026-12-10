# Paper IV · Preprint 1.0 · Internal review

**Decision: PASS for private author review.**  
**Date: December 10, 2026.**  
**Edition: private review; version remains 1.0.**

This round restructures the article around block allocation, simplifies the house and pentagon calculations, and extends the formal development. Its baseline is the private review commit `75b6065d2de7208e5a26888a8d2135201875f102`. The historical formal freeze at `e021d9a07d8877775e5d14f44e0266e578368bad` remains unchanged. No public release, public repository change, or Paper IV DOI is part of this work.

## 1. Mathematical organization

The title is *Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*. The abstract and introduction begin with the shared construction. Section 2 treats its first moments and its matching moments, the PSD budgets, and both locality statements. Arithmetic block problems follow in Section 3, exact matching laws in Section 4, and global consequences in Section 5. The house theorem and obstruction figure now belong to the rationality section. The remaining conjecture is numbered 7.1.

| Result | Current location and checked scope |
|---|---|
| Universal rationality is equivalent to rationality of every block | Proposition 2.7. Induced heredity and the finite block-assignment identity prove both directions, including the edgeless case. The identity is credited to Paper III; the corollary is not presented as an independent priority claim. |
| Exact blockwise Poisson retention | Theorem 2.8 and Corollary 2.9. The full product of closed factor intervals allows different exponents on different blocks. The common exponent gives the minimum of block constants. |
| Rational optimization and chordal classification | Theorems 3.4–3.5. The book oracle and triangle-free oracle remain unchanged. The common graph class is illustrated again in Corollary 5.3. |
| House obstruction | Proposition 3.6 and Appendix C. The diagonal-coupling and finite-branch reduction identify the global optimum; the new scalar certificate gives the same value, $20-12\sqrt2$. The equality assertion is explicitly scalar. |
| Square, pentagon and width two | Theorems 4.6–4.7 and Proposition 4.8. The square retains its exact curve, $\kappa_r(C_5)=1$, and $\kappa_r(K_{2,m})=\kappa_r(C_4)$ for $r\ge2$, $m\ge2$. |
| Finite threshold and joint application | Proposition 5.1 preserves finiteness exactly for triangle-free graphs and the bound four. Corollary 5.3 combines rational optimization with exact block factors for bridges, books, pentagons and $K_{2,m}$. Its rational description of a law requires $r=2$ and a supplied rational matrix. |

The local minimum law, clique constants, complexity arguments, threshold proof and all prior proof cases remain present. The equation and result [crosswalk](crosswalk.json) records their new locations. Historical independent proof reviews are retained under `prior-review/` with their old numbering clearly identified.

## 2. Optimization round and exact certificates

For the house, write $h=\sqrt2$, $y=(3h-4)/2$, $V=20-12h$, $D=p+q+pq$, $B=\sqrt{pq(1-p)(1-q)}$, and $S=3-pq-Dt^2+2Bt$. The upper-bound argument is replaced by

$$
D(V-S)=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

This identity removes two numbered intermediate equations. The zero-budget case is handled explicitly. Equality holds exactly when $p=q=y$ and $t=h-1$ within this scalar problem. Both the identity and the complete equality case were proved in Lean; no uniqueness of Gram representations is asserted.

The pentagon proof replaces its four-edge minimization by a nonnegative numerator decomposition and the margin $1-3bc\ge1/4$. The full-support argument becomes a single identity involving squares and nonnegative adjacent-budget terms. The zero-budget boundary is proved separately. A supplemental Bernstein expansion proves the relevant slack nonnegative on the whole box $[0,1/2]^5$. The width-two three-column case also has an exact nonnegative identity.

The installed **Certo 0.40.0** CLI generated nine certificates. All nine passed a separate `certo verify` call with result `valid complete`; the delivered copies were replayed again. Their specifications, proofs, logs and hashes are in [the Certo receipt](../03_reproducibility/certo/CERTO-RECEIPT.json). Three actual Lean exports of the polynomial identities were subsequently compiled, byte-identical to the exported files. The domain inequalities and boundary arguments were proved in the authored Lean modules. A successful Certo certificate is not represented as a certificate for the entire graph reduction.

The [mathematical review](../03_reproducibility/certo/MATHEMATICAL-REVIEW.md) records the identities and hypotheses. Twelve additional exact symbolic and boundary checks pass. The inherited explicit house witness retains its 21 exact checks. The square threshold checker also passes with

$$
2.457914286470267<r_0(C_4)<2.457914286470268.
$$

That enclosure uses rational series bounds and the analytic maximum argument in Theorem 4.7; it is not attributed to Lean or to Certo.

## 3. Fresh Lean build and its boundary

| Source layer | Named declarations | Theorems |
|---|---:|---:|
| Eleven inherited mathematical modules | 220 | 163 |
| Four new authored mathematical modules | 36 | 29 |
| Three direct Certo exports | 3 | 3 |
| **Current aggregate** | **259** | **195** |

The new portable source package has 37 files. Its manifest identifies 27 reproducible source/configuration files; its 20 Lean files comprise 18 mathematical modules and two aggregate/audit modules. The eleven inherited mathematical files are byte-identical to the historical freeze.

The build uses Lean **4.35.0-rc3**, with Mathlib fixed at `c55e6e786f49471c72fbddbec5415808896aec1e` and all dependency revisions recorded. A clean copy of the portable source package started without compiled project artifacts and rebuilt every project module, treating warnings as errors. Pinned dependency artifacts were reused. The subsequent declaration audit agrees with the manifest, declaration by declaration. Its transitive axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`. No admitted proof or custom mathematical axiom occurs in the mathematical sources. This round includes a fresh Lean build, but no new native or independent external kernel replay.

`GraphAllocation.supported_common_budget_principle` now combines an actual supported PSD matrix with a finite Poisson law using the same vertex budgets. Matrix feasibility, prescribed zeros, squared coordinates, their expectation, matching support and exact marginals are proved. The barycenter identity is not an assumed conclusion. The input is an explicit family of local matrices, local laws and budgets.

**The recursive graph extraction remains outside Lean.** Proposition 2.7, Theorem 2.8 and the full graph reductions are therefore not claimed as end-to-end formalized theorems. The graph-to-scalar reductions for the gem and house and the graph-to-capacity arguments for the pentagon and width-two family retain their manuscript proofs. Section 6, its table and both companions state this boundary consistently.

Evidence: [formal audit](FORMAL-AUDIT.md), [scope report](FORMAL-SCOPE-REPORT.md), [build receipt](../05_formalization/source/build-receipt.json), [declaration manifest](../05_formalization/source/declaration-manifest.json), and [portable source README](../05_formalization/source/README.md).

## 4. Bilingual documents and layout

| Document | Pages | Mathematical expressions preserved | Numbered equations |
|---|---:|---:|---:|
| English manuscript | 48 | 1466 | 84 |
| Spanish manuscript | 50 | 1466 | 84 |
| English formal companion | 5 | 66 | 0 |
| Spanish formal companion | 5 | 66 | 0 |

The manuscripts contain two figures and two tables. The figures are renumbered in their new reading order. English and Spanish have exactly the same ordered mathematical expressions and equation tags. Every expression survives conversion to TeX. The equation identifiers are unique, their references resolve, and the changes to numbered equations are recorded in [editorial-checks.json](editorial-checks.json). All current Markdown, TeX and PDF hashes agree with their build receipts.

The final four builds report no overfull boxes, undefined references, undefined control sequences or missing characters. A text-geometry scan covers all 108 pages without a boundary or replacement-character issue. Enlarged visual review is recorded separately in the final reports. It found and corrected two page-break issues in the initial layout: a figure separated from its caption and a table heading separated from its table. The builder now keeps figures with their captions and reserves space before table headings.

The final visual reviews cover all 48 English and 50 Spanish manuscript pages through contact sheets, with 18 English and 15 Spanish pages inspected individually at enlarged resolution. Every page of both five-page companions was inspected individually. The corrected figure and table breaks were rechecked in the final files. No unresolved visual defect was observed within this coverage. See [English PDF review](PDF-VISUAL-EN.md) and [Spanish PDF review](PDF-VISUAL-ES.md). Contact-sheet review is not represented as enlarged inspection of every page.

The deterministic distribution builder verifies the package, its SHA-256 manifest, the formal ZIP and its extracted source files; it then extracts the complete review archive into a fresh directory and repeats the package checks there. When supplied the installed Certo path, it also replays all nine certificates from that extracted copy. The external distribution receipt records the resulting archive digest and the observed outcomes. The source package remains self-contained and portable.

## 5. References and public accessibility

The bibliography has 20 entries. It credits Schmidt for the three-spin support calculation and cites Howorka's original 1981 article. The duplicated diagonal-coupling discussion is replaced by a reference to Lemma C.1. Orphan conjecture labels, unused theorem-number notes in the bibliography, and the unpublished working-note reference have been removed. The title pages include the verified author contact, ORCID, MSC classification and keywords.

Paper III's DOI is included as stated in its versioned official metadata, alongside its public versioned source. The review did not establish activation of that DOI. The Poisson reference uses its public versioned repository source; the DOI described as reserved in that repository's metadata is not presented as an active deposit. [Reference checks](reference-checks.json) record this distinction. No Paper IV DOI is assigned.

The current manuscript, companions and portable source documentation contain no active link to the private research repository. Commit identifiers and the plain repository name are provenance only. The package contains the required sources and evidence and does not require private repository access.

## 6. Remaining scope

**OPEN formalization:** recursive extraction and normalization along graph blocks; the resulting unconditional graph locality theorems; the remaining graph reductions and algorithms.

**OPEN mathematics:** Conjecture 7.1, the wheel's universal-rationality status and the sharp universal triangle-free retention threshold. The interval $r_0(C_4)\le r_{\mathrm P}\le4$ remains unchanged.

**Publication:** author authorization is required before any public release. This round is a private Preprint 1.0 revision, with a private backup and review package. A comprehensive priority review or journal-selection decision is not claimed by these mathematical and artifact checks.
