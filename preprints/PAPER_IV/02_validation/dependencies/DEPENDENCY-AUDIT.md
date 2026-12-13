# Paper IV 1.0.1: public dependency and DOI review

Date: December 12, 2026. This is an independent read-only review of publication metadata and existing formal evidence. It is not a new Lean build or a publication receipt.

## 1. Poisson reference [12]

The cited work is Juan Pablo Traverso Gianini, *Poisson bounds for marked matchings and the optimal retained mass*, Preprint 1.0, December 7, 2026.

Its GitHub repository is public. The [v1.0 release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0) was published on December 7, 2026, at 23:35:28 UTC, with `draft=false` and `prerelease=false`. The tag identifies commit `b36f9d30eed01e28f190079b8a2dd646171d9695`. The [English PDF](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-en.pdf), bilingual companions, proof archive, complete edition, and checksums are public release assets.

The [distribution verification run](https://github.com/jtraverso/poisson-matchings/actions/runs/47945449664) completed successfully on that same commit. The later landing-page commit `7bcca109e9c3cccb4b73a0fe28e27056a1071607` adds the alphaXiv link without replacing the frozen release.

Suggested bibliographic entry:

> J. P. Traverso Gianini. *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0, December 7, 2026. [Version 1.0 (PDF)](https://github.com/jtraverso/poisson-matchings/releases/download/v1.0/poisson-matchings-en.pdf). [Archived release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0).

Public availability of the cited work is satisfied by this release. No new release was made during this review.

## 2. DOI status

The following unauthenticated public API requests were repeated on December 12, 2026, at approximately 10:42:55 UTC:

| Work | Public endpoint | HTTP result |
|---|---|---|
| Poisson I | `https://api.datacite.org/dois/10.5281/zenodo.24954502` | 404 |
| Poisson I | `https://zenodo.org/api/records/24954502` | 404: persistent identifier is not registered |
| Paper IV | `https://api.datacite.org/dois/10.5281/zenodo.25058093` | 404 |
| Paper IV | `https://zenodo.org/api/records/25058093` | 404: persistent identifier is not registered |

The Poisson README, CITATION file, and companion identify its DOI as reserved. The historical Paper IV publication receipt likewise records `OFFICIALLY_RESERVED_NOT_REGISTERED`, `zenodo_published=false`, and a draft containing zero files when last observed. That historical receipt describes the earlier GitHub publication; its current DOI conclusion is corroborated by the HTTP checks above.

Exact-title searches for **Block allocation for sparse semidefinite images** in the public Zenodo and DataCite indexes both returned HTTP 200 with zero results. **No public conceptual DOI was identified.** These searches do not exclude a record published under a different title. No conceptual or version identifier has been inferred from neighboring record numbers.

### Recommended header for the 1.0.1 release candidate

Use the ordinary version/date line:

`Preprint 1.0.1 · December 12, 2026`

Link the repository and companion to the immutable public commit produced by the freeze integration. Omit the assertion **Published Preprint 1.0 DOI**: its DOI is still reserved. Keep the two reserved identifiers in internal release metadata until actual registration is confirmed. A later Zenodo activation must supply the observed version and conceptual DOI metadata before either is added to the public header or citation metadata.

The approval requirement for merging or publishing is an administrative release condition and does not need to appear in the mathematical paper's date line.

## 3. Independent review of Corollaries 5.4 and 5.5

The reference identity and cited claims match:

- Poisson Theorem 2.2 and Corollary 2.3 provide the marked-support comparison and exact odd-order marginals.
- Poisson Theorem 3.1 provides the general optimal common-test-mean mass, its attaining law, and its uniform marginals.
- Poisson Theorem 3.2 proves general transcendence in the mathematical manuscript. The Poisson v1.0 formal companion lists specific positive-contact and transcendence proofs for ranks 3 and 4.

Paper IV supplies the general formal argument needed by its corollaries. The source review confirmed the following graph-level declarations and hypotheses:

| Paper IV statement | Lean declaration | Main hypotheses |
|---|---|---|
| Corollary 5.4, odd orders | `UnifiedPSD.GraphOddClique.kappa_odd` | `s >= 2`, exponent `r >= 0` |
| Corollary 5.4, even orders | `UnifiedPSD.GraphEvenClique.kappa_even` | `s >= 2`, exponent `r >= 0`; theta comes from the proved general optimum |
| General transcendence input | `UnifiedPSD.GeneralMassContact.theta_transcendental` | Every `s >= 3`; stationary contact is constructed |
| Corollary 5.4, arithmetic classification | `UnifiedPSD.GraphCliqueArithmetic.kappa_transcendental_iff` | `n >= 2`, exponent `r >= 0` |
| Corollary 5.5, largest clique block | `UnifiedPSD.GraphCliqueBlocks.kappa_eq_largest_clique` | Finite graph with an edge; every canonical block is a clique; `r >= 2` |
| Corollary 5.5, arithmetic classification | `UnifiedPSD.GraphCliqueArithmetic.clique_blocks_transcendental_iff` | Same graph and exponent hypotheses |

`GeneralMassContact.exists_stationary_contact` establishes contact for the actual optimum, and `GeneralMassTranscendence.mass_transcendental_of_contact` supplies the algebraic obstruction. Their composition proves mass transcendence for every rank at least three. The corollaries do not require general uniqueness of the positive contact.

Source SHA-256 values for the six relevant modules were compared with their existing strict-compilation receipts. All six match receipts reporting `PASS` and exit code 0. No Lean compiler was executed in this independent review. Full paths, source hashes, receipt hashes, source line locations, and the exact scope of these observations are recorded in `DEPENDENCY-AUDIT.json`.

## 4. Evidence files

- `DEPENDENCY-AUDIT.json`: compact combined metadata and formal-source review.
- `POISSON-PUBLICATION-OBSERVATIONS.json`: observed repository visibility, tag commit, release assets, and completed CI run.
- `DOI-HTTP-CHECKS.json`: HTTP status, URL, timestamp, response hash, and record summary for all four DOI checks.
- `CONCEPT-DOI-SEARCH.json`: exact-title search URLs, timestamps, counts, and response hashes.
- `*-response.json`: the unmodified public API response bodies returned during these checks.

No repository, DOI deposit, release, tag, or publication was modified by this review.
