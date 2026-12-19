# Paper IV — Preprint 1.0.2

**Preprint 1.0.2 · December 19, 2026**

**DOI:** [10.5281/zenodo.25058092](https://doi.org/10.5281/zenodo.25058092) (all versions) · This version: [10.5281/zenodo.25412164](https://doi.org/10.5281/zenodo.25412164) · [Versioned release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.2)

Juan Pablo Traverso Gianini

*Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*

This edition completes the graph-level Lean formalization, sharpens the common-denominator bound for the concrete rational optimizer, and incorporates the final bilingual editorial review. The frozen source, public interface, manuscript correspondence, exact certificates, and integrity evidence are supplied together.

Preprint 1.0.2 corrects the release texts of Preprint 1.0.1 ([DOI 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093)): it adds the openai/math attribution notice to four adapted Lean modules, cites two `BinaryBookPadded` declarations in the coverage row of Proposition 3.2, and replaces a reference to port records that were not shipped with a pointer to the file headers. The manuscripts and formal companions are unchanged from Preprint 1.0.1 (byte-identical; their headers still read 1.0.1); this edition corrects attribution notices in the formal package. No mathematical statement, proof or Lean declaration changes; see the [changelog](RELEASE_NOTES.md).

## Read and review

- [English manuscript (PDF)](01_manuscript/paper-iv-preprint-1.0.1-en.pdf) · [Markdown](01_manuscript/paper-iv-preprint-1.0.1-en.md)
- [Spanish manuscript (PDF)](01_manuscript/paper-iv-preprint-1.0.1-es.pdf) · [Markdown](01_manuscript/paper-iv-preprint-1.0.1-es.md)
- [English formal companion](05_formalization/companion-en.pdf) · [Spanish formal companion](05_formalization/companion-es.pdf)
- [Manuscript statement correspondence](02_validation/MANUSCRIPT-COVERAGE.md)
- [Public manuscript API: all 625 interfaces](05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md)
- [Complete proof catalog and visibility](05_formalization/source/audit/export/THEOREMS.md)
- [Internal release audit](02_validation/AUDIT.md) · [Independent semantic review](02_validation/SEMANTIC-DELTA-REVIEW.md)
- [Release notes](RELEASE_NOTES.md) · [Response to final observations](RESPONSE-TO-REVIEW.md)

Download the [complete distribution](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.2/psd-quadratic-paper-iv-v1.0.2.zip) or the [standalone formal-source archive](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.2/psd-iv-formal-preprint-1.0.2.zip) from the versioned release. The complete distribution has top-level directory `psd-quadratic-paper-iv-v1.0.2` and contains both manuscripts, companions, sources, and verification evidence. The previous [Preprint 1.0.1 release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.1) and [Preprint 1.0 release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0) remain the historical records of those editions.

## Mathematical changes

The graph-locality results start from arbitrary supported PSD matrices and the canonical blocks of the input graph. The rational optimizer receives the graph and signed rational weights, performs the local book and exact weighted-matching computations, and returns rational squared coordinates with a feasible block assignment. The correctness theorem supplies a realizing real PSD matrix. Its binary Turing-machine implementation has a proved polynomial running-time bound.

For a book with ell_B leaves and e_B = 2 ell_B + 1 edges, the auxiliary value count is

$$
C_B=4\left(1+\ell_B+\binom{\ell_B}{2}\right),\qquad 2C_B=e_B^2+7.
$$

With m graph edges and T(G) = m + sum_B C_B, the new estimates are

$$
2T(G)\le m^2+9m,\qquad
0<D\le 2^{64(L+1)T(G)}\le 2^{32(L+1)(m^2+9m)}.
$$

Every dynamic-programming message and the returned optimal value has reduced denominator dividing D. If all book blocks have at most k edges, T(G) <= m + 4km. Theorem 3.4 explains the masked-weight identity and identifies the Lean endpoint for the explicit oracle constant 64.

The existing numerical height bounds continue to support the binary running-time proof. The sharper denominator estimate is not a claim of an implementation runtime speedup. The separate rational compact-law extraction is verified computable, without a running-time bound.

## Formal verification

| Gate | Frozen result |
|---|---|
| Every local Lean source | 1,136 strict compilation receipts |
| Selected manuscript interfaces | 625: 541 theorems and 84 definitions |
| Previous completed baseline | All 606 interfaces preserved; 19 added |
| Public manuscript import | 625 of 625 accessible through `import PaperIV` |
| Complete local kernel census | 35,526 declarations in 1,129 classified modules |
| Exhaustive public proof client | 18,513 public proposition-valued declarations |
| Transitive axiom union | `propext`, `Classical.choice`, `Quot.sound` |

The selected dependency closure contains 1,017 local modules; the public root closure contains 1,079. The census includes 24,464 declarations of theorem kind and 24,774 proposition-valued declarations. Support libraries, generated declarations, and private helpers are included in the census counts. They are not counts of new manuscript results. All 6,261 private proof helpers are documented with their original visibility. All public proofs and all selected manuscript interfaces have independent public-import checks.

The semantic inventory covers 38 proved printed entries, including three introductory summaries and one numbered example, plus the explicitly open Conjecture 7.1. The full correspondence also covers unnumbered examples, tables, appendices, and auxiliary structural assertions. The declaration census and compilation gates are separate from that semantic review.

## Public dependencies and identifiers

Reference [12] points to the already public [Poisson v1.0 release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0) and its PDF. The Paper IV source supplies the general contact and transcendence proofs used by Corollaries 5.4 and 5.5. The [dependency audit](02_validation/dependencies/DEPENDENCY-AUDIT.md) records the publication and formal-source checks.

The citation identifiers are the concept DOI [10.5281/zenodo.25058092](https://doi.org/10.5281/zenodo.25058092), which resolves to the latest edition, [10.5281/zenodo.25412164](https://doi.org/10.5281/zenodo.25412164) for this edition, [10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) for Preprint 1.0.1 and [10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502) for the cited Poisson preprint. The immutable source anchor and the distribution hashes are recorded in `04_integrity/PROVENANCE.json`.

## Verify the delivered package

The release ZIP contains the complete package. In a Git checkout, reconstruct the archives first by running the following command from the repository root:

```bash
python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .
```

The repository stores the archives in bounded binary parts with individual and aggregate SHA-256 checksums. The helper reconstructs the exact release bytes and rejects conflicting files. See the [archive transport record](02_validation/ARCHIVE-TRANSPORT.md).

Run from the preprint package root:

```bash
python3 03_reproducibility/verify_package.py
```

This validates frozen bytes, source and compiler-receipt bindings, complete catalog reconstruction, public interfaces, semantic-review inputs, bilingual mathematical parity, and the recorded exact-certificate evidence. It requires Python 3 and Pandoc. It does not rerun Lean.

The supplementary exact checks can be repeated with:

```bash
python3 03_reproducibility/verify_house_witness.py
python3 03_reproducibility/verify_gem_chordal.py --manuscript 01_manuscript/paper-iv-preprint-1.0.1-en.md
python3 03_reproducibility/verify_c4_power_curve.py
python3 03_reproducibility/verify_certo.py --certo /path/to/certo
```

The house checker requires SymPy. The delivered Certo replay used version 0.40.0 and passed all nine certificates. Its three generated Lean identities match the compiled source byte for byte.

## Rebuild Lean and the public clients

Install the pinned Lean `4.35.0-rc3` toolchain, then run:

```bash
python3 03_reproducibility/rebuild_formal.py --output-dir /path/to/new-build --get-cache
```

The helper verifies the source manifest and all nine dependency commits, prepares a separate build directory, compiles every local source with strict warnings, and repeats the selected and exhaustive public-interface audits. It leaves the delivered snapshot unchanged. `--lean-prefix` selects an installed toolchain and `--dependency-cache` reuses pinned external package sources; it does not reuse local project objects. `--prepare-only` validates preparation and does not report a build PASS.

See the [source guide](05_formalization/source/README.md) and [final Lean report](05_formalization/source/audit/FREEZE-LEAN-REPORT-20261212.md) for the exact command order and scope. This is Lean kernel compilation and an axiom audit, not an additional independent-kernel verification.

## Regenerate documents and archives

The Markdown, generated TeX, vector figures, series layout, and rendering scripts are included. In a separate working copy, with Pandoc, XeTeX, fonts, Poppler, and PyMuPDF installed:

```bash
python3 scripts/prepare_publication_tex.py
python3 scripts/render_publication.py
python3 scripts/render_visual_review.py
```

The rendering receipt binds each PDF to its Markdown and layout inputs. The visual-review script creates contact sheets; a new rendering requires a new visual review. PDF metadata or logs can change on regeneration, so verify the delivered snapshot before rebuilding it.

`03_reproducibility/make_release_archive.py` produces deterministic ZIP membership, byte hashes, and an extracted-copy verification. The integrity records distinguish the immutable source anchor from the completed distribution. The repository workflow binds the versioned release to its verified commit and asset hashes.
