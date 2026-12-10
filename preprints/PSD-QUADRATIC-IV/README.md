# Paper IV — Preprint 1.0

**Preprint 1.0 · December 10, 2026**

Juan Pablo Traverso Gianini

*Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*

This edition organizes the paper around one explicit vertex allocation and its two uses: signed quadratic selection and composition of Poisson matching laws. It includes the final bilingual manuscripts, exact certificates, the preserved compiled formal companion, and the completed mathematical and editorial review. The version remains **Preprint 1.0**.

**DOI reserved by Zenodo:** `10.5281/zenodo.25058093`. This is the official reserved identifier; registration and activation await publication of the Zenodo record. The [reservation receipt](02_validation/ZENODO-DOI-RESERVATION.json) records that distinction. Public repository publication and the fresh CI build are tracked separately from the reserved deposit.

The public repository destination is [jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta), under `preprints/PSD-QUADRATIC-IV/`. The complete distribution is `distributions/PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.zip`, with top-level directory `psd-quadratic-paper-iv-v1.0`.

## Reading the paper

- [English manuscript](01_manuscript/paper-iv-preprint-1.0-en.pdf)
- [English manuscript in Markdown](01_manuscript/paper-iv-preprint-1.0-en.md)
- [Spanish manuscript](01_manuscript/paper-iv-preprint-1.0-es.pdf)
- [English formal companion](05_formalization/companion-en.pdf)
- [Spanish formal companion](05_formalization/companion-es.pdf)
- [Response to this review round, in Spanish](RESPONSE-TO-REVIEW.md)
- [Internal audit](02_validation/AUDIT.md)
- [Formal compilation and scope audit](02_validation/FORMAL-AUDIT.md)
- [Final source-integrity and Certo gate](02_validation/FORMAL-FINAL-REVIEW.md)
- [Gem and chordal classification review](02_validation/GEM-CHORDAL-REVIEW.md)
- [Square, local-minimum law and clique-constant review](02_validation/RETENTION-ANALYTIC-REVIEW.md)

Each manuscript and companion is also supplied in Markdown and TeX. The English and Spanish manuscripts have 48 and 50 pages respectively, with 1,482 identical mathematical expressions in the same order, 84 numbered equations, two figures and two tables. The figures are included in vector PDF and SVG. The mathematical sources and evidence required for the stated checks are included; no private repository access is needed.

## Mathematical structure

Section 2 presents categorical allocation, the PSD block budgets, and two locality statements. Proposition 2.7 shows that universal rationality is equivalent to universal rationality of every block, as a consequence of the block-assignment identity of Paper III. Theorem 2.8 gives the exact product of admissible retention intervals for arbitrary block exponents at least two. For a common exponent, the graph's optimal factor is the minimum of its block factors.

Section 3 develops the rational block oracle and the irrational obstructions. The house has the exact integer-weight optimum $20-12\sqrt2$. Appendix C supplies its complete graph reduction and attaining representation. The scalar upper bound now follows from one weighted sum-of-squares identity, which also determines the unique maximizing scalar parameters.

Sections 4 and 5 develop the local laws and their global consequences. Proposition 4.8 gives

$$
\kappa_r(C_5)=1,\qquad
\kappa_r(K_{2,m})=\kappa_r(C_4)
\qquad(r\ge2,\ m\ge2).
$$

Appendix D contains the capacity-dual argument and all cases, with shorter exact inequalities for the pentagon. Corollary 5.3 applies both optimization and retention to graphs assembled from books, pentagons, and width-two complete bipartite blocks. The rational optimization assertion is quadratic; the retention assertion covers every real exponent at least two. The universal triangle-free threshold remains open between the square threshold and four.

## Formal scope and exact certificates

The current portable source is [05_formalization/source/](05_formalization/source/). Its preserved clean aggregate build and portable reproduction both passed. The final check binds those receipts and logs to the unchanged sources by hashes. The audit contains **259 named declarations, including 195 theorems**: 220 inherited declarations, 36 declarations in added author modules, and three direct Certo exports. The eleven inherited mathematical source files are unchanged. The exact transitive axiom union is `propext`, `Classical.choice`, and `Quot.sound`. The final integrity check is distinguished from a new compiler run; the public CI workflow supplies the separate fresh-build gate before tagging.

The new matrix allocation theorem constructs a supported PSD correlation matrix for every assignment, proves its squared-coordinate barycenter, and combines signed selection with a finite Poisson matching law. Its inputs are supplied local matrices, budgets, and local laws. The recursive graph decomposition and the two complete graph-locality theorems retain their manuscript proofs. The house and retention modules certify the stated scalar identities and inequalities, including their boundary cases; they do not replace the global graph reductions.

[03_reproducibility/certo/](03_reproducibility/certo/) contains nine exact Certo certificates. All nine were replayed successfully in a new isolated copy for the final gate. The three generated ideal identities are included and covered by the preserved Lean build. Supplementary exact checks include the 32 gem/obstruction checks, the explicit house witness and the rational square-threshold enclosure.

[psd-iv-formal-preprint-1.0.zip](05_formalization/psd-iv-formal-preprint-1.0.zip) packages the current portable formal source. This snapshot is byte-identical to the reviewed `f0902fa` baseline. The earlier freeze `e021d9a` remains historical provenance. Both are identified explicitly in the integrity records.

## Reproduction

Run these commands from the package root to check the delivered mathematical certificates and package:

```sh
python3 03_reproducibility/verify_house_witness.py
python3 03_reproducibility/verify_gem_chordal.py \
  --manuscript 01_manuscript/paper-iv-preprint-1.0-en.md
python3 03_reproducibility/verify_c4_power_curve.py
python3 03_reproducibility/verify_certo.py --certo /path/to/certo
python3 03_reproducibility/verify_package.py
```

The house checker requires SymPy. The Certo replay requires a compatible installed Certo CLI; the delivered run used version 0.40.0. The document-parity part of package verification requires Pandoc. These checks validate the distributed evidence without regenerating the documents.

To rebuild the formal project with the pinned Lean 4.35.0-rc3 toolchain, run

```sh
python3 05_formalization/source/rebuild_formal.py \
  --lake /path/to/lake --get-cache
```

The helper verifies the source and dependency pins, builds every project module, and repeats the declaration and axiom audit. The source README explains the dependency cache and output records. This is a Lean compilation and audit, without a new native or alternative-kernel replay.

Document and archive regeneration use

```sh
python3 03_reproducibility/build_documents.py
python3 03_reproducibility/make_review_archive.py --output ../output
```

Document builds require Pandoc and a complete XeLaTeX installation, or Tectonic with its dependencies available. Figure regeneration requires Matplotlib and mpmath. Regeneration can change PDF metadata or logs; verify the delivered snapshot before rebuilding it. The final byte-level records are kept in `04_integrity/` and the corresponding archive receipts.
