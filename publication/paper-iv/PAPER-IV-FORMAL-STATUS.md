# Paper IV: formal closure and edition history

**Preprint 1.0.1: formally verified and published on December 12, 2026.**

[Official release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.1) · [DOI](https://doi.org/10.5281/zenodo.25058093) · [Publication receipt](../paper-iv-v1.0.1/README.md). The release tag points to `ef9f5ba3219f28aa57434b7831ffdf3b8350fb9c`; the full clean CI reproduction passed before publication.

The 1.0.1 edition supplies the complete graph-level proofs and public manuscript interface. All 1,136 local Lean modules have strict compilation receipts. The selected interface has 625 public endpoints (541 theorems and 84 definitions); the full kernel census and its public-proof client are separate exhaustive checks. The only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The [statement correspondence](../../preprints/PAPER_IV/02_validation/MANUSCRIPT-COVERAGE.md), [independent semantic review](../../preprints/PAPER_IV/02_validation/SEMANTIC-DELTA-REVIEW.md), [public API](../../preprints/PAPER_IV/05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md), and [internal audit](../../preprints/PAPER_IV/02_validation/AUDIT.md) identify the exact claims and verification scope. The conjecture and explicitly open research questions are listed separately.

The source anchor, verification receipts, and versioned release have separate immutable records. The publication workflow verifies every local source and public interface before releasing the edition.

## Corrections to the 1.0.1 release texts

[PAPER-IV-1.0.1-ERRATA.md](PAPER-IV-1.0.1-ERRATA.md) (December 19, 2026) records three corrections that leave the frozen edition unchanged: the openai/math attribution of four adapted modules, two `BinaryBookPadded` declarations missing from the coverage row of Proposition 3.2, and port records cited but not shipped. No statement, proof or verification result changes.

Fe de erratas del 19 de diciembre de 2026: atribución a openai/math de cuatro módulos, dos declaraciones de `BinaryBookPadded` en la fila de la Proposición 3.2 y registros de portado citados y ausentes. La edición publicada no se modifica.

## Preprint 1.0.2 (published December 19, 2026)

Preprint 1.0.2 incorporates these three corrections and nothing else: the openai/math notice at the top of the four adapted modules, the two `BinaryBookPadded` declarations in the row of Proposition 3.2, and the vendor-licenses README pointing to the file headers and `NOTICE.md`. No statement, proof, equation or Lean declaration changes; the manuscripts and formal companions are byte-identical to 1.0.1. It was published on December 19, 2026: [release `paper-iv-v1.0.2`](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.2) (merge commit `e180108965e4ea78e1346083568c1ca5a0046104`, source anchor `64a6fdd22ad04ea72f83e66777cf6f17bf20c789`), DOI [10.5281/zenodo.25412164](https://doi.org/10.5281/zenodo.25412164), concept DOI [10.5281/zenodo.25058092](https://doi.org/10.5281/zenodo.25058092). [Publication record](../paper-iv-v1.0.2/README.md).

Preprint 1.0.2, publicada el 19 de diciembre de 2026 (DOI 10.5281/zenodo.25412164), incorpora solo estas tres correcciones; no cambia ningún enunciado, demostración ni declaración Lean, y los manuscritos y companions son idénticos a los de 1.0.1.

## Historical Preprint 1.0

Preprint 1.0 (`paper-iv-v1.0`) was released with a partial Lean companion. Its compilation, axiom audit, certificates, and integrity checks passed for the included source, but did not establish complete coverage of the manuscript. The December 10 correction recorded that discrepancy with the author's complete-formalization requirement.

The old tag, release assets, and distribution hashes remain unchanged. The new edition supplies the recursive block extraction, locality, signed rational optimization, polynomial binary-machine implementation, full capacity criterion, powered curves, and graph-level reductions, together with the remaining auxiliary claims. The 1.0.1 denominator improvement is checked on the actual execution trace and optimizer output.

## Español

La edición 1.0.1 cierra la formalización sobre grafos y expone las 625 interfaces seleccionadas del manuscrito. La compilación comprende las 1.136 fuentes locales. El censo del kernel, los clientes públicos y la revisión semántica tienen evidencia separada y verificable.

La edición se publicó el 12 de diciembre de 2026 después de la reproducción limpia de todas las verificaciones en CI. El DOI `10.5281/zenodo.25058093` está activo. El [recibo de publicación](../paper-iv-v1.0.1/README.md) identifica el commit oficial, los resultados y los hashes públicos. Se conserva íntegro el registro histórico de 1.0, cuyo companion era parcial. La corrección del 10 de diciembre no se borra ni se atribuye retroactivamente a esa versión el cierre de 1.0.1.

## Historical records

- [Preprint 1.0 release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0).
- [Original coverage-correction notice](https://github.com/jtraverso/lovasz-theta/blob/7ae469a93a9990c6697fcb7516320654beb049ec/preprints/PAPER-IV-FORMAL-STATUS.md).
- [Publication requirements](../PUBLICATION_POLICY.md).
