# Paper IV · Preprint 1.0.2 — publication record

**Published and verified on December 19, 2026.**

- [Official GitHub release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.2).
- [Version DOI: 10.5281/zenodo.25412164](https://doi.org/10.5281/zenodo.25412164) · [Concept DOI (all versions): 10.5281/zenodo.25058092](https://doi.org/10.5281/zenodo.25058092).
- [Zenodo record](https://zenodo.org/records/25412164).
- [English manuscript](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.2/paper-iv-preprint-1.0.1-en.pdf) · [Spanish manuscript](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.2/paper-iv-preprint-1.0.1-es.pdf) (unchanged from 1.0.1).

## Scope

Preprint 1.0.2 is a formal-package edition. It adds the openai/math authorship and Apache 2.0 notice to the four adapted Lean modules `BinaryOddMincut`, `BinaryTerminalMincut`, `BinaryRecursiveEval` and `BinaryRecursiveInvariant`, cites the two `BinaryBookPadded` declarations in the coverage row of Proposition 3.2, and updates `NOTICE.md`, the vendor-licenses README and the edition metadata. No mathematical statement, proof or Lean declaration changed. The manuscripts and formal companions are byte-identical to Preprint 1.0.1, so their file names and headers still read 1.0.1. The corrections are listed in the [1.0.1 errata](../paper-iv/PAPER-IV-1.0.1-ERRATA.md) and in the package `RELEASE_NOTES.md`.

## Frozen identity

The tag `paper-iv-v1.0.2` points to merge commit `e180108965e4ea78e1346083568c1ca5a0046104`; the package tree `preprints/PAPER_IV` is `892f5f01fdf7f06af18bec9b2c1bc38a6e42d4c3`. The Lean source anchor of the edition is `64a6fdd22ad04ea72f83e66777cf6f17bf20c789`.

## Verification

- [Lean run 50474332192](https://github.com/jtraverso/lovasz-theta/actions/runs/50474332192): all 1,136 local modules compiled from source; 625 public manuscript interfaces (541 theorems, 84 definitions); only `propext`, `Classical.choice` and `Quot.sound`. 1,132 compiled objects are byte-identical to 1.0.1; the four modules with new headers differ only in source positions, with identical declarations.
- [Edition preflight 50477313440](https://github.com/jtraverso/lovasz-theta/actions/runs/50477313440) at the release tree: archives rebuilt from the transport parts on Linux, `verify_package.py`, asset staging, full Lean rebuild, post-rebuild package recheck and a clean `git diff`.
- The [GitHub receipt](GITHUB-PUBLICATION-RECEIPT.json) records the eight release assets; every downloaded asset matched `SHA256SUMS`.
- The [Zenodo receipt](ZENODO-PUBLICATION-RECEIPT.json) records the 15 deposited files with their MD5 and SHA-256. The full distribution is split into five parts with the [reassembly helper](zenodo-transport/README-DISTRIBUTION.md); the reconstructed ZIP is byte-identical to the release ZIP.

The release assets were staged on Windows with the official `prepare-paper-iv-assets.py`, after rebuilding each ZIP from its Git transport parts and checking every part and whole-archive hash against `archive-parts/manifest.json` (the Linux-only materializer was replaced by that equivalent check).

## Español

**Paper IV 1.0.2 está publicado en GitHub y Zenodo.** Es una edición del paquete formal: añade el aviso de autoría y licencia de openai/math a los cuatro módulos Lean adaptados, cita las dos declaraciones de `BinaryBookPadded` en la fila de la Proposición 3.2 y actualiza `NOTICE.md`, el README de licencias y los metadatos. No cambia ningún enunciado, demostración ni declaración Lean; los manuscritos y companions son idénticos byte a byte a los de 1.0.1. El DOI de concepto 10.5281/zenodo.25058092 apunta siempre a la última versión; el DOI de esta versión es 10.5281/zenodo.25412164.
