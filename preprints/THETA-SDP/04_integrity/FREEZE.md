# Paper I · Formal source and edition freeze / Congelación formal y editorial

Juan Pablo Traverso Gianini. Preprint **1.0.1**, 2026-12-08. DOI **10.5281/zenodo.24973117**.

## Formal source / Código formal

| Item | Value |
|---|---|
| Original verification commit | [33586aeee4a7133917566e8211d2c3f6302a6051](https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051) |
| Full Git tree of that commit | 83d5c80118e7f6c56c73f802c1a8cf4834666f5f |
| Lean / mathlib | 4.36.0 / fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |
| Full build and axiom output | [Run 48111519891](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891) · [Exact transcript](axiom-audit-153.txt) |
| Kernel audit | 153 distinct declarations, each with exactly `[propext, Classical.choice, Quot.sound]`; zero uses of `sorryAx` in the reported dependencies |
| Frozen source ZIP | [43 files](../05_formalization/theta-sdp-lean-33586ae.zip), including 39 Lean sources |
| Source ZIP SHA-256 | 72a86c8d3ad78defcd802efaa69322fea56038395ede90e45ba35230a18e9605 |
| Transcript SHA-256 | dd2bea1d0d07c77d0a1c811eb429c0c86b124e3f521b980042264f6e6a4959b9 |

The verification run built the frozen Lean development. The 1.0.1 release rechecks the Git blob hashes of the source files, the dependency pins, all 153 query names, and the printed axiom sets. Its four PDFs were newly compiled. The full formal scope appears in the companions. Las nueve transcripciones previas se conservan en [history/](history/).

## Edition freeze / Congelación editorial

The predecessor is the [English 1.0 edition](https://github.com/jtraverso/lovasz-theta/tree/a2b0e9829f60a3977a6f81e5345c3687c117d8b6/preprints/THETA-SDP). The permanent 1.0.1 tag identifies the exact manuscript, companion, numerical suites, renderers, and audit records distributed together.

[SHA-256 of every distribution file except the manifest itself](manifest_sha256.txt) · [Release audit](../02_validation/AUDIT.md). The detached distribution ZIP digest is a release asset. Para verificar todos los archivos, ejecutar `python3 03_reproducibility/verify_release.py` desde la raíz del paquete extraído.
