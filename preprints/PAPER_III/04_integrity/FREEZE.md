# Paper III · Source and edition freeze

Juan Pablo Traverso Gianini · Preprint 1.0 · 2026-12-08  
DOI 10.5281/zenodo.24989840 · [GitHub release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)

| Object | Frozen identifier |
|---|---|
| Reviewed English draft 0.3, Git blob | `a460a141393fab88ebb777b634f328a0a049c5e9` |
| Lean project source commit | `93d1d95605082016ca1b760bdb6ece9fcac1351c` |
| Original triangle oracle source commit | `7b897eec1e51b933e173ce137ff1466dac0640d5` |
| TriangleScalar.lean SHA-256 | `20c7da5efb76e4b524a241a0c037f80d3bd628b2c023adcbc5287cbdc9fbc812` |
| PrismThreshold.lean SHA-256 | `dceb4ffcd8a0a695ea396773ce68804641e860c8e59c52a64a73ddfd3a14750a` |
| Lean and mathlib | 4.35.0-rc3 · `c55e6e786f49471c72fbddbec5415808896aec1e` |
| Series commit for both companion PDFs and their sources | `3574e999c33ea384a369e5a2f5d35ba01a1e25d1` |
| Official series parent of the companion commit | `273ad6d7de7a46296fc75aa7c0872fd520fcae2a` |
| Official series location | `jtraverso/lovasz-theta/preprints/PSD-QUADRATIC-III/` |

The [SHA-256 manifest](manifest_sha256.txt) lists every edition file except itself. The checksum alongside the distribution ZIP covers the container and the manifest. The [Lean source manifest](FROZEN-LEAN-SHA256.txt) pins both modules, the toolchain and the two Lake files. The [evidence record](formal-freeze.json) identifies the compiler, operands, dependency revisions, and checks for the frozen source. The [triangle transcript](axiom-audit-9.txt) gives nine axiom lists. The [prism transcript](axiom-audit-2.txt) gives two.

The [companion bundle](companion-source.bundle) contains both companion PDFs, their sources, and the five frozen Lean files. The two manuscript PDFs point to that Git revision in the series repository. The [edition audit](../02_validation/AUDIT.md) records the checks of the final documents.

El paquete incluye los dos complementos en [inglés](../05_formalization/companion-en.pdf) y [español](../05_formalization/companion-es.pdf). El bundle conserva en Git los mismos bytes que identifican los enlaces de los manuscritos.
