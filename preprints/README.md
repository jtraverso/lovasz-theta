# Papers I–IV · Series index / Índice de la serie


The four editions are available together in this directory. All use the same five-part layout and provide English and Spanish manuscripts and formal companions.

Las cuatro ediciones se encuentran juntas en este directorio. Todas comparten la misma estructura de cinco carpetas e incluyen manuscrito y companion formal en inglés y español.

| Paper | Title / Título | Version | Official release / Release oficial |
|---|---|---|---|
| I | [Robust positive semidefinite completion: compatible reserves and attained duality in Lean](THETA-SDP/) | 1.0.1 | [`paper-i-v1.0.1`](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-i-v1.0.1) |
| II | [Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization](PSD-EDMONDS-II/) | 1.0 | [`paper-ii-v1.0`](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-ii-v1.0) |
| III | [Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity](PSD-QUADRATIC-III/) | 1.0 | [`paper-iii-v1.0`](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0) |
| IV | [Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws](PSD-QUADRATIC-IV/) | 1.0.1 | [`paper-iv-v1.0.1`](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.1) |

## Read and reproduce / Lectura y reproducción

| Paper | Manuscript EN | Manuscrito ES | Formal companion | Verification / Verificación | Complete edition / Edición completa |
|---|---|---|---|---|---|
| I | [PDF](THETA-SDP/01_manuscript/paper-i-en.pdf) · [MD](THETA-SDP/01_manuscript/paper-i-en.md) | [PDF](THETA-SDP/01_manuscript/paper-i-es.pdf) · [MD](THETA-SDP/01_manuscript/paper-i-es.md) | [EN](THETA-SDP/05_formalization/companion-en.pdf) · [ES](THETA-SDP/05_formalization/companion-es.pdf) | [Audit](THETA-SDP/02_validation/AUDIT.md) · [Reproduce](THETA-SDP/03_reproducibility/) | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip) · [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip.sha256) |
| II | [PDF](PSD-EDMONDS-II/01_manuscript/paper-ii-en.pdf) · [MD](PSD-EDMONDS-II/01_manuscript/paper-ii-en.md) | [PDF](PSD-EDMONDS-II/01_manuscript/paper-ii-es.pdf) · [MD](PSD-EDMONDS-II/01_manuscript/paper-ii-es.md) | [EN](PSD-EDMONDS-II/05_formalization/companion-en.pdf) · [ES](PSD-EDMONDS-II/05_formalization/companion-es.pdf) | [Audit](PSD-EDMONDS-II/02_validation/AUDIT.md) · [Reproduce](PSD-EDMONDS-II/03_reproducibility/) | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-ii-v1.0/psd-edmonds-paper-ii-v1.0.zip) · [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-ii-v1.0/psd-edmonds-paper-ii-v1.0.zip.sha256) |
| III | [PDF](PSD-QUADRATIC-III/01_manuscript/paper-iii-en.pdf) · [MD](PSD-QUADRATIC-III/01_manuscript/paper-iii-en.md) | [PDF](PSD-QUADRATIC-III/01_manuscript/paper-iii-es.pdf) · [MD](PSD-QUADRATIC-III/01_manuscript/paper-iii-es.md) | [EN](PSD-QUADRATIC-III/05_formalization/companion-en.pdf) · [ES](PSD-QUADRATIC-III/05_formalization/companion-es.pdf) | [Audit](PSD-QUADRATIC-III/02_validation/AUDIT.md) · [Reproduce](PSD-QUADRATIC-III/03_reproducibility/) | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iii-v1.0/psd-quadratic-paper-iii-v1.0.zip) · [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iii-v1.0/psd-quadratic-paper-iii-v1.0.zip.sha256) |
| IV | [PDF](PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-en.pdf) · [MD](PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-en.md) | [PDF](PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-es.pdf) · [MD](PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-es.md) | [EN](PSD-QUADRATIC-IV/05_formalization/companion-en.pdf) · [ES](PSD-QUADRATIC-IV/05_formalization/companion-es.pdf) | [Audit](PSD-QUADRATIC-IV/02_validation/AUDIT.md) · [Reproduce](PSD-QUADRATIC-IV/03_reproducibility/) | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.1/psd-quadratic-paper-iv-v1.0.1.zip) · [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.1/psd-quadratic-paper-iv-v1.0.1.zip.sha256) |

The manuscript folders also contain TeX sources. Companion Markdown and TeX sources are in each package's `05_formalization/` directory. The companions document each edition's formal correspondence and verification evidence.

Las carpetas de manuscritos incluyen también las fuentes TeX. Las fuentes Markdown y TeX del companion están en `05_formalization/`. Los companions documentan la correspondencia formal y las evidencias de verificación de cada edición.

## Common package layout / Estructura común

| Directory / Carpeta | Purpose / Contenido |
|---|---|
| `01_manuscript/` | Bilingual mathematical manuscript and publication sources. / Manuscrito matemático bilingüe y fuentes de publicación. |
| `02_validation/` | Audits and validation evidence. / Auditorías y evidencias de validación. |
| `03_reproducibility/` | Reproduction instructions and verification scripts. / Instrucciones de reproducción y verificadores. |
| `04_integrity/` | File manifests and cryptographic hashes. / Manifiestos de archivos y hashes. |
| `05_formalization/` | Formal companion, frozen Lean sources or source archive, and provenance. / Companion formal, fuentes Lean congeladas o su archivo, y procedencia. |

The published package identifiers are `THETA-SDP` (I), `PSD-EDMONDS-II` (II), `PSD-QUADRATIC-III` (III), and `PSD-QUADRATIC-IV` (IV). These stable paths preserve existing citations, integrity checks, and release workflows. The original Lovász–Shannon project remains at the repository root; each paper's formalization is documented within its own package.

Los identificadores publicados son `THETA-SDP` (I), `PSD-EDMONDS-II` (II), `PSD-QUADRATIC-III` (III) y `PSD-QUADRATIC-IV` (IV). Se conservan estas rutas para mantener las citas, las verificaciones de integridad y los flujos de publicación. El proyecto original Lovász–Shannon permanece en la raíz; la formalización de cada artículo se documenta dentro de su propio paquete.

## Publication identifiers / Identificadores

| Paper | DOI identifier / Identificador DOI | Additional access / Acceso adicional |
|---|---|---|
| I | `10.5281/zenodo.24973117` | [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean) |
| II | `10.5281/zenodo.24988172` | [alphaXiv](https://www.alphaxiv.org/abs/2612.sparse-psd-cones-matching-polytopes) |
| III | `10.5281/zenodo.24989840` | — |
| IV | [10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) | [Publication receipt / Recibo](../publication/paper-iv-v1.0.1/README.md) |

## Editions and maintenance / Ediciones y mantenimiento

The package directories identify their versioned editions. Paper IV 1.0.1 includes the complete graph-level formalization, public manuscript API, and verification evidence. This index records the current state of the series; historical statements inside an edition describe that edition's publication date. Exact tags, commits, package tree hashes, document paths, and release ZIP checksums are recorded in [catalog.json](catalog.json).

For a future edition, retain the five-part layout, update the catalogue and common navigation, and verify every linked document and release asset before publication. Editing a published package requires a new edition and refreshed integrity evidence.

Las carpetas identifican las ediciones versionadas. Paper IV 1.0.1 incluye la formalización completa sobre grafos, la API pública del manuscrito y sus evidencias de verificación. Este índice refleja el estado actual de la serie; las observaciones históricas dentro de una edición corresponden a su fecha de publicación. [catalog.json](catalog.json) registra tags, commits, hashes de los paquetes, rutas de documentos y hashes de los ZIP.

Las futuras ediciones deben conservar esta estructura, actualizar el catálogo y los índices comunes, y verificar los documentos y las descargas enlazadas antes de publicar. Un cambio dentro de un paquete publicado requiere una nueva edición y la actualización de sus evidencias de integridad.

[Repository / Repositorio](../README.md) · [Distribution index / Índice de descargas](../distributions/README.md)
