# Positive semidefinite completion and graph optimization

**Preprint series, Papers I–IV.** Paper I: Preprint 1.0.1 (8 December 2026); Papers II and III: Preprint 1.0 (8 December 2026); Paper IV: Preprint 1.0.2 (19 December 2026; formal-package attribution edition, manuscripts unchanged from 1.0.1). Author and maintainer: **Juan Pablo Traverso Gianini** ([ORCID](https://orcid.org/0009-0003-6068-4096)).

This repository contains the four-paper series on positive semidefinite completion and graph optimization. Each paper is a bilingual (English/Spanish) edition with its manuscript, formal companion, validation, reproduction instructions, integrity manifest and Lean sources.

Este repositorio reúne los cuatro artículos de la serie sobre completación semidefinida positiva y optimización en grafos. Cada artículo es una edición bilingüe (inglés/español) con su manuscrito, companion formal, validación, instrucciones de reproducción, manifiesto de integridad y fuentes Lean.

| Paper | English title | Título en español | Manuscripts / Manuscritos | Version |
|---|---|---|---|---|
| I | Robust positive semidefinite completion: compatible reserves and attained duality in Lean | Completación semidefinida positiva robusta: reservas compatibles y dualidad con óptimo alcanzado en Lean | [EN](preprints/PAPER_I/01_manuscript/paper-i-en.pdf) · [ES](preprints/PAPER_I/01_manuscript/paper-i-es.pdf) | 1.0.1 |
| II | Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization | Conos semidefinidos positivos dispersos y politopos de emparejamientos: optimización cuadrática exacta | [EN](preprints/PAPER_II/01_manuscript/paper-ii-en.pdf) · [ES](preprints/PAPER_II/01_manuscript/paper-ii-es.pdf) | 1.0 |
| III | Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity | Imágenes por potencias de conos semidefinidos positivos dispersos: convexidad, descomposición en bloques y complejidad computacional | [EN](preprints/PAPER_III/01_manuscript/paper-iii-en.pdf) · [ES](preprints/PAPER_III/01_manuscript/paper-iii-es.pdf) | 1.0 |
| IV | Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws | Asignación por bloques para imágenes semidefinidas dispersas: optimización racional y leyes de matchings de Poisson | [EN](preprints/PAPER_IV/01_manuscript/paper-iv-preprint-1.0.1-en.pdf) · [ES](preprints/PAPER_IV/01_manuscript/paper-iv-preprint-1.0.1-es.pdf) | 1.0.2 |

[Series index, formal companions and audits / Índice de la serie, companions y auditorías](preprints/README.md) · [Complete editions and checksums / Ediciones completas y hashes](archives/README.md) · [Publication index](PUBLICATION_INDEX.json) · [Repository structure](REPOSITORY_STRUCTURE.md) · [Citations / Citas](CITATION.md)

Run `python3 scripts/verify_series.py` to run each paper's own frozen verifier in place and check that every package tree equals its release tag, and `python3 scripts/verify_repository.py` to check the repository manifest, the path migration and the publication index. Paper IV first needs `python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .` and `pandoc`. These checks do not invoke Lean; each paper's `03_reproducibility/` describes the Lean rebuild with its pinned toolchain.

Ejecuta `python3 scripts/verify_series.py` para correr en su sitio el verificador congelado de cada artículo y comprobar que cada paquete coincide con el árbol de su tag, y `python3 scripts/verify_repository.py` para comprobar el manifiesto del repositorio, la migración de rutas y el índice de publicación. Estas comprobaciones no invocan Lean; la carpeta `03_reproducibility/` de cada artículo describe la recompilación con su toolchain fijado.

| Zenodo record | DOI | Status / Estado | Additional access / Acceso adicional |
|---|---|---|---|
| Paper I, robust PSD completion | [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117) | **Active**; published 13 December 2026 / **Activo** | [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean) |
| Paper II, matching polytopes | [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172) | **Active**; published 13 December 2026 / **Activo** | [alphaXiv](https://www.alphaxiv.org/abs/2612.sparse-psd-cones-matching-polytopes) |
| Paper III, powered images | [10.5281/zenodo.24989840](https://doi.org/10.5281/zenodo.24989840) | **Active**; published 13 December 2026 / **Activo** | — |
| Paper IV, block allocation | [10.5281/zenodo.25058092](https://doi.org/10.5281/zenodo.25058092) (all versions); 1.0.2: [10.5281/zenodo.25412164](https://doi.org/10.5281/zenodo.25412164); 1.0.1: [10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) | **Active**; 1.0.2 published 19 December 2026 / **Activo** | [1.0.2 record](publication/paper-iv-v1.0.2/README.md) · [1.0.1 receipt / Recibo](publication/paper-iv-v1.0.1/README.md) |

## Palomar registry / Registro Palomar

The Lean formalizations of Papers I–IV are registered in [Palomar](https://palomar-registry.org), a registry of Lean-verified results that rebuilds the sources, checks the stated theorems against a Mathlib-only challenge file and replays the proofs in independent kernels. The registered Lean projects live outside the paper packages.

| Work | Palomar | Lean source |
|---|---|---|
| Paper I | **Registered** as [PALOMAR-2026-12-10-000054](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000054&version=1) (version 1) | [jtraverso/lovasz-theta @ 54f32df](https://github.com/jtraverso/lovasz-theta/tree/54f32df8929f24c850c5f6b92bad048e86b07b05/palomar/paper-i-1.0), project `palomar/paper-i-1.0` (branch `palomar/paper-i`) |
| Paper II | **Registered** as [PALOMAR-2026-12-10-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000051&version=1) (version 1) | [jtraverso/lovasz-theta @ 004c8b8](https://github.com/jtraverso/lovasz-theta/tree/004c8b8d43a70e8b0f8d710a47a144626b53b986/palomar/paper-ii-1.0), project `palomar/paper-ii-1.0` (branch `palomar/paper-ii`) |
| Paper III | **Registered** as [PALOMAR-2026-12-13-000018](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000018&version=1) (version 1) | [jtraverso/psd-powered-images @ a4b5512](https://github.com/jtraverso/psd-powered-images/tree/a4b5512f4b55731ec05b8b7f3dda31c9183bbffe) |
| Paper IV | **Registered** as [PALOMAR-2026-12-19-000289](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000289&version=1) (version 1) | [jtraverso/psd-block-allocation @ 7218a0c](https://github.com/jtraverso/psd-block-allocation/tree/7218a0c6cee61b4b67bac2534e3c2e27a2aede51) |

*En español:* las formalizaciones en Lean de los Artículos I a IV están registradas en Palomar (Artículo I: PALOMAR-2026-12-10-000054; Artículo II: PALOMAR-2026-12-10-000051; Artículo III: PALOMAR-2026-12-13-000018; Artículo IV: PALOMAR-2026-12-19-000289).

**Related formalization / Formalización relacionada.** The Lean formalization of Lovász's bound on the Shannon capacity (Θ(C₅) = √5), formerly at the root of this repository, is now [jtraverso/lovasz-shannon-capacity](https://github.com/jtraverso/lovasz-shannon-capacity), registered as [PALOMAR-2026-10-21-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1). / La formalización de la cota de Lovász para la capacidad de Shannon, antes en la raíz de este repositorio, está ahora en ese repositorio.

**Note on the registered commits of Papers I and II / Nota sobre los commits registrados de los Artículos I y II.** The commits registered for Paper I (`54f32df`) and Paper II (`004c8b8`) still carry, at their root, that earlier Shannon-capacity package with its own `Challenge.lean`, `comparator.json` (`ShannonCapacity.*`) and `formalization.yaml`. Those root files are not part of the Paper I and II entries: Palomar registered the subprojects [`palomar/paper-i-1.0`](https://github.com/jtraverso/lovasz-theta/tree/54f32df8929f24c850c5f6b92bad048e86b07b05/palomar/paper-i-1.0) (comparator `RobustPSDCompletion.*`) and [`palomar/paper-ii-1.0`](https://github.com/jtraverso/lovasz-theta/tree/004c8b8d43a70e8b0f8d710a47a144626b53b986/palomar/paper-ii-1.0) (comparator `SparsePSDMatching.*`), as recorded in the `project_path` of each entry. / Los commits registrados del Artículo I (`54f32df`) y del Artículo II (`004c8b8`) conservan en su raíz ese paquete anterior de capacidad de Shannon, con su propio `Challenge.lean`, `comparator.json` (`ShannonCapacity.*`) y `formalization.yaml`. Esos archivos no forman parte de las entradas de los Artículos I y II: Palomar registró los subproyectos `palomar/paper-i-1.0` y `palomar/paper-ii-1.0`, como indica el `project_path` de cada entrada.

## Editions and notes / Ediciones y notas

**Paper IV 1.0.1** supplies the complete graph-level formalization: 1,136 local Lean modules compiled from source, 625 public manuscript interfaces, and only the axioms `propext`, `Classical.choice` and `Quot.sound`. [Audit](preprints/PAPER_IV/02_validation/AUDIT.md) · [Public manuscript API](preprints/PAPER_IV/05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md) · [Edition history](publication/paper-iv/PAPER-IV-FORMAL-STATUS.md) · [Publication record](publication/paper-iv-v1.0.1/README.md). The historical Preprint 1.0 (`paper-iv-v1.0`) had a partial Lean companion; its tag and assets are unchanged.

**Paper IV 1.0.1** cierra la formalización sobre grafos: 1.136 módulos Lean locales compilados desde la fuente, 625 interfaces públicas del manuscrito y solo los axiomas `propext`, `Classical.choice` y `Quot.sound`. La edición histórica 1.0 tenía un companion Lean parcial; su tag y sus archivos se conservan.

Every release is frozen: the files inside `preprints/PAPER_*` are byte-identical to their release tags (`paper-i-v1.0.1`, `paper-ii-v1.0`, `paper-iii-v1.0`, `paper-iv-v1.0.2`). On 13 December 2026 the packages moved from `THETA-SDP`, `PSD-EDMONDS-II`, `PSD-QUADRATIC-III` and `PSD-QUADRATIC-IV` to `PAPER_I`–`PAPER_IV`; the [path migration table](publication/PATH_MIGRATION_2026-12-13.json) maps every old path, and links inside the frozen editions that use the old paths are served by stubs at the old locations. The [publication requirements](publication/PUBLICATION_POLICY.md) apply to every edition.

Cada edición está congelada: los archivos de `preprints/PAPER_*` son idénticos byte a byte a sus tags. El 13 de diciembre de 2026 los paquetes pasaron de `THETA-SDP`, `PSD-EDMONDS-II`, `PSD-QUADRATIC-III` y `PSD-QUADRATIC-IV` a `PAPER_I`–`PAPER_IV`; la tabla de migración registra todas las rutas anteriores.

## Citation and licenses / Cita y licencias

[Suggested citations and BibTeX](CITATION.md) · [Citation metadata](CITATION.cff) · [Licenses](LICENSE.md).

The manuscripts, translations, formal companions and original figures are available under [CC BY 4.0](LICENSE.md). The author's original Lean and Python code is licensed under Apache-2.0; third-party Lean sources retain their upstream licenses. Each paper package carries its own `LICENSE.md` and `NOTICE.md`.

Los manuscritos, traducciones, companions formales y figuras originales se distribuyen bajo CC BY 4.0. El código original en Lean y Python del autor se distribuye bajo Apache-2.0; las fuentes de terceros conservan sus licencias.
