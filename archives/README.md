# Archives and complete editions / Archivos y ediciones completas

Use the versioned downloads below to obtain any of the four papers with its manuscript, bilingual companion, sources, audit, and integrity files.

Las descargas versionadas reúnen el manuscrito, el companion bilingüe, las fuentes, la auditoría y los archivos de integridad de cada edición.

| Paper | Version | Complete edition / Edición completa | Checksum | Official release / Release oficial | Source package / Paquete fuente |
|---|---|---|---|---|---|
| I | 1.0.1 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip) | [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-i-v1.0.1) | [Files / Archivos](../preprints/PAPER_I/) |
| II | 1.0 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-ii-v1.0/psd-edmonds-paper-ii-v1.0.zip) | [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-ii-v1.0/psd-edmonds-paper-ii-v1.0.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-ii-v1.0) | [Files / Archivos](../preprints/PAPER_II/) |
| III | 1.0 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iii-v1.0/psd-quadratic-paper-iii-v1.0.zip) | [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iii-v1.0/psd-quadratic-paper-iii-v1.0.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0) | [Files / Archivos](../preprints/PAPER_III/) |
| IV | 1.0.2 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.2/psd-quadratic-paper-iv-v1.0.2.zip) | [SHA-256](PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.2.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.2) | [Files / Archivos](../preprints/PAPER_IV/) |
| IV | 1.0.1 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0.1/psd-quadratic-paper-iv-v1.0.1.zip) | [SHA-256](PSD-QUADRATIC-IV/psd-quadratic-paper-iv-v1.0.1.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0.1) | [Files at tag / Archivos en el tag](https://github.com/jtraverso/lovasz-theta/tree/paper-iv-v1.0.1/preprints/PSD-QUADRATIC-IV) |
| IV (historical / histórico) | 1.0 | [ZIP](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0/psd-quadratic-paper-iv-v1.0.zip) | [SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-iv-v1.0/psd-quadratic-paper-iv-v1.0.zip.sha256) | [Release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0) | [Frozen files / Archivos congelados](https://github.com/jtraverso/lovasz-theta/tree/paper-iv-v1.0/preprints/PSD-QUADRATIC-IV/) |

The release assets are the common download entry point for all four editions. Copies of the Paper III and IV ZIP archives are also tracked in this directory because their publication workflows consume them. Papers I and II distribute the complete ZIP through their releases. All four source packages are available under [`preprints/`](../preprints/README.md).

Las releases ofrecen el mismo punto de descarga para las cuatro ediciones. Los ZIP de Papers III y IV también están almacenados en este directorio porque sus flujos de publicación los utilizan. Papers I y II distribuyen el ZIP completo mediante sus releases. Los cuatro paquetes fuente están disponibles en [`preprints/`](../preprints/README.md).

Exact release URLs and ZIP hashes are listed in the [publication index](../PUBLICATION_INDEX.json). / El [índice de publicación](../PUBLICATION_INDEX.json) registra las URL y los hashes exactos.

[Series index / Índice de la serie](../preprints/README.md) · [Repository / Repositorio](../README.md)

Paper IV archive bytes are also preserved in verified Git parts. [`manifest.json`](PSD-QUADRATIC-IV/archive-parts/manifest.json) lists the published 1.0.2 ZIPs and [`manifest-1.0.1.json`](PSD-QUADRATIC-IV/archive-parts/manifest-1.0.1.json) keeps the 1.0.1 record; the 1.0.1 parts remain in place. From the repository root, run `python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .` to reconstruct the ZIPs listed in `manifest.json`. The release downloads above are complete archives.

## Contents of this directory / Contenido de esta carpeta

| Path | Contents / Contenido |
|---|---|
| [`PSD-QUADRATIC-III/`](PSD-QUADRATIC-III/) | Paper III complete-edition ZIP and its SHA-256, consumed by the Paper III release workflow. / ZIP de la edición completa de Paper III y su SHA-256. |
| [`PSD-QUADRATIC-IV/`](PSD-QUADRATIC-IV/) | Paper IV 1.0 ZIP, 1.0.1 checksum, distribution records, transport validation and the 1.0.1 archive parts. / ZIP de Paper IV 1.0, checksum de 1.0.1, registros de distribución y partes del archivo 1.0.1. |

This directory was named `distributions/` until 13 December 2026. Its subdirectories keep their published names and every file keeps its bytes; the archive-parts manifest still records the old paths, which the materializer maps through [`publication/PATH_MIGRATION_2026-12-13.json`](../publication/PATH_MIGRATION_2026-12-13.json).

Hasta el 13 de diciembre de 2026 esta carpeta se llamaba `distributions/`. Sus subcarpetas conservan los nombres publicados y todos los archivos sus bytes; el manifiesto de partes registra las rutas antiguas, que el reconstructor traduce mediante la tabla de migración.
