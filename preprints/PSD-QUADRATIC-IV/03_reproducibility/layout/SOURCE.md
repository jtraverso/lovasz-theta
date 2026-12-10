# Series layout provenance

The English template is the unchanged template from the published Paper III, commit dccdab705f88e41f621b47f4124913842c1272f1, path `preprints/PSD-QUADRATIC-III/03_reproducibility/layout/series_en.tex` in `jtraverso/lovasz-theta`.

The Spanish template is the corresponding published-series template retained with Paper II Preprint 1.0. Its structure, geometry, fonts, and heading rules match the English version; its Babel settings select Spanish without active shorthand characters.

The build script supplies the mathematical font, code-line break opportunities, figure sizing, and deterministic PDF identifiers outside these unchanged templates. Both manuscript languages use these same layout rules.

For the Spanish edition, the build script requests Babel's Spanish locale through `provide=*`, which avoids reliance on the legacy `spanish.ldf` file while retaining the same page geometry and fonts.
