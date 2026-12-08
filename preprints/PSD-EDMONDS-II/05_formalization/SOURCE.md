# Paper II · Frozen Lean source

The [source archive](psd-edmonds-lean-94dd85a.zip) contains the 24 project modules imported transitively by `MatchingPolytope.PSDAudit`, including the audit file itself. Seventeen are modules of Paper II. The other seven supply the existing proof of Edmonds’ matching polytope theorem and have the same Git blob IDs as at historical revision `6198b8314ac88a5638120fcf15d5b58c024caaab`. The archive also includes the original Lake project file, dependency lock, Lean toolchain pin, CI workflow, and Apache license. Each of the 29 files can be checked against the certified commit. [File-level SHA-256 checksums and Git blob IDs](lean-source-files.tsv) · [Historical Edmonds sources](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope)

The code used Lean `v4.35.0-rc3` and mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. Run `48160615956`, job `147811798249`, checked out commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`, compiled the audit prerequisites, and ran the 72 axiom queries. The final Lake summary reports 8,981 jobs. The 71 three-axiom lists contain `propext`, `Classical.choice`, and `Quot.sound`. The theorem `PSDEdmonds.twoLeafStar_noTriangle` uses `propext` and `Quot.sound`. Each declaration’s exact printed output is preserved. [Certified revision](https://github.com/jtraverso/edmonds-matching-polytope/tree/94dd85abf873f58861bb0ab5bd24a83079c7a149) · [Verification job](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956/job/147811798249) · [Transcript](../04_integrity/axiom-audit-72.txt) · [Run metadata](../04_integrity/lean-ci.json)

## Offline verification

From the distribution root, run the following command using Python 3.

~~~sh
python3 03_reproducibility/verify_frozen_lean.py
~~~

The script hashes the [Git commit object](../04_integrity/lean-git-commit.txt) and the [directory objects](../04_integrity/lean-git-trees.json) to verify membership of every archived file in the certified tree `8f8217c14cac1891788b83b8ff32757b77c405c5`. It also checks the source import closure, dependency pins, per-file checksums, and all 72 query/output correspondences. The SHA-256 digest of the source ZIP is `3ae0c8237f3b7115ed62e980f55915efc0725eede19daa9edffb3d5ef957bd0c`.

## Rebuilding the formalization

Unpack the source ZIP into an empty directory. With Elan installed, run these commands in the directory containing `lakefile.toml`. The initial dependency download requires access to the pinned repositories and the mathlib build cache.

~~~sh
lake exe cache get
lake build MatchingPolytope.PSDAdaptiveBound MatchingPolytope.PSDBlossomRank MatchingPolytope.PSDClassification MatchingPolytope.PSDStarClassification MatchingPolytope.PSDDegreeOne
lake env lean MatchingPolytope/PSDAudit.lean > fresh-axioms.txt
~~~

To compare the newly printed output with the archived log, run the verifier from the distribution root with `--observed /path/to/fresh-axioms.txt`.

## Reproducción en español

El archivo ZIP reúne los 24 módulos del proyecto que requiere la auditoría, las versiones exactas de sus dependencias y la configuración de compilación. La verificación sin conexión comprueba que los archivos provienen del commit certificado y que las 72 consultas coinciden con la salida archivada. Las órdenes de Lake anteriores reproducen la compilación y la consulta de axiomas. El companion explica la correspondencia entre las declaraciones formales y los enunciados del manuscrito. [Companion en español](companion-es.md) · [Companion in English](companion-en.md)
