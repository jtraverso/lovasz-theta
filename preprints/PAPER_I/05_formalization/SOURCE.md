# Paper I · Frozen Lean source

[Standalone Lean project](theta-sdp-lean-33586ae.zip) · [Per-file checksums and Git object IDs](lean-source-files.tsv) · [Axiom transcript](../04_integrity/axiom-audit-153.txt)

The archive contains the 39 Lean modules of `ThetaSDP`, the Lake project file and dependency manifest, the Lean toolchain pin, and the original license. Each of the 43 entries has the same Git blob ID as the corresponding path at commit `33586aeee4a7133917566e8211d2c3f6302a6051`. The full repository tree at that commit is `83d5c80118e7f6c56c73f802c1a8cf4834666f5f`. All 43 paths also match the manuscript-1.0 commit `a2b0e9829f60a3977a6f81e5345c3687c117d8b6`.

The [historical full build](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891) used Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each of the 153 declarations has printed dependency list `[propext, Classical.choice, Quot.sound]`. The local release integrity check reverified the frozen file bytes, the query names, and the printed lists.

## Reproduction

From the Paper I distribution root, `python3 03_reproducibility/verify_frozen_lean.py` checks archive membership, Git blob IDs, SHA-256 checksums, dependency pins, and all 153 query/output correspondences. It uses the Python standard library.

To compile the frozen sources, extract the archive into a fresh directory on a system with Elan and access to the mathlib cache. From the directory containing `lakefile.toml`, run:

~~~sh
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The archive SHA-256 is `72a86c8d3ad78defcd802efaa69322fea56038395ede90e45ba35230a18e9605`.
