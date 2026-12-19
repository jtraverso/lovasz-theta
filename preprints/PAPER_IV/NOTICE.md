# Attribution and source notices

Juan Pablo Traverso Gianini is the author of the bilingual manuscripts and formal companions. The mathematical statements and proofs agree across the two languages. Acknowledgments and the use-of-AI statement appear in the manuscripts.

The original text and figures are licensed under CC BY 4.0. Original code is licensed under Apache 2.0, as specified in LICENSE.md. Each supplied third-party file retains its own copyright and license notices. The formal source contains original Paper IV developments and supporting sources; a module or declaration count is not a claim of common authorship or a count of new results.

The portable source preserves its exact Lean and Mathlib dependency pins. Lean, Mathlib, LeanPool, and other dependencies retain their upstream licenses. Installed compilers, dependency caches, and local compiled objects are not redistributed. Source and compiled-object hashes are retained as verification evidence.

The source includes LeanPool support and the BeyondBethe formalization by Nima Anari, with its Apache 2.0 headers. The historical LeanPool license and NOTICE are preserved unchanged under `05_formalization/source/audit/vendor-licenses/`, together with the OAI, Poisson, and Paper II notices. The supplemental copies under `05_formalization/third-party/` were recovered from LeanPool commit `8f8cc46fdf762fa4321869ca57151730d2d49e58`; the license is identical and the supplemental NOTICE is newer. `02_validation/THIRD-PARTY-NOTICES.json` records both sets of hashes. The four modules `BinaryOddMincut.lean`, `BinaryTerminalMincut.lean`, `BinaryRecursiveEval.lean` and `BinaryRecursiveInvariant.lean` are adapted from [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`; upstream authors: OpenAI; Apache License 2.0) and carry its notice in their headers.

The chordal supplier attribution and license are preserved under `05_formalization/source/audit/chordal-supplier/`, with the source adaptation documented in `CHORDAL-SOURCE-PROVENANCE.md`. Other supporting sources retain their original file headers and dependency manifests.

The source freeze and the complete release package are identified separately in `04_integrity/PROVENANCE.json`. The prior 1.0 tag and distribution remain historical records; this edition supplies the completed graph-level formalization and the optimized denominator bounds.
