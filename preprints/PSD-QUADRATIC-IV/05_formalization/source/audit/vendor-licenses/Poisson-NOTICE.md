# Attribution and provenance

**Author:** Juan Pablo Traverso Gianini, independent researcher, Santiago, Chile; ORCID [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096).

The proof development in `formalization/` was transferred byte for byte from the author's earlier private mathematical freeze `jtraverso/combinatorics-graph-theory-papers`, commit `a512910d0000c897b6af4855c35fc70b36df6826`, except that its original relative root is now `formalization/`. The 150 source and verification blobs were checked for identical Git hashes at import.

Hermite–Lindemann is not assumed as an external axiom. The local adaptation of Mathlib's `Lindemann/AlgebraicPart` and `Lindemann/Basic` comes from [Mathlib PR #28013, upstream commit 5c8ad5696097](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c). Yuyang Zhao and Mathlib contributors retain attribution under Apache 2.0.

The author's formalizations of [Baranyai's theorem](https://github.com/jtraverso/baranyai-theorem) and [Edmonds' matching polytope](https://github.com/jtraverso/edmonds-matching-polytope) are mathematically related, but are not imported proof dependencies. Certo-Math 0.40.0 verifies additional rational certificates.

ChatGPT/Codex (OpenAI) assisted with developing and checking arguments, the Lean formalization, and preparing the manuscript. Claude Opus 5.5 (Anthropic) assisted with mathematical and editorial review, including numerical claims. **The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.**

The new CI execution and its results must be distinguished from the historical Lean, NanoDa and con-ron records, which were not independently re-run merely by importing the frozen source.
