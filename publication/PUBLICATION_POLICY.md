# Publication requirements

The author requires complete Lean formalization of every mathematical claim presented as proved in each paper. This requirement applies to future publication and to the completion of Paper IV.

A release decision requires all of the following:

1. **Statement inventory.** Every main theorem, theorem, lemma, proposition, corollary, proved example, and claimed algorithmic guarantee has an explicit entry. Clearly labeled conjectures and open questions are recorded separately.
2. **Semantic correspondence.** Each proved claim maps to checked Lean declarations with the stated hypotheses, quantifiers, boundary cases, and conclusion. A scalar certificate does not substitute for an unproved graph reduction. A supplied decomposition does not substitute for proving that decomposition exists.
3. **Complete dependencies.** All necessary adapters and imported mathematical results have checked proofs. No `sorry`, `admit`, `sorryAx`, extra mathematical axioms, or hypotheses equivalent to the intended conclusion.
4. **Reproduction.** Compile every project module from source against pinned Lean and Mathlib revisions. Preserve commands, logs, compiler identity, and source hashes.
5. **Axiom closure.** Audit every declaration in the inventory. Only Lean's standard logical axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted.
6. **Independent scope review.** Review statement correspondence separately from successful compilation. All inventory entries for proved claims must be complete before the formal publication gate passes.
7. **Publication consistency.** Manuscripts, companions, source archive, release notes, metadata, and integrity manifests must describe the same verified snapshot.

Declaration counts and a source freeze measure inventory and reproducibility. They do not establish manuscript coverage. Build status, axiom status, coverage status, and release readiness must be reported separately.

## Requisito del autor

Todos los artículos deben tener formalización Lean completa de sus afirmaciones matemáticas demostradas. La cobertura se revisa enunciado por enunciado, además de compilar y auditar los axiomas. Un freeze parcial no constituye un cierre formal completo. Paper IV requiere completar esa cobertura antes de una release que satisfaga este estándar.
