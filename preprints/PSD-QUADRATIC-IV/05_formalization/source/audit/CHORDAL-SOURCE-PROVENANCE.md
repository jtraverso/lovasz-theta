# Dirac theorem supplier

The mathematical supplier is the author's own `Chordal.lean`, distributed by
`LeanPool/lean-pool`, pinned at commit
`edbe5bd56f476cc2965564676b66199f281ab714`.

- Path: `LeanPool/Erdos81PaperIIContrib/Chordal.lean`.
- Git blob: `80f6db0f312f52caa801b80dc86306782c65937e`.
- Author and copyright: Juan Pablo Traverso Gianini, 2026.
- License: Apache-2.0. The complete upstream LICENSE and NOTICE are retained
  beside the unchanged supplier in `audit/chordal-supplier` (also cached in `runtime/chordal-source`).
- Adapted module: `lean/ChordalDirac.lean`.
- Adaptation: removed the `module` declaration and `public`/`expose` interface
  modifiers so the declarations use this project's ordinary Lean interface.
  No definition, statement, or proof was changed.
- Dependencies: Mathlib only, using this closure project's pinned Mathlib.
- Validation: strict compilation with `-DwarningAsError=true` passed.

`SimpleGraph.IsChordal` means that every cycle of length at least four has
an edge joining two cycle vertices which is not a cycle edge. The supplier
proves induced heredity and Dirac's existence of a simplicial vertex. We do
not replace the usual chordal hypothesis by a supplied elimination ordering.

Discovery initially used the downstream copy in
`the-omega-institute/trureturing` at
`131bffa85f7409708215064b652bafc68b95fcdb`; the actual imported proof is the
shorter, self-contained LeanPool supplier named above.
