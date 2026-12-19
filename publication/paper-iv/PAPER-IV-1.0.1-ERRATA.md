# Paper IV Preprint 1.0.1: corrections to the release texts

**Recorded December 19, 2026.** The published edition (tag `paper-iv-v1.0.1`, DOI [10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093)) is frozen and is not modified. These corrections concern attribution notices and one row of the coverage map. They do not change any mathematical statement, proof, Lean declaration, compiled object or verification result. They will be incorporated into the files of the next edition.

## 1. Attribution of modules adapted from openai/math

The release does not state that four of its modules are adapted from [openai/math](https://github.com/openai/math) (upstream authors: OpenAI; Apache License 2.0). The upstream files are distributed in the release itself under `05_formalization/source/lean/OAI/`.

| Release module | Adapted from (openai/math, `lean/OAI/Computability/MatchingCount/`) | Defect in 1.0.1 |
|---|---|---|
| `BinaryOddMincut.lean` | `OddMincut.lean` | No adaptation notice. The declarations `outside`, `outside_some`, `cheaper`, `cheaper_le_left`, `cheaper_le_right`, `cheaper_odd`, `recurse`, `recurse_correct` and `oddCut` follow the upstream file; `countedRecurse`, `countedRecurse_fst` and `countedRecurse_calls` are additions. |
| `BinaryTerminalMincut.lean` | `TerminalMincut.lean` | No adaptation notice. `pairCuts`, `terminalCut`, `mem_pairCuts`, `pairCuts_nonempty`, `terminalCut_mem` and `terminalCut_correct` follow the upstream file; `mincut`, `mincut_correct` and `pairCuts_length_le` are additions. |
| `BinaryRecursiveEval.lean` | `RecursiveEval.lean` | The module docstring states the adaptation, but the file lacks the upstream authorship and license notice. |
| `BinaryRecursiveInvariant.lean` | `RecursiveBounds.lean` | Same as above. |

The applicable notice for each of these files is: *Contains declarations and proofs adapted from openai/math (commit `d8a83e95f2784780115951f4e26343f0de305676`). Upstream authors: OpenAI. Released under the Apache License 2.0. Modifications: Copyright (c) 2026 Juan Pablo Traverso Gianini, released under the same license.* The Lean package [jtraverso/psd-block-allocation](https://github.com/jtraverso/psd-block-allocation) already carries these headers, and the port [jtraverso/openai-math-lean435](https://github.com/jtraverso/openai-math-lean435) records the upstream attribution.

## 2. Coverage map, Proposition 3.2

The row of `02_validation/MANUSCRIPT-COVERAGE.md` for Proposition 3.2 lists, as machine evidence, only the audit modules `BookPairMachineAudit`, `BookPairGraphMachineAudit` and `BookPairInputMachineAudit`, which are stated in the machine model of the BeyondBethe formalization (LeanPool). The same release also contains a proof in Mathlib's `Turing.TM2` model (through the `PolyComputes` programs of openai/math), already exported in its public API but missing from that row:

- `UnifiedPSD.BinaryBookPadded.run_computes`: the padded binary book oracle is computable in polynomial time (`PolyComputes`).
- `UnifiedPSD.BinaryBookPadded.run_realized`: on the binary encoding of rational $a,b,c$, its output is the record of one pair $i<j$ of the two-padded coordinates, realized by a supported correlation matrix that attains the maximum of the book objective.

The corrected row should cite both declarations next to the audit modules.

## 3. Port records cited but not shipped

`05_formalization/source/audit/vendor-licenses/README.md` says that the OAI compatibility edits and the copied or adapted proofs are identified in `oai-ellipsoid-geometry-ports.json`, `oai-flow-core-port.json`, `binary-cut-port.json` and `ALGORITHM-CONTINUATION.md`. None of these four files is included in the release. Section 1 above records the adaptations of the binary cut and recursion modules; the next edition should either ship those records or drop the reference.

---

## Español

**Registrado el 19 de diciembre de 2026.** La edición publicada (etiqueta `paper-iv-v1.0.1`, DOI 10.5281/zenodo.25058093) está congelada y no se modifica. Estas correcciones afectan a avisos de atribución y a una fila del mapa de cobertura. No cambian ningún enunciado, demostración, declaración Lean, objeto compilado ni resultado de verificación. Se incorporarán a los archivos de la próxima edición.

1. **Atribución a openai/math.** `BinaryOddMincut.lean` y `BinaryTerminalMincut.lean` adaptan `OddMincut.lean` y `TerminalMincut.lean` de openai/math sin indicarlo. `BinaryRecursiveEval.lean` y `BinaryRecursiveInvariant.lean` indican la adaptación en su docstring, pero no llevan el aviso de autoría y licencia de OpenAI (Apache 2.0). El aviso aplicable y el detalle de las declaraciones están en la tabla de arriba.
2. **Mapa de cobertura, Proposición 3.2.** La fila cita solo las auditorías en el modelo de máquina de BeyondBethe (LeanPool). Debe citar también `BinaryBookPadded.run_computes` y `BinaryBookPadded.run_realized`, que prueban el oráculo binario en el modelo `Turing.TM2` de Mathlib y ya están en la API pública del release.
3. **Registros de portado citados y ausentes.** `vendor-licenses/README.md` remite a `oai-ellipsoid-geometry-ports.json`, `oai-flow-core-port.json`, `binary-cut-port.json` y `ALGORITHM-CONTINUATION.md`, que no están en el release. La próxima edición debe incluirlos o retirar la referencia.
