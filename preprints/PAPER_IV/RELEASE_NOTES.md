# Paper IV — Preprint 1.0.2

Edition date: December 19, 2026. DOI: 10.5281/zenodo.25058092 (all versions); this version: 10.5281/zenodo.25412164. Previous public edition: Preprint 1.0.1 (DOI 10.5281/zenodo.25058093).

This edition incorporates the corrections recorded on December 19, 2026 in `publication/paper-iv/PAPER-IV-1.0.1-ERRATA.md` of the series repository. They concern attribution notices and one row of the coverage map. No mathematical statement, proof, equation, numbering or Lean declaration changes.

## Changelog

1. **Attribution of modules adapted from openai/math.** `BinaryOddMincut.lean`, `BinaryTerminalMincut.lean`, `BinaryRecursiveEval.lean` and `BinaryRecursiveInvariant.lean` now begin with a comment naming the upstream file in [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`), its authors (OpenAI), its license (Apache 2.0) and the modifications. No other line of these files changes. The four modules were recompiled with the pinned Lean 4.35.0-rc3 toolchain and dependencies; their source, object and receipt hashes are updated in the provenance records.
2. **Recompilation evidence.** The compiled objects of the four modules change only because source positions move. The 1.0.2 header receipt compares the declaration names, kinds, types and values of the old and new objects and records that they are identical.
3. **Port records.** `05_formalization/source/audit/vendor-licenses/README.md` cited four port records that were not shipped (`oai-ellipsoid-geometry-ports.json`, `oai-flow-core-port.json`, `binary-cut-port.json`, `ALGORITHM-CONTINUATION.md`). The sentence now points to the file headers and to `NOTICE.md`.
4. **Notice.** `NOTICE.md` names the four modules adapted from openai/math and states that they carry the upstream notice.
5. **Coverage map, Proposition 3.2.** The row listed as machine evidence only the audit modules `BookPairMachineAudit`, `BookPairGraphMachineAudit` and `BookPairInputMachineAudit`, stated in the machine model of the BeyondBethe formalization (LeanPool). It now also cites `UnifiedPSD.BinaryBookPadded.run_computes` and `UnifiedPSD.BinaryBookPadded.run_realized`, which prove the padded binary book oracle in Mathlib's `Turing.TM2` model through the `PolyComputes` programs of openai/math. Both declarations were already compiled and in the public API of Preprint 1.0.1; the row was incomplete, not the formalization.
6. **Manuscripts.** Edition header (Preprint 1.0.2, December 19, 2026), concept DOI 10.5281/zenodo.25058092 (all versions) with the version DOI 10.5281/zenodo.25412164, repository link to the tag `paper-iv-v1.0.2` and the path `preprints/PAPER_IV`. Only the header changes: the text, the link to the formal companion and the references are those of 1.0.1. The mathematical expressions of both languages are identical to those of 1.0.1.
7. **Formal companions.** Unchanged from 1.0.1.
8. **Metadata.** Version records, citation file, identifiers, release workflow, checksums and archives for 1.0.2.

No mathematical statement, proof, equation, equation number or Lean declaration changes. The declaration census, the 625 public manuscript interfaces, the axiom audit and the exact certificates are those of Preprint 1.0.1.

## Registro de cambios

1. **Atribución de los módulos adaptados de openai/math.** `BinaryOddMincut.lean`, `BinaryTerminalMincut.lean`, `BinaryRecursiveEval.lean` y `BinaryRecursiveInvariant.lean` comienzan ahora con un comentario que indica el archivo de origen en [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`), sus autores (OpenAI), su licencia (Apache 2.0) y las modificaciones. Ninguna otra línea de estos archivos cambia. Los cuatro módulos se recompilaron con la cadena Lean 4.35.0-rc3 y las dependencias fijadas; los hashes de fuente, objeto y recibo se actualizaron en los registros de procedencia.
2. **Evidencia de recompilación.** Los objetos compilados de los cuatro módulos cambian solo porque se desplazan las posiciones en la fuente. El recibo de cabeceras de 1.0.2 compara nombres, clases, tipos y valores de las declaraciones de los objetos antiguos y nuevos, y registra que son idénticos.
3. **Registros de portado.** `05_formalization/source/audit/vendor-licenses/README.md` citaba cuatro registros de portado que no se incluían (`oai-ellipsoid-geometry-ports.json`, `oai-flow-core-port.json`, `binary-cut-port.json`, `ALGORITHM-CONTINUATION.md`). La frase remite ahora a las cabeceras de los archivos y a `NOTICE.md`.
4. **Aviso.** `NOTICE.md` nombra los cuatro módulos adaptados de openai/math e indica que llevan el aviso de origen.
5. **Mapa de cobertura, Proposición 3.2.** La fila citaba como evidencia de máquina solo los módulos de auditoría `BookPairMachineAudit`, `BookPairGraphMachineAudit` y `BookPairInputMachineAudit`, enunciados en el modelo de máquina de la formalización BeyondBethe (LeanPool). Cita ahora también `UnifiedPSD.BinaryBookPadded.run_computes` y `UnifiedPSD.BinaryBookPadded.run_realized`, que demuestran el oráculo binario de libros con relleno en el modelo `Turing.TM2` de Mathlib mediante los programas `PolyComputes` de openai/math. Ambas declaraciones ya estaban compiladas y en la API pública del Preprint 1.0.1; la fila estaba incompleta, no la formalización.
6. **Manuscritos.** Encabezado de edición (Preprint 1.0.2, 19 de diciembre de 2026), DOI de concepto 10.5281/zenodo.25058092 (todas las versiones) con el DOI de la versión 10.5281/zenodo.25412164, enlace del repositorio a la etiqueta `paper-iv-v1.0.2` y a la ruta `preprints/PAPER_IV`. Solo cambia el encabezado: el texto, el enlace al companion formal y las referencias son los de 1.0.1. Las expresiones matemáticas de ambos idiomas son idénticas a las de 1.0.1.
7. **Companions formales.** Sin cambios respecto de 1.0.1.
8. **Metadatos.** Registros de versión, archivo de citación, identificadores, workflow de publicación, sumas de verificación y archivos para 1.0.2.

No cambia ningún enunciado matemático, demostración, ecuación, numeración ni declaración Lean. El censo de declaraciones, las 625 interfaces públicas del manuscrito, la auditoría de axiomas y los certificados exactos son los del Preprint 1.0.1.

## Verification and distribution

The package verifier checks the frozen bytes, the source and compiler-receipt bindings, the catalog, the public interfaces, the semantic-review inputs, the bilingual mathematical parity and the recorded exact-certificate evidence. The source manifest, package checksums, standalone formal archive and full distribution bind the delivered bytes. The tags `paper-iv-v1.0` and `paper-iv-v1.0.1` and their distributions are preserved unchanged.
