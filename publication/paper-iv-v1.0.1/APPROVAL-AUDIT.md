# Paper IV 1.0.1 — auditoría diferencial tras la aprobación

**Resultado: PASS_FROZEN_EVIDENCE_AUDIT.** Las 19 interfaces de la optimización están incluidas en la auditoría agregada de 625 endpoints, el catálogo exhaustivo y el cliente público independiente. Los 606 endpoints anteriores permanecen sin cambios de nombre, tipo, clase, módulo o conjunto de axiomas.

## Identidad del source oficial

Se comprobó el contenido de los 3.520 archivos del árbol contra sus objetos blob de Git, además de los tamaños y SHA-256 de los 3.519 miembros del SOURCE-MANIFEST.json. Los commits siguientes tienen exactamente el mismo árbol de fuente formal:

- Fuente A: `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1`.
- Paquete oficial examinado: `6edcd6d12e2a64b4319f8dc68b4fea468606cd49`.
- Árbol común `preprints/PSD-QUADRATIC-IV/05_formalization/source`: `7f73ebdb93e81d66d23c8e290e2d3734784d10e6`.

La lista `added_names` coincide exactamente con la diferencia entre FINAL-ENDPOINTS.json (625 nombres únicos) y FINAL-ENDPOINTS-606.json (606 nombres únicos). No hay eliminaciones. Se comprobaron las anclas de los recibos, el log agregado y las coincidencias de fuente/objeto registradas entre compilación, censo y cliente.

## Las 19 interfaces nuevas

**S** denota exactamente `{propext, Classical.choice, Quot.sound}`. No aparece ningún axioma fuera de ese conjunto. La definición pura `BookValueScale.candidateBudget` tiene conjunto de axiomas vacío.

| Nombre completo | Clase | Axiomas | Posición en los 625 |
|---|---|---|---:|
| `UnifiedPSD.BookValueScale.hub_candidate_union_card` | Teorema | S | 520 |
| `UnifiedPSD.BookValueScale.candidateBudget` | Definición | ∅ | 521 |
| `UnifiedPSD.BookValueScale.candidateBudget_double` | Teorema | S | 522 |
| `UnifiedPSD.BookValueScale.constants_card_sharp` | Teorema | S | 523 |
| `UnifiedPSD.GraphBlockEdgeBudget.book_edgeFinset` | Teorema | S | 524 |
| `UnifiedPSD.GraphBlockEdgeBudget.book_edges_card` | Teorema | S | 525 |
| `UnifiedPSD.ConcreteGraphScale.localCandidateBudget` | Definición | S | 526 |
| `UnifiedPSD.ConcreteGraphScale.candidateBudget` | Definición | S | 527 |
| `UnifiedPSD.ConcreteGraphScale.localConstants_card_sharp` | Teorema | S | 528 |
| `UnifiedPSD.ConcreteGraphScale.localCandidateBudget_double_le` | Teorema | S | 529 |
| `UnifiedPSD.ConcreteGraphScale.localCandidateBudget_le_four_square` | Teorema | S | 530 |
| `UnifiedPSD.ConcreteGraphScale.constants_card_candidateBudget` | Teorema | S | 531 |
| `UnifiedPSD.ConcreteGraphScale.candidateBudget_double_le` | Teorema | S | 532 |
| `UnifiedPSD.ConcreteGraphScale.candidateBudget_bounded_books` | Teorema | S | 533 |
| `UnifiedPSD.ConcreteGraphScale.denominator_candidate_budget` | Teorema | S | 534 |
| `UnifiedPSD.ConcreteGraphScale.denominator_budget_sharp` | Teorema | S | 535 |
| `UnifiedPSD.ConcreteGraphScale.trace_uniform_denominator_sharp` | Teorema | S | 536 |
| `UnifiedPSD.ConcreteGraphExecutionScale.trace_uniform_denominator_sharp` | Teorema | S | 537 |
| `UnifiedPSD.ConcreteGraphExecutionScale.optimize_value_denominator_sharp` | Teorema | S | 538 |

Los 16 teoremas participan además en el cliente exhaustivo de las 18.513 pruebas públicas. Las tres definiciones tienen `is_prop = false`; se verifican en el cliente específico del manuscrito, junto con los demás endpoints. Las 19 figuran como públicas, sin condición unsafe ni partial, y sus tipos completos coinciden entre el catálogo y el API publicado.

El driver `ManuscriptPublicClient.lean` importa únicamente `PaperIV` y `PaperIVEndpointAuditTools`. Sus 625 registros PASS son idénticos, en contenido y orden, a FINAL-ENDPOINTS.json y al log de la auditoría agregada. Los 19 comandos también están expresos en `ScaleOptimizationAudit.lean`, importado por `PaperIVFinalAudit.lean`.

El catálogo se leyó desde sus partes y se descomprimió en memoria. Contiene 35.526 declaraciones, 24.464 teoremas y 24.774 pruebas. Su SHA-256 coincide en todas las anclas: `286d473ba50e0fcb3704a6c4d73871a712caf86fcfb731cc58b3c87096350053`. La secuencia ordenada de nombres de las 18.513 pruebas públicas coincide con la utilizada por el cliente exhaustivo.

## Evidencia exacta en el commit inmutable A

Las rutas enlazadas tienen los mismos bytes en A y en el paquete oficial examinado. Se muestra el SHA-256 completo de cada evidencia:

- [Compatibilidad 606 → 625](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/OPTIMIZATION-COMPATIBILITY.json) — `c336de368df434fdd7410ed11fbcd7dfe042a6038ad6bbd54893f263540dbdd1`.
- [Auditoría agregada](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/FINAL-FREEZE-RECEIPT.json) — `438dee1134385954c4a06350e9749a86841d2d14b6dae507bf9e3f2dc72d319e`.
- [Los 19 comandos de la auditoría de optimización](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/lean/ScaleOptimizationAudit.lean) — `5e9f89760205b63915a94b6355ff5ce0a3de60825bb8bd3eff30273e7be8977c`.
- [Cierre de exportación exhaustiva](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/EXPORT-CLOSURE-RECEIPT.json) — `75c752c21d4cab064083f06173ccd70fe8eaf8ae65a627bee1cbf182073569d5`.
- [Cliente de todas las pruebas públicas](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/export/public-client-receipt.json) — `7edb6f30c78b79e6d6ce968baa0799f0babf78c0bdb0d0761dd09d38bbe06c3d`.
- [Cliente público de los 625 endpoints](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/MANUSCRIPT-EXPORT-RECEIPT.json) — `374ad2f1f63c22e2971144aaf39958fd0718da6752258d85703a40f0ed135961`.
- [Driver público independiente](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/export/ManuscriptPublicClient.lean) — `6559b7cc6820ba358074b5392b65bf25856675a4716e6652981f7e65de0300c4`.
- [Log de sus 625 PASS](https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/export/manuscript-public-client.log) — `bddcb1f6140a88f422436540970bd43459b9a39bed8c3079de6ce2d6f93e50b4`.

## La frase WIP y su cierre

Se buscó literalmente y normalizando espacios y saltos de línea la cita atribuida a `7d16951`:

> Full aggregate audit, exhaustive export, public-import client, and final review packaging are still pending. This WIP does not replace the complete 606-endpoint baseline.

**No aparece en la fuente congelada oficial.** No existe ningún archivo CHECKPOINT dentro de ese árbol. Tampoco aparece en el catálogo descomprimido. La búsqueda abarcó los 3.519 archivos textuales y el archivo binario del catálogo. Subsisten referencias genéricas a WIP en scripts históricos de preparación/finalización; son código de esos procedimientos, no recibos activos de un gate pendiente. La lista exacta de esas referencias está en APPROVAL-AUDIT-RECEIPT.json.

Esta auditoría toma la cita histórica de la solicitud: el objeto corto `7d16951` no está disponible en los objetos locales del repositorio oficial y no se recuperó por red. La conclusión sobre el cierre actual procede de la evidencia comprometida en A y 6edcd6d, verificada directamente.

Para documentar el cierre basta una nota en la descripción de la release o una evidencia externa al paquete congelado, con enlaces a los recibos anteriores. No debe reescribirse el checkpoint histórico, ni cambiarse el source, el manuscrito, los PDF o el ZIP por este motivo. Texto propuesto:

> El checkpoint WIP citado registraba tareas pendientes en una etapa anterior. El freeze oficial de fuente 6b69e4838e5e7d8d45680404d9a174fc4eefe6a1, incluido sin cambios en 6edcd6d12e2a64b4319f8dc68b4fea468606cd49, contiene los gates finales PASS: 625 endpoints auditados, los 606 anteriores preservados y las 19 interfaces nuevas incluidas. La exportación exhaustiva y ambos clientes públicos están cerrados; las 19 interfaces figuran en el API público. El checkpoint anterior se conserva como registro histórico.

## Alcance de esta revisión

Es una auditoría de lectura de inventarios, tipos, axiomas transitivos y evidencia archivada. No se ejecutó una nueva compilación Lean ni se volvió a ejecutar el cliente. La validación de CI y la liberación son gates separados, atendidos por el responsable de publicación. Una segunda revisión de lectura confirmó las coincidencias de las 19 interfaces y la ausencia de la cita WIP. No se modificó ningún archivo congelado.

Artefactos de esta revisión: `APPROVAL-AUDIT-RECEIPT.json`, `OPTIMIZATION-19-ENDPOINTS.json` (tipos completos y evidencia individual), `OFFICIAL-SOURCE-BLOB-IDENTITY.json`, `audit_approval.py` y `approval-audit.log`.
