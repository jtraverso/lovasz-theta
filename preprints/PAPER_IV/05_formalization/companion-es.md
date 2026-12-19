# Paper IV — companion formal del Preprint 1.0.2

**Preprint 1.0.2 · 19 de diciembre de 2026.**

**Freeze formal verificado.** La auditoría seleccionada, la exportación completa de declaraciones y el cliente independiente de importación pública pasan sobre las fuentes fijadas. Los recibos siguientes identifican su alcance y sus artefactos exactos.

Esta edición cubre los enunciados demostrados del manuscrito bilingüe, incluidas las afirmaciones estructurales auxiliares de la Sección 7. La formulación del ortante no negativo en el Lema 2.5 y la demostración mediante flujo y corte del Apéndice D.1 siguen la edición de cierre verificada. El manuscrito público histórico permanece archivado sin modificaciones.

## Evidencia exacta

La auditoría seleccionada comprueba **625 endpoints con nombre** (**541 teoremas**, **84 definiciones**) en una clausura de dependencias de **1017 módulos Lean locales**. Los **200** endpoints originales conservan sus identidades históricas; los **425** adicionales se registran por separado. Estas cifras describen interfaces con nombre e incluyen material reutilizado. No cuentan teoremas matemáticos nuevos e independientes.

El catálogo exhaustivo del kernel contiene **35526 declaraciones**, incluidas **24464 declaraciones de tipo teorema** y **24774 declaraciones cuyo tipo es una proposición**. De estas últimas, **18513** son públicas y **6261** son privadas. El catálogo incluye los tipos completos del kernel, los universos, las dependencias directas, los axiomas transitivos, el módulo de origen y la visibilidad. El alcance de exportación comprende 1129 módulos fuente locales, incluidas las bibliotecas reutilizadas y los auxiliares generados.

Cada prueba comprobada es segura y total. Los axiomas transitivos permitidos son exactamente el subconjunto de `propext`, `Classical.choice` y `Quot.sound` registrado por su recibo. Los análisis de fuentes rechazan `sorry`, `admit` y declaraciones `axiom` añadidas. Los recibos vinculan las fuentes, los objetos compilados, las dependencias directas, el compilador y las versiones fijadas de los paquetes.

Cuatro módulos, `BinaryOddMincut`, `BinaryTerminalMincut`, `BinaryRecursiveEval` y `BinaryRecursiveInvariant`, adaptan código Lean de [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`; autores originales: OpenAI; licencia Apache 2.0). Cada uno lleva en la cabecera de su fuente el aviso de autoría y licencia de origen.

- [Recibo de la auditoría seleccionada](source/audit/FINAL-FREEZE-RECEIPT.json)
- [Tipos exactos de los endpoints seleccionados](source/audit/FINAL-ENDPOINTS.json)
- [Recibo de exportación pública del manuscrito](source/audit/MANUSCRIPT-EXPORT-RECEIPT.json)
- [API completa del manuscrito tras importación pública](source/audit/export/MANUSCRIPT-EXPORTED-API.md)
- [Procedencia de fuentes y dependencias](source/audit/FINAL-SOURCE-PROVENANCE.json)
- [Índice completo de pruebas](source/audit/export/THEOREMS.md)
- [Índice de pruebas legible por máquina](source/audit/export/all-proofs-index.jsonl)
- [Catálogo completo del kernel: índice de partes verificadas](source/audit/export/catalog-parts.json)
- [Verificación de la exportación exhaustiva](source/audit/export/EXPORT-VERIFICATION.json)
- [Cliente independiente de importación pública](source/audit/export/public-client-receipt.json)
- [Guía de reproducción](source/README.md)

## Importación pública y exportación completa

El punto de entrada público es `import PaperIV`. Un cliente Lean independiente importa este módulo y comprueba el tipo exacto del kernel de cada declaración pública cuyo tipo es una proposición en el catálogo. El catálogo también registra las declaraciones privadas, cuya visibilidad original se conserva. La lista completa se obtiene del entorno Lean; no se infiere mediante una búsqueda de las palabras `theorem` o `lemma` en las fuentes.

El catálogo completo se almacena en partes binarias verificadas. Desde el directorio de cierre, `python3 audit/assemble_export_catalog.py` reconstruye el catálogo comprimido exacto y comprueba su hash.

El proyecto utiliza el formato tradicional de módulos Lean. Un consumidor debe utilizar el mismo formato al importar `PaperIV`; no debe anteponer el nuevo comando `module`. El exportador y el cliente público son herramientas separadas. Los archivos Lean conservan los términos de prueba; el catálogo proporciona sus interfaces exactas y los metadatos de auditoría.

## Interpretación computacional

`BinaryGraphOptimizer.run` opera sobre una palabra binaria finita que codifica la matriz de adyacencia del grafo y sus pesos racionales con signo. Cuando cada bloque es un libro o es libre de triángulos, `run_correct` identifica el óptimo devuelto, los cuadrados racionales y la asignación factible por bloques. La interfaz `checked` reconoce esa clase antes de devolver una etiqueta de éxito. La matriz de correlación real soportada es un testigo existencial de la conclusión. El programa no reconstruye esa matriz real que realiza las coordenadas.

`run_computes` proporciona una implementación concreta en una máquina binaria con cota polinomial, y `run_tm2` la transporta a la clase `Turing.TM2ComputableInPolyTime` de Mathlib. El preprocesamiento, la rutina de libros, el matching ponderado exacto, la asignación y la reconstrucción están todos instanciados. El teorema no recibe un optimizador local, un oráculo de separación, un schedule, una cota numérica de altura ni una matriz real. Para la Proposición 3.2, el oráculo de libros tiene además una demostración propia en el modelo `Turing.TM2` de Mathlib mediante los programas `PolyComputes` de openai/math: `BinaryBookPadded.run_computes` da su computabilidad en tiempo polinomial y `BinaryBookPadded.run_realized` muestra que, sobre la codificación binaria de datos racionales del libro, su salida registra un par de las coordenadas con doble relleno realizado por una matriz de correlación soportada que alcanza el máximo del objetivo del libro.

Para la clase de bloques del Corolario 5.3, con $r=2$ y una matriz de correlación racional soportada, la construcción efectiva de ley compacta calcula tablas de coeficientes racionales. Recibe entradas matriciales racionales, no un vector arbitrario de entradas al cuadrado. El companion verifica la computabilidad de esta extracción sin acotar su tiempo de ejecución.

## Optimización matemática y cotas de altura conservadas

La nueva estimación de escala cuenta los valores locales mediante un centro elegido como padre auxiliar. Mantiene el padre real del programa dinámico y el propio optimizador. Para cada bloque enviado a la rutina de libros, incluido $B_0=K_2$ cuando corresponde, escribamos $\ell_B=|V(B)|-2$ y $e_B=2\ell_B+1$. El presupuesto de candidatos es

$$
C_B=4\left(1+\ell_B+\binom{\ell_B}{2}\right),
\qquad 2C_B=e_B^2+7.
$$

Sea $T(G)=m+\sum_B C_B$, donde la suma recorre esos bloques libro y $m=|E(G)|$. La disjunción de los conjuntos de aristas de los bloques da $2T(G)\le m^2+9m$. El denominador común se forma con los pesos de entrada y los valores de las tablas auxiliares de centros. Cada valor local real calculado previamente pertenece a este conjunto, aunque su conjunto de vértices seleccionados pueda utilizar otro padre.

Las nuevas interfaces auditadas son `BookValueScale.constants_card_sharp`, `GraphBlockEdgeBudget.book_edges_card`, `ConcreteGraphScale.candidateBudget_double_le`, `denominator_candidate_budget` y `denominator_budget_sharp`. Esta última estimación se transporta a la ejecución real mediante `ConcreteGraphExecutionScale.trace_uniform_denominator_sharp` y `optimize_value_denominator_sharp`. Si cada bloque libro tiene a lo sumo $k$ aristas, `candidateBudget_bounded_books` también da $T(G)\le m+4km$.

La estimación más precisa del denominador es independiente de las cotas conservadoras de altura del numerador que ya utiliza la implementación binaria. Definamos

$$
H_{\mathrm{old}}=64(L+1)(m+32m^2)+m+L.
$$

Para un racional reducido $q$, `BitsBound q h` significa que tanto $|\operatorname{num}(q)|$ como $\operatorname{den}(q)$ son a lo sumo $2^h$. Los enunciados existentes `ConcreteGraphMessageHeight.trace_bits` y `modified_weight_bits` conservan los exponentes $H_{\mathrm{old}}$ y $H_{\mathrm{old}}+2$, respectivamente. Estas cotas de altura siguen sustentando el teorema sobre la máquina binaria, mientras que la nueva estimación controla el denominador común con mayor precisión. Se conservan los tipos y los conjuntos de axiomas de los 606 endpoints históricos.

## Mapa de enunciados

El companion en Lean verifica los enunciados matemáticos demostrados en este artículo, desde las matrices PSD soportadas y los bloques canónicos de un grafo simple finito hasta las conclusiones de localidad, optimización y retención. Incluye la extracción recursiva de bloques, ambas direcciones de los teoremas de localidad, el optimizador racional exacto con una cota polinomial de tiempo binario, los óptimos irracionales sobre grafos, las curvas de retención para potencias y las afirmaciones auxiliares de los ejemplos y apéndices. La Tabla 2 enumera los resultados principales. Los nombres de las declaraciones llevan el prefijo `UnifiedPSD.`.

**Tabla 2. Resultados principales del companion formal.**

| Resultado matemático | Declaración o módulo Lean | Enunciado formal |
|---|---|---|
| Asignación y composición | `GraphAllocation`; `MatchingGenerating`; `GraphPoissonAllocation`; `GraphHomogeneousAllocation` | Realización matricial soportada, selección determinista con signo, marginales exactas de matching y cotas de producto y homogéneas para una misma ley finita |
| Extracción PSD recursiva | `GraphBlockExtraction.exists_block_psd_decomposition`; `exists_block_adapter` | Toda matriz de correlación soportada proporciona sus piezas PSD y presupuestos diagonales sobre los bloques canónicos, incluidos los casos singulares y de presupuesto cero |
| Localidad de racionalidad | `GraphRationalityInduced.universallyRational_iff_induced_blocks` | Proposición 2.7 para los bloques inducidos reales de cualquier grafo finito |
| Localidad de retención | `GraphLocalityTheorems.heterogeneous_retention_iff_induced`; `kappa_eq_min_induced_blocks` | Teorema 2.8 con exponentes independientes por bloque y Corolario 2.9 |
| Oráculo de libros y levantamiento | `BookRationalOracle`; `BookRealOracle`; `BookElliptopeHull`; `BookSemidefiniteLift` | Fórmula exacta de soporte con signo, cuadrados racionales que alcanzan el óptimo, identidad de la envolvente convexa y su levantamiento semidefinido de tamaño cuadrático |
| Optimización racional global | `BinaryGraphOptimizer.run_correct`; `run_computes`; `run_tm2`; `checked_correct` | Para grafos cuyos bloques son libros o libres de triángulos, el optimizador concreto recibe únicamente el grafo y sus pesos racionales, calcula un óptimo y cuadrados racionales realizables, y tiene tiempo binario polinomial |
| Frontera cordal y obstrucciones irracionales | `GraphChordalRationality.chordal_four_conditions`; `GraphGemRationality.phi_integer_witness`; `GraphHouse.phi_integer_witness` | Clasificación cordal y óptimos ponderados exactos de los grafos testigo |
| Capacidades de pares y pruebas duales | `GraphPairCapacity.graph_poisson_iff_pair_capacities`; `PairPackingDual`; `PairDualBinary` | Criterio finito completo, dualidad alcanzada y pruebas binarias y de masa |
| Curva y umbral del cuadrado | `GraphC4.kappa_square_two`; `C4CurveTheorem`; `C4ThresholdEnclosure` | Factor cuadrático óptimo, curva completa para potencias, todos los regímenes de máximos y recinto racional del umbral de contacto |
| Familias exactas de bloques | `GraphPentagon`; `GraphK2m`; `RankTwoBlockRetention`; `GraphCliqueArithmetic` | Conclusiones para el pentágono, ancho dos, número de matching dos y bloques completos |
| Mínimos locales y concentración | `LocalMinimumTheorem`; `LocalMinimumRetention`; `PoissonChernoff` | Ley finita de matching real, marginales exactas, cotas de retención por instancia y desigualdad de concentración enunciada |
| Umbrales y leyes globales | `GraphFullThreshold`; `GraphClassThresholds`; `GraphCommonBlockTheorem` | Finitud y alcance de los umbrales de retención y leyes homogéneas óptimas sobre la clase ensamblada |
| Ley compacta efectiva | `RationalComputedSharpLaw.compute_correct` | Para la clase de bloques del Corolario 5.3 y $r=2$, tablas locales racionales calculadas y ley compacta de matching a partir de una matriz de correlación racional soportada |
| Ejemplos auxiliares y discusión | `SupplementalManuscriptAudit`; `MixedBookSquareAudit`; `TriangleCycleFamilyAudit` | Ejemplos impresos, estructura del wheel, cotas de ínfimos y familia universal de triángulo con ciclo, incluida su consecuencia condicional bajo la Conjetura 7.1 |

Sobre la clase reconocida de grafos con bloques libro o libres de triángulos, el optimizador transporta coordenadas cuadradas racionales y una asignación factible de vértices a bloques. Una matriz PSD real soportada aparece como testigo existencial en su teorema de corrección. La interfaz `checked` verifica la pertenencia a esta clase antes de devolver una etiqueta de éxito. La rutina local de libros se aplica sin cambios a los subgrafos inducidos seleccionados al anular los demás pesos del objetivo, por lo que el mismo argumento cubre pesos negativos. La rutina libre de triángulos es un algoritmo concreto de matching ponderado exacto; no recibe un oráculo de optimización ni de separación.

La prueba aritmética utiliza un entero positivo como denominador común de todos los mensajes del programa dinámico. Si $m$ es el número de aristas y $L$ acota las longitudes binarias de los pesos racionales originales, la construcción formal da

$$
0<D\le 2^{64(L+1)T(G)}\le 2^{32(L+1)(m^2+9m)},
\qquad \operatorname{den}(M)\mid D
$$

para cada mensaje intermedio $M$ del programa dinámico. Las cotas de numeradores, pesos modificados, cálculos internos de matching y coordenadas de salida se demuestran por separado. El teorema computacional final acota una máquina de Turing binaria, con todas las rutinas locales y el preprocesamiento del grafo instanciados.

