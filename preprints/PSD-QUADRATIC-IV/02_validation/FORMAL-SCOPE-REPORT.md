# Alcance formal de la revisión de localidad

Fecha: 10 de diciembre de 2026. Paper IV, Preprint 1.0 privado.

## Resultado matemático nuevo que sí sale de Lean

El principio común ya tiene una realización matricial concreta. `GraphAllocation.supported_common_budget_principle` recibe una familia finita explícita de matrices de correlación soportadas en un grafo, presupuestos no negativos por vértice cuya suma es a lo sumo uno, y leyes locales sobre matchings. Produce conjuntamente:

1. Una matriz PSD con diagonal uno y los ceros exigidos por el grafo cuyo objetivo firmado es al menos el de la imagen media asignada.
2. Una ley finita con las marginales exactas obtenidas mediante los mismos presupuestos y la desigualdad Poisson para toda actividad no negativa.
3. La propiedad de que todos los estados producidos son matchings en la descripción por extremos utilizada por la construcción.

La matriz se construye con máscaras diagonales y una diagonal residual. Su factibilidad PSD, los ceros de soporte, la identidad de cuadrados y el baricentro se demuestran. No se presupone que la media sea realizable, que exista una identidad de máximos, ni que una ley global ya satisfaga la desigualdad deseada.

`AllocationPrinciple.allocated_barycenter` calcula directamente la esperanza de los indicadores categóricos de los extremos. `allocated_signed_selection` y `allocatedPoissonLaw` usan esa misma elección por vértices. `heterogeneous_rpow_budget` admite un exponente distinto para cada pieza.

## Qué no debe atribuirse a esos teoremas

La familia de matrices y los presupuestos son entradas explícitas. El módulo no extrae esa familia mediante una descomposición recursiva de una matriz arbitraria a lo largo de los bloques de su grafo. Por ello, el nuevo principio no equivale todavía a una formalización incondicional de la localidad de la racionalidad universal o de la región global exacta de retención.

La entrada de ley local incluye sus marginales y su condición Poisson; esa es la hipótesis local legítima de un teorema de composición. No se presupone la conclusión global. La descripción finita de las aristas utiliza dos extremos distintos y estados locales con soporte matching. La identificación con la familia canónica de bloques y aristas de un grafo concreto pertenece al adaptador pendiente.

## Infraestructura efectivamente encontrada

- Los ocho módulos originales y los tres addenda anteriores se recompilaron con Lean 4.35.0-rc3 y la revisión Mathlib fijada. `GramSplit.exists_unit_gram_cut_split` demuestra un corte real mediante proyección ortogonal; no implementa una recursión sobre bloques.
- El árbol formal publicado de Paper III, leído de forma selectiva en la versión `paper-iii-v1.0`, contiene únicamente `PaperIII/TriangleScalar.lean` y `PaperIII/PrismThreshold.lean`. Su companion reserva expresamente el paso de Gram al grafo, la clasificación y el algoritmo al manuscrito. No se encontró allí el adaptador recursivo requerido.
- El desarrollo genérico de racionalidad universal necesitaría además fijar la estructura finita de bloques, demostrar la extracción y normalización con diagonales nulas, y conectar la identidad de asignaciones con los óptimos racionales de las restricciones inducidas. No se añadió un axioma ni una hipótesis equivalente al resultado para omitir esos pasos.

## Simplificaciones escalares verificadas

`HouseCertificate.house_global_sos` prueba la identidad global de tres cuadrados. Su cota trata por separado el caso de presupuesto cero. `house_scalar_equality_iff` identifica exactamente los tres parámetros escalares de igualdad: `p = houseY`, `q = houseY`, `t = houseT`. No es una afirmación de unicidad de las representaciones de Gram ni formaliza la reducción global de la casa.

`RetentionCertificates` verifica el numerador de cuatro aristas del pentágono, el caso degenerado, el margen racional, las identidades de soporte completo, la no negatividad en toda la caja `[0,1/2]^5` y la esquina de tres columnas para los bloques de anchura dos. Las reducciones de Gram y el criterio completo de leyes para esos grafos siguen en la demostración escrita.

Los tres exports Lean reales de Certo se compilaron separadamente y forman una capa identificada del inventario. Sus nombres exactos son `house_weighted_sos_identity_certificate`, `c5_four_edge_identity_certificate` y `c5_full_support_identity_certificate`.

## Inventario y conservación

El agregado actual contiene 259 declaraciones y 195 teoremas: 220/163 heredados, 36/29 de los nuevos módulos matemáticos y 3/3 de los exports Certo. La unión de axiomas transitivos es exactamente `propext`, `Classical.choice` y `Quot.sound`; los tres exports necesitan solo `propext` y `Quot.sound`.

Las once fuentes matemáticas heredadas conservan sus bytes. El archivo histórico del freeze no se modificó. La configuración de construcción, el audit, la documentación y los módulos nuevos pertenecen a otro snapshot; no se afirma identidad de todos los archivos del archivo anterior. La reproducción del paquete portable y los comandos exactos se documentan en `source-ready/build-receipt.json` y `source-ready/rebuild_formal.py`.
