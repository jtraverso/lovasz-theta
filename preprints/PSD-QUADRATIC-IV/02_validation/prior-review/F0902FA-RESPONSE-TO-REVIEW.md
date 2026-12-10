# Respuesta a la ronda de revisión sobre estructura, pruebas y formalización

Paper IV · Preprint 1.0 · revisión privada · 10 de diciembre de 2026

## 1. Un núcleo común explícito

La observación principal era que la clasificación de racionalidad y las leyes de Poisson podían leerse como dos artículos unidos por una elección categórica. La revisión sitúa ahora la construcción de asignación antes de ambas aplicaciones y precisa qué comparten sus pruebas.

El nuevo título es *Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws*. La Sección 2 construye las etiquetas independientes por vértice, sus primeros momentos y sus momentos sobre conjuntos de aristas compatibles. Los primeros momentos dan una selección determinista para objetivos cuadráticos con signo; la expansión sobre matchings compone leyes locales con marginales exactas y la cota exponencial de Poisson. La descomposición PSD por bloques proporciona los presupuestos que permiten aplicar ambas construcciones al grafo original.

La Proposición 2.7 enuncia y demuestra la consecuencia aritmética:

$$
G\text{ es universalmente racional}
\quad\Longleftrightarrow\quad
B\text{ es universalmente racional para todo }B\in\mathcal B(G).
$$

Se atribuye expresamente la identidad de asignación por bloques al Paper III. La prueba combina esa identidad con la herencia por subgrafos inducidos: extender por cero un objetivo y por la identidad una matriz de Gram preserva el valor óptimo. El máximo finito de las sumas locales racionales es racional. El grafo sin aristas queda incluido. Este argumento afirma racionalidad de los valores; el cálculo de optimizadores racionales en tiempo polinomial se obtiene de los oráculos locales de la Sección 3.

El Teorema 2.8 da la otra consecuencia, con exponentes distintos por bloque:

$$
\{\text{factores de retención admisibles por bloque}\}
=\prod_{B\in\mathcal B(G)}[0,\kappa_{r_B}(B)]
\qquad(r_B\ge2).
$$

Así, ambas aplicaciones usan una construcción concreta y la misma descomposición, con sus respectivas hipótesis locales. La revisión conserva la diferencia entre preservar un objetivo en esperanza y controlar toda la función generatriz de una ley de matching.

## 2. Una aplicación conjunta dentro de la misma clase

El Corolario 5.3 reúne ambos resultados para grafos cuyos bloques son libros, pentágonos o grafos bipartitos completos $K_{2,m}$, con $m\ge2$. Para objetivos racionales se obtiene el valor cuadrático y un vector óptimo de coordenadas cuadradas racionales en tiempo polinomial. Para cada exponente real $r\ge2$, los mismos bloques admiten simultáneamente sus factores exactos de retención: uno en puentes y pentágonos, la curva del cuadrado en $K_{2,m}$ y un tercio en libros no triviales.

La región global es el producto de los intervalos locales y conserva las desigualdades homogéneas. En el exponente cuadrático, el factor de $K_{2,m}$ es $7/8$. La descripción racional compacta de la ley se afirma para una matriz de entrada racional y exponente dos. La Tabla 1 presenta juntos los datos locales que alimentan las dos aplicaciones.

La casa y la figura de obstrucciones pasan a la sección de racionalidad. La curva del cuadrado queda con las leyes locales. La introducción anuncia primero los resultados y después explica su relación con la serie. Las preguntas finales contienen la conjetura que sigue abierta, numerada ahora como Conjetura 7.1; la antigua propuesta refutada por la casa deja de aparecer como conjetura vigente.

## 3. Optimización de las pruebas escalares

El valor de la casa sigue siendo $V=20-12\sqrt2$ para los pesos enteros indicados. El Apéndice C mantiene la reducción global, todos los casos degenerados y el testigo explícito. Su cota escalar se simplifica a una sola identidad. Con $y=(3\sqrt2-4)/2$, $D=p+q+pq$, $B=\sqrt{pq(1-p)(1-q)}$ y $S=3-pq-Dt^2+2Bt$,

$$
D(V-S)=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

Para $0\le p,q\le1$, el caso $D>0$ da la cota directamente; $D=0$ obliga a $p=q=0$ y deja el valor tres. La identidad también caracteriza la igualdad: $p=q=y$ y $t=\sqrt2-1$. Esta unicidad es escalar; no se extiende a las realizaciones de Gram. La reducción al máximo de las ramas sigue demostrada en prosa.

El Apéndice D conserva los teoremas exactos de $C_5$ y $K_{2,m}$ y simplifica dos pasos del pentágono. El caso de cuatro aristas usa una identidad del numerador en términos de las holguras de menores principales; el borde de denominador cero se trata explícitamente. El caso de soporte completo usa una identidad cíclica como suma de cuadrados y productos no negativos, eliminando la subdivisión por masa total. Se mantienen el caso complementario y la distinción entre la imagen original y la imagen convexificada.

## 4. Certo y Lean: evidencia nueva y alcance exacto

Se ejecutó Certo realmente, con nueve especificaciones exactas y nueve verificaciones satisfactorias. Los certificados cubren la identidad de la casa, las identidades y cotas del pentágono y la desigualdad de tres columnas de $K_{2,m}$. Las especificaciones, certificados y registros están en [03_reproducibility/certo/](03_reproducibility/certo/). Los controles simbólicos complementarios tienen registros separados.

Las tres exportaciones de identidades producidas por Certo se compilaron como módulos Lean independientes. Los módulos del autor prueban las formas legibles de las desigualdades, con sus hipótesis de dominio y bordes degenerados. También se formalizaron los indicadores categóricos, los presupuestos con exponentes heterogéneos y la matriz PSD concreta obtenida por cada asignación.

La recompilación actual y la reproducción desde una copia portable pasaron. Los once módulos matemáticos heredados permanecen idénticos y fueron recompilados desde sus fuentes, sin reutilizar artefactos compilados del proyecto. Se usaron las dependencias de Mathlib fijadas. El inventario agregado es:

| Capa | Declaraciones con nombre | Teoremas |
|---|---:|---:|
| Fuentes matemáticas heredadas | 220 | 163 |
| Nuevos módulos del autor | 36 | 29 |
| Exportaciones de Certo | 3 | 3 |
| **Total** | **259** | **195** |

La unión transitiva exacta es `propext`, `Classical.choice` y `Quot.sound`. Los recibos actuales están en [05_formalization/source/](05_formalization/source/), y [FORMAL-AUDIT.md](02_validation/FORMAL-AUDIT.md) describe el alcance de cada capa. Esta ronda no ejecutó un kernel alternativo.

La frontera formal pendiente es la extracción recursiva de las piezas y presupuestos desde una matriz arbitraria sobre un grafo. El nuevo teorema `GraphAllocation.supported_common_budget_principle` recibe una familia de matrices soportadas, presupuestos y leyes locales, y construye efectivamente la matriz de selección y la ley global. No supone una identidad de óptimos como premisa. La Proposición 2.7 y el Teorema 2.8 completos, el algoritmo de optimización, las reducciones globales del gem y de la casa, y los argumentos generales del dual y la esparsificación conservan sus pruebas en el manuscrito.

## 5. Redacción y referencias

La Sección 6 y la Tabla 2 presentan resultados matemáticos formalizados. Los inventarios, comandos y registros están en los companions y documentos de validación. El cuerpo conserva la autoría individual, el inglés americano, los agradecimientos y la declaración de IA y herramientas de la serie.

La bibliografía mantiene veinte entradas y uniforma su presentación. Se cita directamente a Howorka. El cálculo de tres espines de Schmidt se acredita en el oráculo del libro, explicando el cambio de signos de los acoplamientos y conservando una derivación que incluye ceros, empates y reconstrucción racional. Se retiran las anotaciones finales de números de teorema solicitadas en las referencias 8, 9 y 16–18. El Paper III conserva su identificador registrado y una fuente pública versionada; el artículo de Poisson conserva su manuscrito público versionado. Estas referencias no se presentan como un cierre exhaustivo de prioridad ni como prueba de activación de un depósito reservado.

Los manuscritos y companions están completos en inglés y español. La correspondencia matemática, la renumeración y los cambios de ubicación se documentan en los registros de validación.

## 6. Estado de esta edición

La versión sigue siendo **Preprint 1.0 para revisión privada**. El ZIP formal actual empaqueta las fuentes y la evidencia de esta ronda; no se identifica con el archivo histórico de e021d9a. Ese freeze histórico se conserva como procedencia en el repositorio. Las fuentes necesarias para revisar y reproducir el alcance declarado están incluidas en el paquete actual.

No se publica una release, no se asigna un DOI al Paper IV y no se afirma un depósito público. La Conjetura 7.1, el caso de la rueda, los umbrales universales aún desconocidos y el adaptador recursivo general en Lean continúan abiertos. El cierre de integridad y la revisión visual de los documentos se registran en [AUDIT.md](02_validation/AUDIT.md).
