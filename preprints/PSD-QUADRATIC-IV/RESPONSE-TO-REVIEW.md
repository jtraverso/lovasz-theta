# Paper IV · Preprint 1.0 — cierre de las observaciones

**10 de diciembre de 2026. La versión se mantiene en 1.0.**

Esta edición incorpora los ajustes finales sobre la revisión `f0902fa` y completa las áreas matemáticas que habían quedado fuera de la última lectura independiente. Conserva la organización alrededor de la asignación por bloques, los resultados principales y las fuentes formales congeladas. No se requiere cambiar ninguna de las identidades matemáticas revisadas.

## 1. Ajustes del manuscrito

El Lema 2.6 y el Teorema 2.8 explicitan que las aristas pertenecen a un único bloque en la descomposición usada. Esa hipótesis distingue su aplicación al grafo del enunciado más general de composición categórica del Teorema 2.2. La consecuencia es la misma localidad exacta que ya estaba demostrada.

La Proposición 3.6 muestra ahora en el cuerpo del artículo la identidad central de la casa. Con $V=20-12\sqrt2$, $y=(3\sqrt2-4)/2$, $D=p+q+pq$, $B=\sqrt{pq(1-p)(1-q)}$ y $S=3-pq-Dt^2+2Bt$,

$$
D(V-S)=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

El Apéndice C conserva la reducción global, el caso $D=0$ y el testigo que alcanza la cota. La identidad (C.7) no cambia: los dos términos cruzados aportan conjuntamente $-8ypq$, por lo que la observación algebraica del revisor no exige una corrección. La unicidad afirmada sigue siendo la de los parámetros escalares, sin extenderla a las realizaciones de Gram.

El remark sobre retención en la imagen original y la imagen convexificada queda sin número, eliminando el antiguo «5.7» sin desplazar las referencias posteriores. En §7.2 se identifica expresamente el cuadrado como origen de la cota superior $7/8$ para la clase bipartita.

Las referencias eliminan las anotaciones residuales de números de ecuación o teorema y mantienen una presentación uniforme de títulos y revistas. Se conserva el crédito a Schmidt, la referencia original a Howorka y las fuentes públicas versionadas de Paper III y del artículo de Poisson. Las figuras vectoriales se usan en la compilación del PDF.

## 2. Revisión matemática completada

La nueva revisión cubre todo el Apéndice A y los argumentos estructurales y de obstrucciones del Teorema 3.5. Comprueba la reducción espectral de una realización arbitraria del gem, la singularidad de la restricción, la cota sin imponer simetría, la realización que alcanza cada valor escalar, el caso degenerado y la irracionalidad. La prueba cordal comprueba la reducción a 2-árboles, la primera inserción que deja de ser un libro y la herencia inducida de los testigos.

El script de esa revisión se ejecutó también sobre el manuscrito final: **32 comprobaciones exactas PASS**. Los fragmentos del Teorema 3.5 y del Apéndice A son idénticos a los auditados en la línea de base. El informe distingue estos controles algebraicos de la demostración general sobre grafos.

La revisión analítica completa del Teorema 4.7 verifica la reducción a la familia alternante, ambas fórmulas de la curva, el contacto interior en el umbral, la unicidad del máximo, la continuidad y el crecimiento estricto antes de alcanzar retención completa. El certificado racional del Apéndice B se volvió a ejecutar en una copia aislada y produjo exactamente el certificado entregado:

$$
2.457914286470267<r_0(C_4)<2.457914286470268.
$$

La Proposición 5.2 pasó la revisión de sus marginales exactas, la compresión afín, la independencia condicional y el uso de Finner con lectura dos. Los presupuestos de grado siguen entrando solamente en la deducción posterior del factor uniforme. Para los Corolarios 5.4–5.5 se revisaron las hipótesis de los resultados citados en el manuscrito público `v1.0` de Poisson y su normalización en términos de marginales uniformes. No se trata una búsqueda numérica como demostración.

Informes: [gem y frontera cordal](02_validation/GEM-CHORDAL-REVIEW.md) y [curva, ley local y bloques clique](02_validation/RETENTION-ANALYTIC-REVIEW.md). Estas áreas no requieren correcciones matemáticas.

## 3. Certo, Lean y preservación del freeze

El control final compara **101 archivos** con los blobs del árbol exacto de `f0902fa`: las 37 entradas del paquete formal, 62 archivos de Certo, su verificador y el ZIP formal. Todos coinciden. El manifiesto de fuentes, los registros de compilación y la correspondencia entre las tres exportaciones de Certo y los módulos compilados también coinciden.

Se ejecutaron nuevamente las nueve verificaciones de Certo en una copia aislada: **9/9 `valid complete`**. Las fuentes y los certificados quedan intactos después de la ejecución.

La evidencia Lean conservada corresponde a una compilación limpia con las dependencias fijadas. Sus registros contienen la compilación de los 20 módulos del proyecto y la auditoría de **259 declaraciones, incluidos 195 teoremas**. La unión transitiva de axiomas es exactamente `propext`, `Classical.choice` y `Quot.sound`.

El cierre final verifica los hashes y el contenido de esa evidencia, con estado **RECORDED_PASS** para la compilación Lean. No se presenta como una nueva compilación local después de la recuperación del entorno. La compilación nueva del workflow público constituye una puerta adicional antes de crear el tag o la release. El [informe final formal](02_validation/FORMAL-FINAL-REVIEW.md) separa estas evidencias expresamente.

La frontera formal no cambia: el teorema de asignación construye matrices y leyes a partir de datos locales suministrados; la extracción recursiva desde una matriz arbitraria y los teoremas globales completos conservan sus pruebas en el texto. El paquete no atribuye al inventario de Lean una formalización integral del artículo.

## 4. Documentos y presentación

El manuscrito inglés tiene **48 páginas** y el español **50**. Ambos contienen las mismas **1.482 expresiones matemáticas**, en el mismo orden, y las mismas **84 ecuaciones numeradas**. Se mantienen dos figuras y dos tablas. Cada companion tiene cinco páginas y 66 expresiones matemáticas correspondientes.

Las nuevas comprobaciones de compilación, límites de página y revisión visual se guardan en `02_validation/`. La revisión visual cubre las 108 páginas mediante hojas de contacto y 29 páginas ampliadas: diez del manuscrito inglés, nueve del español y las diez de los companions. Los recibos finales vinculan cada resultado a los hashes de sus archivos.

## 5. DOI y publicación

Zenodo reservó oficialmente **10.5281/zenodo.25058093** para este Paper IV. La reserva quedó guardada en la cuenta del autor y se documenta en [ZENODO-DOI-RESERVATION.json](02_validation/ZENODO-DOI-RESERVATION.json). El identificador se incorpora a las portadas, los companions, `CITATION.cff` y la procedencia.

El DOI permanece **reservado**, pendiente de registro y activación mediante publicación del depósito. La publicación de los archivos en el repositorio público y la activación del depósito Zenodo son estados separados. El paquete identifica como destino público `jtraverso/lovasz-theta`, bajo `preprints/PSD-QUADRATIC-IV/`; la distribución completa sigue la convención de la serie en `distributions/PSD-QUADRATIC-IV/`.

El cierre de integridad del ZIP y la ejecución de CI se registran en sus recibos respectivos. Las conjeturas abiertas, el caso de la rueda y el adaptador general pendiente en Lean se mantienen como preguntas de investigación, sin alterar la decisión favorable de la auditoría matemática. El [índice de auditoría final](02_validation/AUDIT.md) reúne los controles y su alcance.
