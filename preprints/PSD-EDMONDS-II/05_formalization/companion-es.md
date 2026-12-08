# Companion de formalización de *Conos semidefinidos positivos dispersos y politopos de emparejamientos: optimización cuadrática exacta*

**Juan Pablo Traverso Gianini · Paper II · Preprint 1.0 · 8 de diciembre de 2026**

DOI: [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172)  
Repositorio: [jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta), `preprints/PSD-EDMONDS-II`

## 1. Correspondencia entre el manuscrito y los enunciados formales

El conjunto de vértices es un tipo finito $V$. Un vector de pesos tiene una coordenada por cada arista no orientada del grafo simple $G$. En Lean, $A$ denota la corrección $Y$ del artículo. Las hipótesis son la simetría hermítica sobre los reales, la condición semidefinida positiva de $I+A$ y la condición de soporte `Supported G A`. Esta última anula la diagonal y permite valores nulos sobre cualquier arista. El subtipo que indexa un bloque principal puede ser vacío. Los números de sección y de teorema se refieren al [Paper II](../01_manuscript/paper-ii-es.md).

**Teorema 1.1.** La desigualdad de grado se obtiene al evaluar la forma cuadrática de $I+A$ en un vector construido a partir de una fila. Para un conjunto impar de vértices, la cota espectral de los momentos se aplica al bloque principal correspondiente. La traza de su cuadrado cuenta las dos orientaciones de cada arista interna. De estas dos cotas se deduce que el vector de cuadrados de las entradas sobre las aristas pertenece al politopo de emparejamientos. Para la inclusión inversa, la matriz de adyacencia de un emparejamiento realiza su vector de incidencia. Un triángulo admite una corrección factible cuya masa cuadrática incidente vale dos en cada vértice. Estos tres pasos dan la equivalencia de `psdSquares_convexHull_eq_iff`. La identificación del conjunto definido por las desigualdades de emparejamiento con la envolvente convexa de los vectores de incidencia utiliza `MatchingPolytope.edmonds_matching_polytope`. [Formalización de Edmonds](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab)

**Lema 2.1 y Proposición 3.1.** Las dos desigualdades escalares acotan el segundo momento por el doble del número de autovalores positivos y por el doble del número de autovalores negativos, contados con sus multiplicidades. La igualdad en la menor de las dos cotas obliga a anular cada término de holgura de la suma correspondiente. Así se obtienen los tres valores espectrales posibles en `moment_square_eq_inertia_iff`. En un bloque impar saturado de orden $2k+1$, los autovalores $-1,0,1$ tienen multiplicidades $k,1,k$. La formalización prueba la equivalencia con la saturación, la identidad $A[S]^3=A[S]$ y el rango $k+1$ de $I_S+A[S]$. La observación posterior a la Proposición 3.1 se demuestra en el manuscrito. La pertenencia al politopo de emparejamientos del subgrafo inducido da un emparejamiento de tamaño $k$. El manuscrito deduce directamente el rango mínimo $k+1$ de la cota de la traza y Cauchy–Schwarz, sin recurrir a ningún resultado de Lu, Wu y Zhou.

**Corolario 5.1 y Teorema 5.2.** Un emparejamiento alcanza el máximo de un objetivo lineal real tanto en el politopo de emparejamientos como en la imagen cuadrática, incluso si algunos pesos son negativos. Con pesos unitarios se obtiene $2\nu(G)$ como máximo del cuadrado de la norma de Frobenius. Para $r\ge2$, elevar cada coordenada cuadrática a $r/2$ disminuye o conserva su valor y fija los vectores de incidencia. Para $0<r<2$, la construcción de la estrella de dos hojas en cualquier vértice de grado al menos dos viola una desigualdad de grado. Si el grado máximo es a lo sumo uno, los bloques de dos por dos de las aristas realizan el cubo completo de forma independiente.

**Teorema 5.3.** En una estrella, la imagen cuadrática es un símplex. La caracterización formal utiliza la condición local equivalente de que cada arista tenga un extremo de grado a lo sumo uno. Un camino de cuatro vértices distintos proporciona la obstrucción. El punto medio de dos vectores de emparejamiento carece de realización cuadrática. El argumento vale incluso si el camino tiene una cuerda, porque todas las coordenadas ajenas al camino elegido se anulan. La prueba de esta obstrucción es `embedded_three_edge_path_obstruction`.

**Corolario 6.1.** Las declaraciones `sum_abs_eq_twice_edge_abs` y `exists_matching_entrywise_bound` dan la cota para la suma ordenada de entradas $\sum_{i,j}|A_{ij}|\le2\sqrt{m\nu(G)}$. El Teorema 10.1 del Paper I identifica el máximo del lado izquierdo con el presupuesto adaptativo. En la sección 6, el manuscrito demuestra el criterio de igualdad (6.2) y deduce el criterio de Hadamard parcial para los grafos bipartitos completos, la cota para bosques y el valor del presupuesto en $P_4$. Estos últimos enunciados cuentan con demostraciones escritas. [Paper I](https://doi.org/10.5281/zenodo.24973117)

## 2. Verificación e índice de declaraciones

El código Lean auditado corresponde al commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`. El entorno combina Lean 4.35.0-rc3 con la revisión de mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. La compilación terminó con éxito y la auditoría imprimió 72 declaraciones distintas. Para 71 de ellas, las dependencias exactas son `[propext, Classical.choice, Quot.sound]`, que corresponden a la extensionalidad proposicional, la elección clásica y la corrección de los cocientes. Para `twoLeafStar_noTriangle`, la lista exacta es `[propext, Quot.sound]`. El número de apariciones de `sorryAx` entre las dependencias impresas es cero. [Fuentes congeladas](SOURCE.md) · [Ejecución de verificación](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Consultas de axiomas](https://github.com/jtraverso/edmonds-matching-polytope/blob/94dd85abf873f58861bb0ab5bd24a83079c7a149/MatchingPolytope/PSDAudit.lean) · [Transcripción exacta](../04_integrity/axiom-audit-72.txt)

Los nombres que siguen pertenecen al espacio `PSDEdmonds` y se agrupan por módulo.

### PSDMoments

`square_le_positive_indicator`, `square_le_negative_indicator`, `moment_square_bound`.

### PSDMatrix

`trace_pow_eq_sum_eigenvalues`, `eigenvalue_ge_neg_one`, `trace_square_bound`, `trace_cube_zero_of_triple_zero`, `trace_square_eq_entry_square`, `entry_square_bound`, `row_square_bound`, `principal_entry_square_bound`.

### PSDEdmonds

`supported_triple_zero`, `edgeSquare_pair`, `edgeSquare_nonneg`, `row_eq_inner_cut`, `row_eq_cut`, `double_inner_edges`, `squares_mem_matchingPolytope`, `convex_psdSquares_subset`, `psd_one_add_of_row_sum_le_one`, `matchingVectors_subset_psdSquares`, `psdSquares_convexHull_eq_matchingPolytope`.

### PSDConsequences

`triangle_binary_witness`, `triangle_obstruction`, `psdSquares_convexHull_eq_iff`, `weightValue_smul_add`, `matching_optimizer_is_psd_optimizer`, `matchingVectors_finite`, `exists_common_weighted_optimizer`.

### PSDPowers

`matchingPolytope_downward`, `matchingPolytope_coordinate_le_one`, `matchingVectors_binary`, `square_rpow_eq_abs_rpow`, `binary_fixed_by_power`, `matchingVectors_subset_powerVectors`, `powerVectors_subset_matchingPolytope`, `power_convexHull_eq_matchingPolytope`, `power_convexHull_eq_iff`, `half_power_mass_gt_one`.

### PSDSharpness

`twoLeafStar_noTriangle`, `twoLeafStar_power_obstruction`, `power_threshold_uniform`.

### PSDFrobenius

`trace_square_eq_twice_edge_square`, `sum_incidence_eq_card`, `exists_matching_trace_optimizer`.

### PSDInertia

`positiveCount_cast`, `negativeCount_cast`, `moment_square_bound_inertia`, `positive_slack_zero_iff`, `negative_slack_zero_iff`, `moment_square_eq_inertia_iff`.

### PSDBlossom

`odd_moment_saturation`, `cube_eq_self_of_trinary_spectrum`, `saturated_blossom_cube_eq`, `blossom_saturation_iff_spectrum`.

### PSDClassification

`all_edges_matchingVector_of_degree_le_one`, `embedded_two_leaf_power_obstruction`, `power_convexHull_eq_iff_degree`, `power_convexHull_classification`.

### PSDStarSufficiency

`noTriangle_of_leaf_endpoint`, `psd_one_add_of_leaf_endpoint`, `psdSquares_eq_of_leaf_endpoint`.

### PSDRawPath

`saturated_row_mulVec`, `embedded_three_edge_path_obstruction`.

### PSDStarClassification

`leaf_endpoint_of_psdSquares_eq`, `psdSquares_eq_iff_leaf_endpoint`.

### PSDDegreeOne

`matchingPolytope_eq_unitCube_of_degree_le_one`, `powerVectors_eq_unitCube_of_degree_le_one`.

### PSDBlossomRank

`rank_one_add_of_trinary_spectrum`, `saturated_blossom_shifted_rank`.

### PSDAdaptiveBound

`sum_abs_eq_twice_edge_abs`, `exists_matching_entrywise_bound`.

## 3. Reproducción de los cálculos

El [archivo de fuentes](psd-edmonds-lean-94dd85a.zip) contiene el código auditado y las versiones fijadas de sus dependencias. Con la versión de Lean indicada, ejecútense los siguientes comandos en el directorio raíz del proyecto. El primero descarga las dependencias compiladas de mathlib. El segundo compila los módulos importados. El tercero ejecuta las consultas de axiomas e imprime las dependencias exactas recogidas en la transcripción.

```sh
lake exe cache get
lake build MatchingPolytope.PSDAudit
lake env lean MatchingPolytope/PSDAudit.lean
```

Una comprobación independiente en Python verifica las cuatro factorizaciones cúbicas con aritmética racional. Enumera los 1.100 grafos etiquetados de órdenes cero a cinco. Entre ellos, 440 están libres de triángulos, 148 son bosques de estrellas y 44 tienen grado máximo a lo sumo uno. Para la sección de $P_4$ de la figura 1, el script comprueba el criterio de los menores principales en 289 puntos racionales. En el punto medio del segmento que une los dos vectores de emparejamiento, el determinante vale $-1/4$ para cualquier elección de signos. [Script](../03_reproducibility/check_examples.py) · [Salida](../02_validation/examples.txt)
