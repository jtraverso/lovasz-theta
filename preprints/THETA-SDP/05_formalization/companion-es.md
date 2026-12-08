# Complemento formal de *Completación semidefinida positiva robusta: reservas compatibles y dualidad con óptimo alcanzado en Lean*

**Juan Pablo Traverso Gianini · Artículo I · Preprint 1.0.1 · 8 de diciembre de 2026**

DOI: [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117).

## 1. Alcance y verificación

El desarrollo en Lean demuestra que se alcanza el óptimo dual en programas cónicos y matriciales, aplica el resultado a theta y Max-Cut y establece criterios duales para los presupuestos adaptativo y reservado de completación semidefinida positiva. También comprueba las hipótesis y construcciones que dan los valores exactos en bosques, grafos split completos y grafos bipartitos con dos vértices en una de las partes. Las secciones y los teoremas citados a continuación corresponden al Artículo I. La Tabla 1 identifica las 153 declaraciones auditadas.

El código verificado corresponde al commit `33586aeee4a7133917566e8211d2c3f6302a6051`, con Lean 4.36.0 [1] y mathlib [2] en `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. En la ejecución pública se completaron la compilación de la biblioteca y las 153 consultas de axiomas. La transcripción registra la lista exacta `[propext, Classical.choice, Quot.sound]` para cada declaración. Son, respectivamente, la extensionalidad proposicional, la elección clásica y el principio que identifica en el cociente a los representantes relacionados. El número de apariciones de `sorryAx` en estas listas de dependencias es cero. [Código congelado][source] · [Ejecución de verificación][ci] · [Consultas de axiomas][queries] · [Resultados registrados][out]

### De la separación a los certificados dispersos

El argumento del hiperplano de apoyo del Lema 2.1 utiliza `geometric_hahn_banach_of_nonempty_interior_point` de mathlib. En el Teorema 2.2, el caso de supremo finito corresponde a `conic_exists_support_sup` y `attained_conic_dual_of_local_lift_sup`. Para el Teorema 2.3, `conic_slater_local_lift` construye las perturbaciones en la imagen de la aplicación que define las igualdades. Así se admiten coordenadas de igualdad redundantes. El argumento de separación y la extensión del funcional dan `conic_slater_dual_bddAbove`. [Teorema del hiperplano de apoyo en mathlib][sep]

La versión matricial con supremo finito es `attained_matrix_slater_bddAbove` (Teorema 1.1). Bajo la hipótesis de compacidad, `attained_matrix_slater` da además un óptimo primal. Sus aplicaciones a grafos y al elíptopo dan los Corolarios 4.1 y 5.1. El criterio normalizado de rango uno utiliza $vv^T/(v^Tv)$ para $v\ne0$. El objetivo laplaciano ponderado de `maxCut_sdp_attained` admite pesos reales simétricos arbitrarios. La interpretación mediante cortes en §5 utiliza pesos no negativos.

Una segunda demostración del certificado de theta aplica separación directamente en las coordenadas del grafo. Una caja de radio $1/n^2$ alrededor del punto factible de traza uno y una cota inferior común $L$ para el objetivo dan un funcional de apoyo $(\ell,\beta)$ con $\beta>0$. Si $H$ representa sus coordenadas de arista, la matriz $Y=-(H+H^T)/(2\beta)$ tiene el soporte prescrito. El criterio de rango uno da la factibilidad dual. Las declaraciones auditadas son `exists_weighted_edge_support` y `exists_matrix_dual_certificate`. La aplicación que define las igualdades del programa theta utiliza las dos orientaciones de cada arista.

### Cajas de perturbación y reservas compatibles

El criterio diagonal de intervalos (6.3) es `robust_diagonal_center_psd_iff`. La cota local para los multiplicadores del Teorema 6.4 es `edge_dual_l1_bound_local`. Las declaraciones que corresponden a la Proposición 6.5 dan las estimaciones por entrada y por media geométrica, junto con la cota global resultante. La comparación espectral y la implicación de que la igualdad exige regularidad son `twice_edges_le_card_spectralRadius` y `regular_of_twice_edges_eq_card_spectralRadius`. El recíproco se obtiene del argumento del grado máximo de §6.3. El Corolario 6.7 aplica las cotas a theta.

En el Teorema 7.1, `weighted_diagonal_box_budget_iff` y `diagonal_box_reserve_budget_iff` dan los umbrales exactos, y `weighted_laplacian_psd` aporta la matriz que los alcanza. El caso de igualdad corresponde a `diagonal_center_eq_rows_of_full_budget`. El Corolario 7.2 da el radio óptimo para el grafo. En el Teorema 7.3, `star_completion_fixed_diagonal` construye una completación con la diagonal elegida y `star_fixed_diagonal_box_completion_iff` caracteriza la caja completa. Las declaraciones `star_row_completion_iff` y `star_box_completion_iff` permiten variar la diagonal. La fórmula (7.9) se obtiene tomando la raíz cuadrada positiva en `uniform_star_completion_iff`.

El Lema 8.1 acota la suma de cuadrados de una fila sobre una vecindad independiente. La desigualdad de cubiertas fraccionales del Corolario 8.3 resulta de sumar las estimaciones por fila. En el Teorema 9.1, `indexed_star_reserve_compose` suma matrices locales compatibles. Las aplicaciones a grafos y a cubiertas fraccionales son `triangleFree_star_box_completion` y `fractional_cover_to_star_split`. Junto con el criterio del presupuesto adaptativo, `theta_dual_l1_star_split` da (10.4).

### Presupuestos exactos y clases de grafos

El criterio adaptativo (Teorema 10.1) es `free_completion_budget_iff_sparse_l1`. Para una diagonal fija, `fixed_partial_completion_iff` comprueba una solicitud individual y `reserved_diagonal_iff_sparse_psd` caracteriza la caja completa de solicitudes de arista (Teorema 10.2). El caso de los bosques corresponde a `forest_weighted_reserve` y `forest_reserved_iff_adaptive`.

Para el resultado sobre grafos cordales (Corolario 11.2), la hipótesis formal es la eliminación simplicial en subgrafos inducidos. El pivote semidefinido positivo, el criterio de positividad del producto interno por cliques y el teorema de completación dan `elimination_weighted_reserve` y `elimination_reserved_iff_adaptive`. La declaración `simplicialElimination_of_order` parte de un orden de eliminación perfecto, y `split_simplicialElimination` proporciona la hipótesis para los grafos split. El paso de la cordalidad a la existencia de tal orden utiliza el teorema clásico sobre clases de grafos. Su demostración registrada por separado en Lean [7] utiliza otra versión de las herramientas. Los enunciados con traza positiva cubren los presupuestos positivos. Para un grafo sin aristas o una envolvente nula, una completación directa da presupuesto cero.

En la Proposición 11.3, `diagonal_sub_ones_psd_iff` demuestra el criterio matricial y `elimination_reserved_diagonal_iff_reciprocals` lo aplica a las cliques. El cambio de variables y la minimización sobre la parte independiente corresponden a `reciprocal_diagonal_change` y `split_profile_leaf_minimum`. El manuscrito identifica las cliques maximales de una partición split. Para la Proposición 11.4, el código utiliza los certificados directos `completeSplit_negative_trace_lower` y `completeSplit_reserved_upper` para las cotas inferior y superior.

En el Teorema 11.5, el grafo con dos vértices en una parte se representa por el bloque cruzado sobre `Bool ⊕ J`. Las declaraciones `twoHub_pattern_trace_lower` y `twoHub_pattern_attains_cost` dan el costo exacto de un vértice de la caja de signos. El umbral adaptativo `twoHub_adaptive_exact` utiliza una cota superior para la traza. Al añadir masa diagonal no negativa se obtiene la versión con traza prescrita del manuscrito. El umbral con diagonal común es `twoHub_reserved_exact`. La separación estricta para un número impar de hojas es `twoHubCost_lt_reserve_iff_odd`. La construcción general de la cota superior bipartita es `bipartite_reserved_upper`.

El manuscrito demuestra las identidades generales con las normas nuclear y max y con los números de inclusión de conos, el criterio de Hadamard parcial y su obstrucción aritmética (§11.3), y la fórmula de los ciclos (§11.4). Los resultados auxiliares de optimización y existencia del mínimo se justifican mediante los argumentos del manuscrito. La Tabla 1 delimita el alcance de la auditoría de Lean.

## 2. Índice de declaraciones auditadas

Todos los nombres pertenecen al espacio de nombres `ThetaSDP`. En la última columna, $\mathcal A_0$ representa la lista exacta `[propext, Classical.choice, Quot.sound]`. El nombre completo `ThetaSDP.exists_dual_certificate` distingue el teorema sobre grafos del que figura con el mismo nombre corto en la biblioteca de Mu [3].

| Enunciado o ingrediente | Declaraciones de Lean | Axiomas |
|---|---|---|
| Cota por entrada y compacidad con traza uno | `entry_mem_Icc`, `feasible_isCompact` | $\mathcal A_0$ |
| Óptimo primal de theta y certificados superiores | `exists_theta_maximizer`, `theta_le_of_majorant` | $\mathcal A_0$ |
| Hiperplano de apoyo no degenerado | `support_positive_objective` | $\mathcal A_0$ |
| Perturbación semidefinida positiva uniforme | `psd_diagonal_add_of_entry_bound` | $\mathcal A_0$ |
| Hipógrafo original de theta | `box_mem_hypograph`, `exists_edge_support` | $\mathcal A_0$ |
| Criterio de rango uno con traza uno | `psd_of_nonneg_on_trace_one` | $\mathcal A_0$ |
| Primera demostración del logro del óptimo dual de theta | `ThetaSDP.exists_dual_certificate` | $\mathcal A_0$ |
| Matriz de unos y cotas de cardinalidad | `posSemidef_allOnes`, `objective_allOnes`, `theta_le_card` | $\mathcal A_0$ |
| Objetivo general en grafos, óptimo primal y funcional de apoyo | `exists_matrixOpt_maximizer`, `exists_weighted_edge_support` | $\mathcal A_0$ |
| Objetivo general en grafos, primera prueba de dualidad | `matrixOpt_le_of_dual_certificate`, `exists_matrix_dual_certificate`, `matrixOpt_isLeast_dual` | $\mathcal A_0$ |
| Especialización a theta | `matrixOpt_allOnes` | $\mathcal A_0$ |
| Criterios para intervalos y cajas de aristas | `robust_diagonal_psd_iff`, `edge_box_psd_iff` | $\mathcal A_0$ |
| Soporte del hipógrafo cónico y levantamiento local | `conic_exists_support`, `attained_conic_dual_of_local_lift` | $\mathcal A_0$ |
| Teorema de Slater para aplicaciones de igualdad sobreyectivas y generales | `attained_conic_dual_surjective`, `attained_conic_dual` | $\mathcal A_0$ |
| Cota del funcional de apoyo normalizado | `normalized_support_l1_bound` | $\mathcal A_0$ |
| Margen definido positivo e interior | `posDef_has_scalar_margin`, `posDef_mem_symmetricPSD_interior` | $\mathcal A_0$ |
| Adjunto matricial y logro del óptimo bajo Slater | `matrixAdjoint_pairing`, `attained_matrix_slater` | $\mathcal A_0$ |
| Compacidad del elíptopo y dualidad de la diagonal | `elliptope_isCompact`, `elliptope_attained_dual` | $\mathcal A_0$ |
| Relajación de Max-Cut | `maxCut_sdp_attained` | $\mathcal A_0$ |
| Cotas para los coeficientes duales | `optimal_multiplier_l1_of_box`, `edge_dual_l1_bound`, `exists_theta_dual_l1_bound` | $\mathcal A_0$ |
| Igualdades del grafo y compacidad | `graphEqualities_iff`, `graph_symmetric_feasible_isCompact` | $\mathcal A_0$ |
| Dualidad en grafos a partir de Slater | `graph_dual_via_slater` | $\mathcal A_0$ |
| Desplazamiento espectral y criterio de intervalos | `scalar_sub_smul_psd_iff`, `nonneg_envelope_psd_iff_radius` | $\mathcal A_0$ |
| Positividad del radio espectral del grafo | `graphSpectralRadius_pos_of_edge` | $\mathcal A_0$ |
| Caja espectral exacta y radio | `edge_box_psd_iff_spectralRadius`, `edge_box_sharp_radius` | $\mathcal A_0$ |
| Cota espectral para el certificado de theta | `exists_theta_dual_spectral_bound` | $\mathcal A_0$ |
| Cota semidefinida positiva por entrada y estimación dual | `psd_abs_entry_le_diag_mean`, `edge_dual_abs_entry_le` | $\mathcal A_0$ |
| Cota inferior global del objetivo y corrección semidefinida positiva | `edgeCorrection_psd_of_global_lower`, `edgeCorrection_abs_le_of_global_lower` | $\mathcal A_0$ |
| Recuento de aristas orientadas y cota global de la norma | `supported_l1_le_edge_count`, `edge_dual_l1_bound_global_elementary` | $\mathcal A_0$ |
| Cotas elementales para el certificado de theta | `theta_dual_l1_edge_count`, `exists_theta_dual_edge_count_bound` | $\mathcal A_0$ |
| Comparación espectral con el grado medio y caso de igualdad | `twice_edges_le_card_spectralRadius`, `regular_of_twice_edges_eq_card_spectralRadius`, `global_elementary_le_spectral` | $\mathcal A_0$ |
| Estimación local de la perturbación del grafo | `edge_dual_l1_bound_local` | $\mathcal A_0$ |
| Funcional de apoyo y dualidad local con supremo finito | `conic_exists_support_sup`, `attained_conic_dual_of_local_lift_sup` | $\mathcal A_0$ |
| Levantamiento en la imagen de dimensión finita y Slater cónico | `conic_slater_local_lift`, `conic_slater_dual_sup`, `conic_slater_dual_bddAbove` | $\mathcal A_0$ |
| Slater matricial con supremo finito | `attained_matrix_slater_bddAbove` | $\mathcal A_0$ |
| Criterio general de intervalos con centro diagonal | `robust_diagonal_center_psd_iff` | $\mathcal A_0$ |
| Laplaciano ponderado y presupuesto diagonal exacto | `weighted_laplacian_psd`, `weighted_diagonal_box_budget_iff`, `diagonal_center_eq_rows_of_full_budget` | $\mathcal A_0$ |
| Radio óptimo del grafo y comparación | `graph_adaptive_box_iff`, `graph_adaptive_sharp_radius`, `scalar_radius_le_adaptive_radius` | $\mathcal A_0$ |
| Cotas cuadráticas y geométricas por entrada | `psd_entry_sq_le_diag_product`, `psd_abs_entry_le_diag_geom`, `diag_geom_le_diag_mean`, `edge_dual_abs_entry_geometric` | $\mathcal A_0$ |
| Estimaciones por fila sobre vecindades independientes | `sparse_psd_row_sq_le`, `sparse_psd_row_l1_le`, `sparse_psd_l1_le_sqrt_degrees`, `theta_dual_l1_triangleFree` | $\mathcal A_0$ |
| Estimaciones por cubiertas fraccionales de vértices | `supported_symm_l1_le_fractional_cover`, `theta_dual_l1_fractional_cover` | $\mathcal A_0$ |
| Presupuesto de traza con reserva diagonal prescrita | `diagonal_box_reserve_budget_iff` | $\mathcal A_0$ |
| Traza de una estrella y completación con diagonal libre | `star_row_trace_sq_bound`, `star_row_completion_iff`, `star_box_completion_iff`, `uniform_star_completion_iff` | $\mathcal A_0$ |
| Completación con diagonal fijada antes de la solicitud | `star_completion_fixed_diagonal`, `star_fixed_diagonal_box_completion_iff` | $\mathcal A_0$ |
| Costo de las reservas compatibles y matrices locales | `starReserveDiag_sum`, `starReserveDiag_optimal_cost`, `compatible_star_patch`, `psd_sum_patches` | $\mathcal A_0$ |
| Composición y reparto de aristas | `compatible_star_reserve_compose`, `compatible_star_box_completion`, `triangleFree_star_box_completion` | $\mathcal A_0$ |
| Completación y cotas de normas dispersas | `correction_l1_of_unit_completion`, `compatible_split_dual_l1`, `triangleFree_split_dual_l1`, `theta_dual_l1_star_split` | $\mathcal A_0$ |
| Matrices locales indexadas y comparación con la programación lineal | `indexed_star_reserve_compose`, `fractional_cover_to_star_split` | $\mathcal A_0$ |
| Proyección adaptativa y polaridad | `completionProjection_compact`, `completionProjection_convex`, `completionMask_functional_pairing`, `free_completion_budget_iff_sparse_l1` | $\mathcal A_0$ |
| Proyección con diagonal fija y polaridad | `completionDiagProjection_compact`, `completionDiagProjection_convex`, `completionDiagMask_functional_pairing`, `fixed_partial_completion_iff`, `supported_pairing_diag_edges`, `reserved_diagonal_iff_sparse_psd` | $\mathcal A_0$ |
| Correlaciones para aristas puente de un bosque | `bridge_cut_sign`, `bridge_correlation_patch`, `psd_entry_product`, `forest_unit_correlation` | $\mathcal A_0$ |
| Reservas ponderadas en bosques | `forest_weighted_reserve`, `forest_reserved_iff_adaptive` | $\mathcal A_0$ |
| Traza exacta de un vértice de la caja con dos centros | `twoHub_partition`, `twice_sqrt_le_half_add`, `twoHub_pattern_trace_lower`, `twoHub_type_patch`, `twoHub_pattern_attains_cost` | $\mathcal A_0$ |
| Caja convexa y costo de una partición equilibrada | `unit_box_of_corners`, `twoHubCost_le_balanced`, `sign_switch_psd`, `twoHub_sign_completion_upper`, `twoHubCompletionSet_convex`, `twoHub_adaptive_upper`, `twoHub_adaptive_exact_of_balanced` | $\mathcal A_0$ |
| Reserva común en grafos bipartitos | `bipartite_reserved_upper`, `twoHub_mixed_pair_budget`, `twoHub_reserved_lower`, `twoHub_reserved_exact` | $\mathcal A_0$ |
| Umbral adaptativo exacto y paridad | `exists_twoHub_balanced_partition`, `twoHub_adaptive_exact`, `twoHubCost_le_reserve`, `twoHubCost_eq_reserve_iff_even`, `twoHubCost_lt_reserve_iff_odd` | $\mathcal A_0$ |
| Pivote semidefinido positivo disperso y criterios por cliques | `psd_pivot_residual`, `clique_vector_pairing_nonneg`, `sparse_psd_pairing_of_cliques` | $\mathcal A_0$ |
| Completación bajo eliminación simplicial | `partial_completion_of_cliques`, `elimination_weighted_reserve`, `simplicialElimination_of_order` | $\mathcal A_0$ |
| Criterio matricial recíproco y cotas para grafos split completos | `diagonal_sub_ones_psd_iff`, `completeSplit_negative_trace_lower`, `completeSplit_reserved_upper` | $\mathcal A_0$ |
| Eliminación en grafos split y presupuesto recíproco en cliques | `split_simplicialElimination`, `elimination_reserved_iff_adaptive`, `elimination_reserved_diagonal_iff_reciprocals` | $\mathcal A_0$ |
| Costo recíproco en la parte independiente y cambio de coordenadas | `reciprocal_leaf_cost_lower`, `reciprocal_leaf_cost_attained`, `split_profile_leaf_minimum`, `reciprocal_diagonal_change` | $\mathcal A_0$ |

*Tabla 1. Declaraciones auditadas y axiomas de los que dependen.*

## 3. Reproducción

Una copia del código congelado se compila con la versión de Lean indicada en `lean-toolchain`. Los siguientes comandos compilan la biblioteca e imprimen las dependencias axiomáticas de las declaraciones.

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git theta-sdp
cd theta-sdp
git checkout --detach 33586aeee4a7133917566e8211d2c3f6302a6051
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

El archivo de auditoría importa los módulos y ejecuta las 153 consultas individuales `#print axioms`. El flujo de verificación cuenta las declaraciones y comprueba que cada lista de dependencias esté contenida en el conjunto de los tres axiomas clásicos. Las listas exactas de la Tabla 1 proceden de la salida impresa. La distribución del Artículo I incluye la transcripción en `04_integrity/axiom-audit-153.txt`.

## 4. Atribución y desarrollos relacionados

Mu [3] obtiene certificados para cada $t>\vartheta(G)$ en `approx_dual` y extrae una subsucesión convergente en `exists_dual_certificate`. La construcción auditada en este complemento utiliza un funcional de apoyo en el óptimo. Qatlib [4] formaliza la existencia del óptimo dual para programas semidefinidos hermíticos complejos que satisfacen la condición primal de Slater y tienen supremo finito. Chen [5] trata desigualdades cónicas bajo la condición de Slater generalizada con filas de igualdad afines linealmente independientes. El teorema cónico real del Artículo I admite filas de igualdad redundantes mediante un levantamiento de perturbaciones en la imagen de la aplicación de restricciones.

Una formalización anterior verifica la cota ortonormal de theta y la capacidad del pentágono [6]. El desarrollo sobre grafos de Mycielski generalizados utiliza la especialización de theta correspondiente a la revisión `a5cacd7` para las coloraciones vectoriales estrictas. Su ejecución de verificación comprobó 76 declaraciones. Las 153 declaraciones de la Tabla 1 pertenecen al código congelado del Artículo I. [Código de Mycielski][myc] · [Verificación de Mycielski][myc-ci]

## Referencias

1. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, LNCS 12699, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

2. The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

3. J. Mu. *LovaszTheta*. Lean library, revision 37019ecfa2c34ce22c8a9fe9f54e97efb01c71df. [Duality.lean](https://github.com/jinshanmu/LovaszTheta/blob/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df/Lean/LovaszTheta/Duality.lean#L129-L277).

4. Qatlib project. Semidefinite duality and diamond norm optimization. Lean library documentation, module `Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality`, especially `Program.primalSlater_dual_attained`. [Documentation](https://quantum-atlas-ai.github.io/qatlib/docs/Qatlib/Concepts/SdpDuality/StrongDuality/SdpDuality.html) (accessed December 8, 2026).

5. S. Chen. Conic strong duality under generalized Slater. Prove2Me, August 13, 2026, declaration `ConvexOptimization.conic_slater_strong_duality`. [Formalization](https://prove2.me/theorems/78641e60-4f5b-4ab6-bcc6-786f0c71b904).

6. J. P. Traverso Gianini. *Lovász's bound on the Shannon capacity*. Lean formalization, 2026. [Source](https://github.com/jtraverso/lovasz-theta/tree/2d506b5abca378d9133b5e3f1264a5316843c9a7).

7. J. P. Traverso Gianini. *Chordal, split, threshold and cograph structure*. Lean formalization of the classical graph-class results, 2026. [Source revision ed65dcd](https://github.com/jtraverso/chordal-split-threshold-graphs/tree/ed65dcdc7339767d3e8e412420abbf54eae65ddb) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000006&version=1).

[source]: https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051
[ci]: https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891
[queries]: https://github.com/jtraverso/lovasz-theta/blob/33586aeee4a7133917566e8211d2c3f6302a6051/ThetaSDP/Audit.lean
[out]: https://github.com/jtraverso/lovasz-theta/blob/a2b0e9829f60a3977a6f81e5345c3687c117d8b6/preprints/THETA-SDP/04_integrity/axiom-audit-153.txt
[sep]: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192
[myc]: https://github.com/jtraverso/generalized-mycielski-theta/tree/f0464861030c54f1021b1955b4e84526e2f72be9
[myc-ci]: https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942
