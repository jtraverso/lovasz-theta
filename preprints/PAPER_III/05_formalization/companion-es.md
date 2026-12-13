# Complemento de formalización del Artículo III: certificados escalares del triángulo y los dos prismas

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo III · Preprint 1.0 · 8 de diciembre de 2026**  
**DOI:** 10.5281/zenodo.24989840 · [Edición en GitHub](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)  
**Repositorio:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## 1. Alcance de la formalización

El módulo `PaperIII.TriangleScalar` contiene nueve teoremas sobre los números reales. Demuestran la identidad polinómica para el triángulo afín de la sección 2, el máximo de la función cuadrática escalar de la sección 7.1 y las identidades del objetivo y del determinante de la matriz de Gram reconstruida. Los dos teoremas de `PaperIII.PrismThreshold` dan la cota escalar de la pérdida en el Apéndice A. El paso de una matriz de Gram a una realización en el grafo, la clasificación de las imágenes, el algoritmo de optimización y los teoremas de complejidad se demuestran en el [manuscrito](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-es.pdf). El Artículo II aporta la formalización anterior de la identidad con el politopo de emparejamientos.

Una vez fijado $t=R_{23}$, el cambio de variable $s^2=a^2+b^2+2abt$ reduce el problema a maximizar $s+qs^2$ más una constante, con $q=c/(2ab)$ cuando $ab\ne0$. Los extremos del intervalo son $|a-b|$ y $|a+b|$, ordenados de menor a mayor. Para $q\ge0$ la función crece en este intervalo. Para $q<0$ el máximo se alcanza en el punto del intervalo más próximo a $-1/(2q)$. La expresión $\min(u,\max(l,-1/(2q)))$ cubre los dos extremos y el punto estacionario interior.

## 2. Declaraciones y salida axiomática

Para cada una de las once declaraciones del espacio de nombres `PSDPowered`, Lean devuelve exactamente `propext`, `Classical.choice` y `Quot.sound`. Las transcripciones del compilador corresponden al [triángulo](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/axiom-audit-9.txt) y a los [prismas](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/axiom-audit-2.txt).

| Declaración | Contenido matemático |
|---|---|
| `bestS_mem` | El punto elegido pertenece al intervalo. |
| `score_mono_nonneg` | La función es no decreciente en el semieje positivo cuando $q\ge0$. |
| `score_center_diff` | La diferencia respecto del valor en un punto estacionario es $q(s-t)^2$. |
| `clamp_sq_dist` | La proyección sobre el intervalo minimiza la distancia cuadrática al centro. |
| `bestS_max` | El punto elegido maximiza la función en un intervalo no negativo. |
| `stationary_value` | La sustitución da el valor de (7.3) cuando $abc\ne0$. |
| `affine_triangle_det` | El desarrollo da el determinante de (2.5). |
| `reconstructed_objective` | Para $s\ne0$, (7.4) alcanza $s+ct$. |
| `reconstructed_det_zero` | Para $s\ne0$, el determinante reconstruido de orden tres se anula. |
| `prism_weighted_bound` | La forma cuadrática del Apéndice A es a lo sumo $8126/945$ veces la pérdida total. |
| `prism_threshold` | Con pérdida total a lo sumo $5/43$, la comparación escalar de los ángulos es estricta. |

Las pruebas de orden aplican `linarith` y `nlinarith` después de indicar los productos no negativos pertinentes. Para las identidades polinómicas se usa `ring`. En la reconstrucción, `field_simp` elimina primero un denominador no nulo. La construcción de Gram en el plano comprueba además los menores de orden dos mediante los vectores unitarios explícitos del manuscrito.

## 3. Fuentes y reproducción

El proyecto congelado utiliza Lean 4.35.0-rc3 y la revisión `c55e6e786f49471c72fbddbec5415808896aec1e` de mathlib. El [manifiesto de cinco archivos](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/FROZEN-LEAN-SHA256.txt) identifica el [módulo del triángulo](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/05_formalization/lean/PaperIII/TriangleScalar.lean), el [módulo de los prismas](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/05_formalization/lean/PaperIII/PrismThreshold.lean) y la configuración de compilación compartida. La revisión de la fuente completa es `93d1d95605082016ca1b760bdb6ece9fcac1351c`. Los comandos se ejecutan desde el directorio del proyecto Lean.

```sh
lake exe cache get
lake build PaperIII.TriangleScalar PaperIII.PrismThreshold
lake env lean -DwarningAsError=true PaperIII/TriangleScalar.lean
lake env lean -DwarningAsError=true PaperIII/PrismThreshold.lean
```

Ambos módulos compilaron con las advertencias tratadas como errores. El núcleo volvió a verificar cada uno desde un entorno vacío. El verificador independiente `lean4lean` aceptó las exportaciones con todas sus dependencias, 6.717 declaraciones para el triángulo y 6.450 para los prismas. El [registro de verificación](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/formal-freeze.json) identifica fuentes y comprobantes.

## 4. Comprobaciones algebraicas independientes

CERTO comprueba tres identidades polinómicas desarrollando cofactores explícitos. Cubren el determinante de la matriz de Gram reconstruida, el valor objetivo reconstruido y la pérdida exacta para los pesos $(1,1,-1)$. Para esos pesos el mejor estado que ocupa el triángulo completo tiene valor $5/4$. Una vez optimizado el primer vector, la diferencia respecto de $5/4$ es exactamente $(s-1)^2/4$.

Una cuarta especificación comprueba la condición de extremo en un intervalo general. Si $q\ge0$ y $l<u$, el extremo superior maximiza la función exactamente cuando $1+q(l+u)\ge0$. En efecto, la diferencia entre sus valores en $u$ y en $s$ es $(u-s)(1+q(u+s))$. El segundo factor es mínimo en $s=l$ y la comparación con ese extremo da también la necesidad. Si el intervalo consta de un solo punto, la afirmación es inmediata. La hipótesis $l\ge0$ utilizada para el triángulo es suficiente. CERTO volvió a comprobar tanto el certificado de la desigualdad como la auditoría que proporciona un contraejemplo racional al retirar por turno cada una de las cuatro hipótesis. Las [especificaciones y los registros de verificación](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/03_reproducibility/certo/README.md) precisan el alcance de los cinco certificados.

Seis especificaciones de CERTO verifican las desigualdades de un prisma, la cota para el ángulo tras dos prismas y el paso del número de aristas monocromáticas a la pérdida relativa. Una de ellas da un certificado racional exacto de la cota $1/585$. La comprobación simbólica de los seis vectores verifica las relaciones del núcleo y la dimensión del espacio generado por los productos exteriores de la Proposición 2.4. Los argumentos geométricos y combinatorios se desarrollan en el manuscrito. [Especificaciones y comprobantes](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/03_reproducibility/certo-prisms/README.md)
