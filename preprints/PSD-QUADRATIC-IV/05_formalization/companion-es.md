# Companion formal del Paper IV

## Asignación por bloques para imágenes semidefinidas dispersas: optimización racional y leyes de matchings de Poisson

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID: 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
Preprint 1.0 · 10 de diciembre de 2026  
[DOI: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) · [Repositorio](https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV)

**Clasificación MSC 2020.** Primarias 05C50, 90C22; secundarias 05C70, 60C05, 68V20.

**Palabras clave.** Matrices semidefinidas positivas dispersas; descomposición por bloques; optimización racional; leyes de matchings; cotas de Poisson; verificación formal.

## 1. Un principio común de asignación

El desarrollo formal construye una asignación finita y demuestra sus dos usos: seleccionar una matriz de correlación soportada para un objetivo cuadrático con signo y componer leyes de matching con marginales exactas y una cota de producto de Poisson. Sus datos son una familia finita de matrices o leyes locales y un presupuesto en cada vértice. La descomposición recursiva que proporciona estos datos a partir de un grafo arbitrario conserva su prueba en el manuscrito.

Sea $G$ un grafo simple finito sobre $V$, y sean $R^b\in\mathcal R(G)$ matrices de correlación soportadas dadas sobre el conjunto común de vértices, indexadas por un conjunto finito $\mathcal I$: son semidefinidas positivas, tienen diagonal uno y se anulan en las no aristas. Para números no negativos $\alpha_{vb}$ que satisfacen $\sum_b\alpha_{vb}\le1$, se eligen las etiquetas $C_v$ independientemente, con

$$
\Pr(C_v=b)=\alpha_{vb},\qquad
\Pr(C_v=\varnothing)=1-\sum_b\alpha_{vb}.
$$

Escribamos $D_b(C)=\operatorname{diag}(\mathbf1_{C_v=b})$ y $D_\varnothing(C)=\operatorname{diag}(\mathbf1_{C_v=\varnothing})$. Cada asignación produce una matriz de correlación soportada concreta

$$
\widehat R^{\,C}=D_\varnothing(C)+\sum_b D_b(C)R^bD_b(C)\in\mathcal R(G).
$$

La semidefinitud positiva se obtiene al aplicar las máscaras diagonales; las etiquetas disjuntas dan diagonal uno y preservan los ceros prescritos. Para $u,v$ distintos, la fuente deduce la esperanza exacta

$$
\mathbb E\bigl(\widehat R^{\,C}_{uv}\bigr)^2
=\sum_b\alpha_{ub}\alpha_{vb}(R^b_{uv})^2.
$$

Por consiguiente, para cualquier vector real de pesos sobre las aristas, alguna asignación tiene objetivo al menos igual al objetivo de este baricentro. Los pesos pueden tener cualquier signo.

Las mismas etiquetas componen leyes finitas de matching de Poisson dadas, con marginales locales $m^b_e$. Se muestrean las leyes locales de forma independiente y se conserva una arista de la pieza $b$ precisamente cuando ambos extremos eligieron $b$. Cada resultado es un matching, su marginal es

$$
\mu_{uv}=\sum_b\alpha_{ub}\alpha_{vb}m^b_{uv},
$$

y su ley satisface

$$
\mathbb E\prod_e(1+a_e\mathbf1_{e\in M})
\le\exp\left(\sum_e a_e\mu_e\right)\qquad(a_e\ge0).
$$

Los pesos de probabilidad finitos, la normalización, las marginales, el soporte y la desigualdad de producto se construyen en Lean. Para leyes locales con $m^b_e=\rho_b(R^b_e)^2$, el resultado conjunto para matrices y leyes es `GraphAllocation.supported_common_budget_principle`; las declaraciones separadas son `GraphAllocation.allocatedMatrix_supported`, `GraphAllocation.allocatedMatrix_barycenter`, `GraphAllocation.exists_supported_signed_selection` y `AllocationPrinciple.allocatedPoissonLaw`. Los nombres de declaraciones de este companion llevan el prefijo `UnifiedPSD.`, salvo las exportaciones generadas por Certo.

La aritmética de presupuestos también permite exponentes distintos en piezas distintas. Si $d_{vb}\ge0$, $\sum_b d_{vb}\le1$ y $r_b\ge2$, entonces

$$
\alpha_{vb}=d_{vb}^{\,r_b/2}\ge0,
\qquad \sum_b\alpha_{vb}\le1.
$$

Esto es `AllocationPrinciple.heterogeneous_rpow_budget`. El teorema escalar de presupuestos y la construcción con matrices dadas no suponen las identidades de localidad sobre grafos que ayudan a demostrar.

## 2. Construcciones locales de Gram y matching

Los módulos originales proporcionan las siguientes componentes, todas recompiladas con esta edición. Sus fuentes matemáticas permanecen intactas.

| Componente | Declaración representativa |
|---|---|
| Descomposición de Gram unitaria en un vértice de corte | `GramSplit.exists_unit_gram_cut_split` |
| Selección a partir de un baricentro finito | `DeterministicSelection.exists_linear_objective_ge_barycenter` |
| Composición finita de Poisson y soporte de matching | `MatchingGenerating.glueFinitePoissonLaw`; `MatchingGenerating.gluedState_matching` |
| Equivalencia de capacidades de pares en el cuadrado | `PoissonRankTwo.c4_poisson_iff_capacity` |
| Ley del cuadrado con factor $7/8$ y testigo de Gram óptimo | `C4Gram.c4_gram_seven_eighths_poisson`; `C4Gram.c4_sharp_gram_witness` |
| Ley del libro con factor $1/3$ para $r\ge2$ real | `BookPoisson.book_power_one_third_poisson` |

Los nuevos módulos de asignación conectan estas construcciones mediante indicadores explícitos de los extremos y la realización matricial de la Sección 1.

## 3. Dos valores escalares irracionales

### El gem

Definamos

$$
P(\lambda)=2\lambda^4+9\lambda^3+6\lambda^2+4\lambda-8,
\qquad
H(\lambda)=2+\lambda-\lambda^2+\frac{2\lambda^3}{(\lambda+2)^2}.
$$

Existe exactamente una raíz no negativa de $P$, y toda raíz así satisface

$$
\frac{13}{20}<\lambda<\frac23,
\qquad \frac94<H(\lambda)<\frac52,
\qquad H(\lambda)\notin\mathbb Q.
$$

La identidad de eliminación da $Q(H(\lambda))=0$ para

$$
Q(v)=4v^4+171v^3-1367v^2+3684v-3436.
$$

Si una raíz de $Q$ fuera racional, cuatro veces su valor sería entero, lo que excluye el intervalo indicado. La cota inferior se deduce directamente de la ecuación de $P$ y del intervalo de la raíz. Las declaraciones principales son `GemPolynomial.gem_polynomial_identity`, `GemPolynomial.gemQ_root_irrational`, `GemPositiveRoot.gemP_existsUnique_nonneg_root`, `GemPositiveRoot.gemP_nonneg_root_value_bracket` y `GemPositiveRoot.gemH_irrational_of_nonneg_root`.

### La casa

Pongamos

$$
h=\sqrt2,\qquad y=\frac{3h-4}{2},\qquad
t_*=h-1,\qquad V=20-12h.
$$

Para $0\le p,q\le1$ y $t\in\mathbb R$, escribamos

$$
D=p+q+pq,\qquad B=\sqrt{pq(1-p)(1-q)},
\qquad S(t,p,q)=3-pq-Dt^2+2Bt.
$$

La nueva prueba usa una sola identidad

$$
D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.
$$

Cuando $D>0$, su lado derecho prueba la cota superior. Cuando $D=0$, el dominio obliga a $p=q=0$ y $S=3<V$. El desarrollo formal demuestra que el máximo se alcanza, su irracionalidad y el caso completo de igualdad escalar:

$$
S(t,p,q)\le V,\qquad
S(t,p,q)=V\iff(p,q,t)=(y,y,t_*),
\qquad V\notin\mathbb Q.
$$

Estos enunciados son `HouseCertificate.house_global_sos`, `HouseCertificate.house_scalar_maximum_from_sos` y `HouseCertificate.house_scalar_equality_iff`, junto con `HouseScalar.houseV_irrational`. El teorema de igualdad se refiere a los tres parámetros escalares.

El módulo intacto `HouseScalar` también comprueba el testigo explícito de cinco vectores del manuscrito: las cinco normas unitarias, las cuatro ortogonalidades de no aristas y el valor del objetivo para $w_{14}=w_{23}=1$, $w_{34}=0$, $w_{12}=-1$, $w_{15}=w_{25}=2$. Las declaraciones son `house_coordinate_unit_norms`, `house_coordinate_nonedges` y `house_coordinate_objective` en ese módulo.

## 4. Certificados del pentágono y de anchura dos

El nuevo módulo `RetentionCertificates` demuestra las desigualdades polinómicas finitas usadas en los argumentos del pentágono y de $K_{2,m}$. Para cuatro coordenadas consecutivas del pentágono $a,b,c,d\ge0$, pongamos

$$
\begin{aligned}
x&=1-b-c,&u&=x-a(1-c),&v&=x-d(1-b),\\
F_4&=x-a(1-2c)-d(1-2b)+2ad.
\end{aligned}
$$

Bajo $x,u,v\ge0$, la fuente demuestra $F_4\ge0$ a partir de

$$
xF_4=uv+acv+bdu+ad(1-3bc),\qquad
1-3bc\ge\frac14.
$$

El caso $x=0$ se demuestra por separado y está incluido en `c5_four_edge_nonneg`; ese teorema no supone un denominador positivo.

Para índices cíclicos módulo cinco y $m=\sum_i z_i$, la holgura de soporte completo satisface la identidad

$$
\begin{aligned}
F_5&=1-m+2\sum_i z_i z_{i+2}\\
&=(m-1)^2+\sum_i z_i^2
+\sum_i(z_i+z_{i+1})\left(\frac12-z_i-z_{i+1}\right).
\end{aligned}
$$

Es no negativa cuando $z_i\ge0$ y cada suma de coordenadas adyacentes es a lo sumo $1/2$. Las declaraciones son `c5_full_support_sos` y `c5_full_support_nonneg`. Una expansión exacta de Bernstein separada demuestra el enunciado más fuerte sobre la caja, $F_5\ge0$ siempre que $0\le z_i\le1/2$, en `c5_half_cube_nonneg`.

Para la esquina de tres columnas del argumento de anchura dos, pongamos $A=a+U$ y $B=b+V$. La identidad

$$
1-A-B+2AB-2ab
=(1-A)(1-B)+(U-a)b+AV
$$

da una expresión no negativa bajo las condiciones de coordenadas no negativas y presupuestos de fila $A,B\le1$ y $U\ge a$. El caso simétrico intercambia las dos filas. Estos enunciados son `k2m_three_column_identity` y `k2m_three_column_nonneg`.

## 5. Conexión con los teoremas sobre grafos

El manuscrito proporciona la descomposición PSD recursiva por bloques y la normalización que producen las matrices y los presupuestos locales. A continuación demuestra la localidad de la racionalidad universal y la localidad exacta de la retención de Poisson. Esos enunciados recursivos sobre grafos quedan fuera del desarrollo Lean completado. El algoritmo de optimización racional, el criterio dual general de capacidades de pares, la curva de potencias del cuadrado, la clasificación de casos del pentágono y la esparsificación continua para $K_{2,m}$ también conservan sus pruebas en el manuscrito. La reducción espectral del gem y el acoplamiento diagonal y la reducción a ramas finitas de la casa identifican los óptimos de los grafos a partir de los certificados escalares anteriores.

Así, el nuevo teorema matricial formaliza la realización de una asignación dada, mientras que los argumentos sobre grafos establecen cuándo esos datos representan el problema original. El resultado de igualdad escalar para la casa no afirma la unicidad de su realización de Gram.

## Apéndice. Fuentes y reproducción

El directorio portable `source/` contiene el proyecto Lean completo, incluidos los once módulos matemáticos intactos del snapshot anterior y los nuevos módulos de asignación y certificados. El snapshot se describe en `source/SOURCE-MANIFEST.json`; las declaraciones inspeccionadas y la evidencia de compilación se registran en `source/declaration-manifest.json` y `source/build-receipt.json`. Estos archivos proporcionan los hashes de las fuentes y el alcance exacto de la auditoría sin requerir acceso al repositorio.

| Capa de fuentes | Declaraciones con nombre | Teoremas |
|---|---:|---:|
| Módulos matemáticos anteriores | 220 | 163 |
| Nuevos módulos de asignación y escalares | 36 | 29 |
| Identidades generadas por Certo | 3 | 3 |
| Total | **259** | **195** |

El entorno es Lean **4.35.0-rc3** con la revisión de Mathlib **c55e6e786f49471c72fbddbec5415808896aec1e**. Desde el directorio de este companion, se ejecuta

```sh
cd source
python3 rebuild_formal.py --lake /path/to/lake --get-cache
```

El script recompila todos los módulos del proyecto y repite la inspección de declaraciones y axiomas transitivos. El proyecto también puede inspeccionarse directamente en `source/lean/`. La compilación agregada y la auditoría de declaraciones pasaron. La unión de los cierres transitivos de axiomas contiene exactamente los tres axiomas lógicos estándar `propext`, `Classical.choice` y `Quot.sound`; las fuentes incluidas no contienen pruebas admitidas ni axiomas matemáticos propios.

Los nueve certificados exactos de Certo y sus nueve repeticiones de verificación exitosas están en `../03_reproducibility/certo/`. La ejecución usó **Certo 0.40.0**, commit **df0ec25**, esquema de certificado **5**. `CERTO-RECEIPT.json` registra las especificaciones, los comandos, los hashes y los resultados. Con un ejecutable compatible, se reproducen desde ese directorio mediante

```sh
python3 run_certo.py --certo /path/to/certo
```

Las tres identidades de ideales generadas también se incluyen como módulos Lean `HouseWeightedSos`, `C5FourEdge` y `C5FullSupport`. Sus desigualdades legibles y condiciones de dominio se demuestran en `HouseCertificate` y `RetentionCertificates`. Los controles simbólicos complementarios tienen registros separados. Ninguno de estos certificados polinómicos sustituye una reducción sobre grafos.

El snapshot histórico de fuentes del commit `e021d9a07d8877775e5d14f44e0266e578368bad` se conserva como referencia de procedencia. Esta edición proporciona un nuevo snapshot portable y evidencia de compilación nueva. El manuscrito y el companion forman el paquete de Preprint 1.0.
