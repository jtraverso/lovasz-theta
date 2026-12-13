# Asignación por bloques para imágenes semidefinidas dispersas: optimización racional y leyes de matchings de Poisson

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID: 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
**Paper IV de Completación semidefinida positiva y optimización en grafos**  
Edición de cierre formal · 11 de diciembre de 2026  
[DOI: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093) · [Repositorio](https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV)

**Clasificación MSC 2020.** Primarias 05C50, 90C22; secundarias 05C70, 60C05, 68V20.

**Palabras clave.** Matrices semidefinidas positivas dispersas; descomposición por bloques; optimización racional; leyes de matchings; cotas de Poisson; verificación formal.

## Resumen

Las asignaciones independientes por vértice transfieren información local sobre imágenes semidefinidas dispersas entre los bloques de un grafo. Sus primeros momentos preservan en esperanza los objetivos cuadráticos con signo, mientras que sus momentos sobre matchings componen leyes de probabilidad con marginales exactas y una cota de producto de Poisson. Se obtienen dos resultados de localidad: la racionalidad universal equivale a la racionalidad universal de cada bloque, y el factor óptimo de retención de Poisson es el mínimo de los factores de los bloques, con una descripción exacta como producto cuando los exponentes difieren entre bloques. El enunciado aritmético recoge una consecuencia de la identidad de asignación por bloques del Paper III. Un oráculo exacto para libros permite entonces optimizar racionalmente en tiempo polinomial cuando cada bloque es un libro o es libre de triángulos, y caracteriza la racionalidad universal en grafos cordales. La casa tiene un óptimo con pesos enteros de $20-12\sqrt2$, lo que muestra que excluir $K_4$ y gems inducidos no basta fuera de la clase cordal. Un criterio finito para número de matching a lo sumo dos determina la curva de retención del cuadrado, desde $7/8$ hasta la retención completa en un exponente aproximadamente igual a $2.458$, y también da las curvas exactas de $C_5$ y $K_{2,m}$. Existe un umbral finito de retención completa precisamente para los grafos libres de triángulos, y siempre es a lo sumo cuatro. Un companion en Lean verifica los resultados demostrados, incluidos los teoremas de localidad sobre grafos y el optimizador exacto con una cota polinomial de tiempo binario.

## 1. Introducción

Al ensamblar coordenadas semidefinidas dispersas entre los bloques de un grafo surgen dos preguntas. ¿Puede optimizarse exactamente un objetivo cuadrático racional, y qué fracción de un vector de coordenadas elevadas a potencias puede conservarse como las marginales de una ley de matching que satisfaga una cota de producto de Poisson? Ambas preguntas usan los presupuestos por vértice que proporciona la descomposición PSD por bloques. Las elecciones independientes en los vértices convierten esos presupuestos en una asignación finita: sus primeros momentos preservan en esperanza los objetivos con signo, mientras que sus momentos sobre matchings componen leyes locales de probabilidad. Este artículo desarrolla los cálculos por bloques que se obtienen de esa construcción. Los libros determinan la frontera de racionalidad cordal, mientras que el cuadrado determina una curva exacta de retención. La casa proporciona otra obstrucción irracional, y las propuestas recíprocas por vértice caracterizan cuándo es posible la retención completa en un exponente finito.

Sea $G$ un grafo simple finito. Se utiliza el conjunto normalizado de correcciones dispersas de los Papers II y III:

$$
\begin{aligned}
\mathcal C(G)=\{Y=Y^T:{}&I+Y\succeq0,\ Y_{ii}=0,\\
&Y_{ij}=0\text{ for distinct nonadjacent }i,j\}.
\end{aligned}
$$

Escribamos $\mathcal R(G)=I+\mathcal C(G)$ para las matrices de correlación asociadas con diagonal unitaria. Así, $R=I+Y$ y $R_e=Y_e$ en cada arista. Para $r>0$, las imágenes por potencias conservan la notación de los artículos anteriores:

$$
\begin{aligned}
\mathcal Q_r(G)&=\{(|Y_e|^r)_{e\in E(G)}:Y\in\mathcal C(G)\}\\
&=\{(|R_e|^r)_{e\in E(G)}:R\in\mathcal R(G)\}.
\end{aligned}
$$

Escribamos $\mathcal H_r(G)=\operatorname{conv}\mathcal Q_r(G)$ y

$$
\Phi_G(w)=\max_{R\in\mathcal R(G)}\sum_{e\in E(G)}w_eR_e^2.
$$

Se dice que $G$ es universalmente racional si $\Phi_G(w)$ es racional para todo vector racional de pesos de aristas $w$.

El grafo de soporte especifica las entradas nulas: un peso cero en el objetivo no elimina una arista. En todo el artículo, un bloque es un bloque del grafo que contiene al menos una arista. Cada puente es un bloque $K_2$, y los vértices aislados se omiten de la familia de bloques $\mathcal B(G)$. Un libro es $B_m=K_2\vee\overline K_m$: sus dos vértices adyacentes son sus centros y sus vértices independientes son sus hojas. Por tanto, $B_0=K_2$.

Las matrices de $\mathcal R(G)$ son precisamente las matrices de Gram de representaciones ortonormales de $G$ según la convención de Lovász [13] y de Lovász, Saks y Schrijver [14]: los vectores representantes tienen longitud unitaria, y los vértices distintos no adyacentes reciben vectores ortogonales. La dimensión del espacio ambiente no está restringida, y los vértices adyacentes también pueden recibir vectores ortogonales. Esta condición de ceros prescritos sitúa las construcciones de Gram en la teoría clásica de representaciones ortogonales.

Un vector $z\ge0$ es admisible para Poisson si existe una ley sobre matchings $M$ que satisface

$$
\Pr(e\in M)=z_e,\qquad
Z_M(a):=\mathbb E\prod_e(1+a_e\mathbf1_{e\in M})
\le\exp\left(\sum_ez_ea_e\right)
\quad(a\ge0).\tag{1.1}
$$

Sea $\kappa_r(G)$ el mayor $t\in[0,1]$ tal que $tx$ es admisible de Poisson para todo $x\in\mathcal Q_r(G)$. El Lema 2.5 demuestra que este factor máximo existe. Los dos usos de la asignación dan los siguientes resultados de localidad.

**Teorema principal A (dos resultados de localidad por bloques; Proposición 2.7 y Teorema 2.8).** Un grafo es universalmente racional si y solo si todos sus bloques son universalmente racionales. Para exponentes reales arbitrarios $r_B\ge2$, los factores de retención por bloques universalmente admisibles son exactamente

$$
\prod_{B\in\mathcal B(G)}[0,\kappa_{r_B}(B)].
$$

En particular, $\kappa_r(G)=\min_B\kappa_r(B)$ para un exponente común $r\ge2$, con valor uno para un grafo sin aristas. La equivalencia de racionalidad es una consecuencia de la identidad de asignación por bloques del Paper III [3], recogida aquí junto con su demostración. La afirmación sobre matchings usa los mismos presupuestos por vértice y la expansión del producto de la ley de asignación.

**Teorema principal B (optimización racional y su frontera; Teoremas 3.4–3.5 y Proposición 3.6).** Si cada bloque es un libro o es libre de triángulos, todo objetivo cuadrático racional puede optimizarse en tiempo polinomial con un vector óptimo racional de coordenadas al cuadrado. Para un grafo cordal, la racionalidad universal equivale a que cada bloque sea un libro o, de manera equivalente, a la ausencia de $K_4$ y gems inducidos. Fuera de los grafos cordales, la casa tiene un objetivo con pesos enteros cuyo óptimo exacto es $20-12\sqrt2$, pese a no contener ninguna de esas obstrucciones.

**Teorema principal C (leyes locales exactas y umbrales finitos; Teoremas 4.6–4.7 y Proposiciones 4.8 y 5.1).** El cuadrado tiene factor óptimo de retención cuadrática $7/8$. Para todo $r\ge2$, se tiene

$$
\kappa_r(C_4)=\min_{0\le y\le1/2}
\left[(1-2y+2y^2)^{2/r}+y^{2/r}\right]^{r/2}.
$$

Este factor crece estrictamente hasta un único umbral de retención completa $r_0\approx2.458$. El pentágono tiene factor uno para todo $r\ge2$, y cada $K_{2,m}$ con $m\ge2$ tiene la curva del cuadrado. Más generalmente, un grafo tiene un umbral finito de retención completa si y solo si es libre de triángulos; ese umbral es a lo sumo cuatro y es el máximo de los umbrales de sus bloques.

La Sección 2 presenta la construcción de asignación y ambos resultados de localidad. La Sección 3 proporciona el oráculo racional por bloques y las obstrucciones irracionales. Las Secciones 4 y 5 determinan leyes locales de matchings y reúnen sus consecuencias globales. El Corolario 5.3 ilustra los dos usos sobre una misma clase de grafos, y la Tabla 1 recoge los resultados locales que intervienen. El companion formal y las preguntas pendientes aparecen en las Secciones 6 y 7.

### 1.1. Relación con la serie y trabajos anteriores

El Paper I, *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*, estudia reservas diagonales compatibles y dualidad alcanzada. El Paper II, *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*, identifica la imagen cuadrática convexificada de un cono PSD disperso libre de triángulos con su politopo de matchings. El Paper III, *Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity*, clasifica el comportamiento geométrico, demuestra una descomposición por bloques y establece resultados de optimización exacta y dificultad computacional [1–3]. El presente artículo usa esta estructura por bloques para la optimización racional y para las leyes de matchings estudiadas en la serie de Poisson [12].

El problema cuadrático para libros es una optimización bicuadrática estructurada sobre dos esferas unitarias. Ling, Nie, Qi y Ye [9] estudian la optimización bicuadrática general y casos particulares tratables. Su Teorema 3.3(ii) supone que un grupo de variables aparece únicamente a través de cuadrados. El término $c(u^Tv)^2$ utilizado aquí contiene productos mixtos en ambos grupos cuando $c\ne0$; el Lema 3.1 aprovecha los términos cuadráticos diagonales y este acoplamiento. Yang y Yang [11, Teoremas 2.1–2.2] establecen una equivalencia con una formulación semidefinida bilineal bajo hipótesis de signo y desarrollan métodos de aproximación en su Sección 3. El resultado local de este artículo es un maximizador de dos coordenadas junto con su reconstrucción triangular racional.

Los esquemas de resolución de conflictos proporcionan un marco relacionado para construir conjuntos aleatorios factibles a partir de muestras independientes. Feige y Vondrák [15] ofrecen retención condicional equitativa cuando varios participantes compiten por un elemento, y Chekuri, Vondrák y Zenklusen [16] desarrollan un marco general y reglas de composición para varias restricciones. Para matchings bipartitos, Bruggmann y Zenklusen [17] determinan el balance óptimo entre los esquemas monótonos; Nuti y Vondrák [18] obtienen garantías marginales más fuertes mediante esquemas no monótonos.

El balance de un esquema de resolución de conflictos controla la probabilidad condicional de supervivencia de cada elemento. La condición (1.1) especifica las marginales de salida y acota la función generadora en esas mismas marginales para todo vector de actividades no negativas. La retención independiente convierte cotas inferiores marginales en marginales exactas, mientras que la comparación de productos requiere una estimación conjunta adicional. El teorema de composición se formula para leyes de matchings que poseen esta estimación simultánea.

## 2. Asignación por bloques y localidad exacta

Sea $\mathcal B$ una familia finita de subgrafos, posiblemente con aristas compartidas. Asignemos números no negativos $\alpha_{vB}$, fijando $\alpha_{vB}=0$ cuando $v\notin V(B)$, de modo que

$$
\sum_{B\ni v}\alpha_{vB}\le1.
$$

Independientemente para cada vértice $v$, elijamos una etiqueta $C_v=B$ con probabilidad $\alpha_{vB}$, o ningún bloque con la probabilidad restante. Para $e=uv\in B$, sea

$$
K_{eB}=\mathbf1_{\{C_u=C_v=B\}}.
$$

**Lema 2.1 (momentos de asignación).** El primer momento es

$$
\mathbb E K_{eB}=\alpha_{uB}\alpha_{vB}.
$$

Si $F$ es un matching y $\phi(e)$ elige un bloque disponible para cada $e\in F$, entonces

$$
\mathbb E\prod_{e\in F}K_{e,\phi(e)}
=\prod_{e=uv\in F}\alpha_{u,\phi(e)}\alpha_{v,\phi(e)}.\tag{2.1}
$$

**Demostración.** Los conjuntos de extremos de las aristas de un matching son disjuntos dos a dos. Por tanto, todas las elecciones de vértices en el producto son variables aleatorias distintas e independientes. Cada extremo contribuye con la probabilidad prescrita de su etiqueta. La fórmula del primer momento es el caso de una arista. $\square$

### 2.1. Selección determinista

Elijamos matrices de Gram locales compatibles con el soporte y retengamos $S_B=\{v\in V(B):C_v=B\}$. Los conjuntos de vértices retenidos son disjuntos. Tomar la suma directa de sus realizaciones de Gram y añadir vectores unitarios independientes para cada vértice no utilizado produce una matriz global válida para toda asignación, incluidas las asignaciones de probabilidad cero.

La identidad del primer momento expresa el vector local escalado deseado como la esperanza de estos vectores realizables. Para cualesquiera coeficientes reales del objetivo, alguna asignación tiene valor al menos igual a su esperanza. No se necesita una condición de positividad del objetivo. Esta es la aplicación determinista del Lema 2.1.

### 2.2. Composición de leyes de matchings

Supongamos que cada bloque muestrea un matching $M_B$ que satisface (1.1) con vector de marginales $m^B$. Estas muestras locales son independientes entre bloques e independientes de todas las etiquetas de los vértices. Retengamos $uv\in M_B$ cuando $C_u=C_v=B$ y tomemos la unión de las aristas retenidas.

**Teorema 2.2 (composición categórica).** La salida es un matching, satisface (1.1) y tiene marginales exactas

$$
z_{uv}=\sum_{B\ni uv}\alpha_{uB}\alpha_{vB}m^B_{uv}.\tag{2.2}
$$

**Demostración.** Un vértice elige a lo sumo un bloque, y las aristas seleccionadas dentro de ese bloque forman un matching. Una arista compartida por varios bloques tiene posibles orígenes disjuntos, lo que da (2.2).

Para la cota de producto, fijemos primero todos los matchings locales. Consideremos como un solo objeto una arista candidata junto con su etiqueta de bloque. Los candidatos de un mismo bloque tienen conjuntos de extremos disjuntos. Un conjunto de candidatos que exige un mismo vértice para etiquetas de bloques diferentes no puede sobrevivir. Por independencia, todo conjunto compatible sobrevive con probabilidad igual al producto de las probabilidades de sus extremos. Por tanto, todas las probabilidades de inclusión son a lo sumo los productos de las probabilidades individuales de los candidatos. Al expandir el producto finito se obtiene

$$
\mathbb E_C\prod_{e\text{ retained}}(1+a_e)
\le\prod_B\prod_{e=uv\in M_B}(1+\alpha_{uB}\alpha_{vB}a_e).
$$

La proyección de los candidatos etiquetados retenidos a las aristas originales es inyectiva: dos etiquetas diferentes para la misma arista no pueden seleccionarse simultáneamente. Al promediar la desigualdad anterior sobre las leyes locales independientes, su lado derecho se factoriza en polinomios generadores locales. Aplicar sus cotas da

$$
\prod_B\exp\left(\sum_{e=uv\in B}m_e^B\alpha_{uB}\alpha_{vB}a_e\right)
=\exp\left(\sum_ez_ea_e\right).
$$

Esto prueba (1.1). $\square$

Las leyes locales construidas más adelante sobre grafos con número de matching a lo sumo dos satisfacen las desigualdades homogéneas

$$
\mathbb E\sum_{\substack{F\subseteq M\\|F|=k}}\prod_{e\in F}a_e
\le\frac1{k!}\left(\sum_e z_ea_e\right)^k
\qquad(k\ge0,\ a\ge0).\tag{2.3}
$$

El Corolario 2.3 preserva estas desigualdades bajo la misma composición. La propia condición (1.1) permite correlaciones positivas: la ley uniforme sobre los dos matchings perfectos de $C_4$ la satisface, aunque un par opuesto tiene probabilidad $1/2$ y producto de marginales $1/4$.

**Corolario 2.3 (composición homogénea).** Si toda ley local satisface (2.3), también la satisface la salida del Teorema 2.2.

**Demostración.** Antes de evaluar las actividades, la expansión de candidatos en la demostración del Teorema 2.2 da la comparación polinómica coeficiente a coeficiente

$$
Z_M(a)\le_{\mathrm{coef}}\prod_B Z_{M_B}((\alpha_{uB}\alpha_{vB}a_{uv})_{uv}).
$$

Cada coeficiente del lado izquierdo suma los orígenes compatibles que sobreviven; el lado derecho incluye esos términos y otros términos no negativos. Sustituyamos $a\mapsto\tau a$ y comparemos el coeficiente de $\tau^k$. Escribamos $\mu_B=\sum_{uv}m^B_{uv}\alpha_{uB}\alpha_{vB}a_{uv}$. Las cotas locales y la identidad multinomial dan

$$
[\tau^k]Z_M(\tau a)
\le\sum_{\sum_B k_B=k}\prod_B\frac{\mu_B^{k_B}}{k_B!}
=\frac{(\sum_B\mu_B)^k}{k!}.
$$

Por (2.2), $\sum_B\mu_B=\sum_ez_ea_e$. $\square$

El paso condicional de candidatos también se deduce de la clausura de la asociación negativa bajo uniones independientes y funciones crecientes sobre conjuntos disjuntos de coordenadas [10]. Para promediar los resultados locales se utilizan sus funciones generadoras.

**Ejemplo 2.4 (el conjunto de marginales admisibles no tiene por qué ser convexo).** Etiquetemos cíclicamente las aristas de un ciclo de cuatro vértices mediante $0,1,2,3$. Cada matching perfecto determinista es admisible para Poisson: para su vector de incidencia $x$,

$$
\prod_{e:x_e=1}(1+a_e)\le \exp\!\left(\sum_e x_ea_e\right)
\qquad(a\ge0).
$$

Sin embargo, la combinación convexa

$$
z=\tfrac34(1,0,1,0)+\tfrac14(0,1,0,1)
 =(\tfrac34,\tfrac14,\tfrac34,\tfrac14)
$$

no es admisible para Poisson. Toda ley de matching con estas marginales tiene tamaño esperado dos. Como todo matching del ciclo de cuatro vértices tiene tamaño a lo sumo dos, la ley debe estar soportada en sus dos matchings perfectos, con masas $3/4$ y $1/4$. Fijemos $a_1=a_3=4t$ y $a_0=a_2=0$, donde $t\ge0$. La cota de producto propuesta daría

$$
1+2t+4t^2\le e^{2t}.
$$

Restar $1+2t$, dividir por $t^2$ y hacer $t\downarrow0$ daría $4\le2$, una contradicción. Por tanto, ninguna ley con este vector de marginales puede satisfacer la cota de producto. Esto establece la no convexidad del conjunto de vectores de marginales admisibles, además del fallo de la mezcla indicada. La composición categórica constituye, por tanto, una operación de clausura distinta.

### 2.3. Clausura y presupuestos PSD

Denotemos por $\mathcal P(G)$ el conjunto de vectores de marginales admisibles para Poisson definido por (1.1). Para un exponente real $r>0$, definamos

$$
\mathcal A_r(G)
 =\{t\in[0,1]:t\mathcal Q_r(G)\subseteq\mathcal P(G)\},
\qquad
\kappa_r(G)=\sup\mathcal A_r(G).
\tag{2.4}
$$

El conjunto $\mathcal Q_r(G)$ es la imagen por potencias antes de la convexificación. Cada arista pertenece exactamente a un bloque.

**Lema 2.5 (clausura, retención independiente y retención óptima alcanzada).** Para todo grafo simple finito $G$, el conjunto $\mathcal P(G)$ es compacto y cerrado hacia abajo dentro del ortante no negativo en el orden coordenada a coordenada. La restricción de una ley de Poisson para matchings a cualquier subgrafo de aristas preserva su cota de producto y sus marginales en las aristas retenidas. Para todo $r>0$,

$$
\mathcal A_r(G)=[0,\kappa_r(G)].
$$

Si $G$ no tiene aristas, entonces $\kappa_r(G)=1$.

**Demostración.** Escribamos $\mathcal M(G)$ para el conjunto finito de matchings, incluido el matching vacío. Supongamos $z^{(n)}\in\mathcal P(G)$ y $z^{(n)}\to z$. Elijamos una ley $\mu_n$ para cada $z^{(n)}$. El simplex de probabilidades sobre $\mathcal M(G)$ es compacto, por lo que alguna subsucesión de estas leyes converge a una ley de probabilidad $\mu$. Las marginales exactas pasan al límite porque cada marginal es una suma finita de masas. Para cada $a\ge0$ fijo, la función generadora también es una suma finita y, por tanto,

$$
Z_\mu(a)=\lim_n Z_{\mu_n}(a)
\le \lim_n\exp\!\left(\sum_ez_e^{(n)}a_e\right)
=\exp\!\left(\sum_ez_ea_e\right)
$$

a lo largo de la subsucesión elegida. Así, $z\in\mathcal P(G)$. Como toda marginal pertenece a $[0,1]$, el conjunto $\mathcal P(G)$ es compacto.

Para la clausura hacia abajo, sean $0\le y\le z$ y $M$ con una ley de Poisson de marginales $z$. Retengamos independientemente cada arista de $M$ con probabilidad

$$
\theta_e=\begin{cases}y_e/z_e,&z_e>0,\\0,&z_e=0.\end{cases}
$$

El conjunto retenido $M'$ es un matching, tiene marginales $y$ y satisface

$$
Z_{M'}(a)=Z_M((\theta_ea_e)_e)
\le\exp\!\left(\sum_ez_e\theta_ea_e\right)
=\exp\!\left(\sum_ey_ea_e\right).
$$

El caso de marginal cero usa $y_e=0$ y no implica ninguna división. La restricción es el caso particular $\theta_e\in\{0,1\}$, o se obtiene fijando en cero las actividades omitidas.

El matching vacío realiza las marginales cero, por lo que $0\in\mathcal A_r(G)$. La clausura hacia abajo hace de $\mathcal A_r(G)$ un intervalo inicial. Para cada $x\in\mathcal Q_r(G)$ fijo, el conjunto de $t\in[0,1]$ con $tx\in\mathcal P(G)$ es cerrado. Al intersectar estos conjuntos cerrados sobre todos los $x$, se obtiene que $\mathcal A_r(G)$ es cerrado. Por tanto, contiene su supremo y coincide con el intervalo enunciado. Cuando $G$ no tiene aristas, su espacio de coordenadas de aristas tiene un único vector, y el matching vacío lo realiza para todo $t\in[0,1]$. $\square$

**Lema 2.6 (separación PSD y adaptador de exponentes heterogéneos).** Sea $G$ un grafo simple finito, sea $R\in\mathcal R(G)$ y sea $\mathcal B(G)$ la familia de bloques del grafo que contienen una arista. Cada arista pertenece a un único bloque. Existen matrices PSD $M^B$, cada una soportada en $B$, y una matriz diagonal no negativa $D$, tales que

$$
R=D+\sum_{B\in\mathcal B(G)}\operatorname{embed}_B M^B,
\qquad
d_{vB}:=(M^B)_{vv}\ge0,
\qquad
\sum_{B\ni v}d_{vB}\le1.
\tag{2.5}
$$

Para cada bloque existe una matriz de correlación compatible con el soporte $R^B\in\mathcal R(B)$ tal que

$$
R_{uv}=\sqrt{d_{uB}d_{vB}}\,R^B_{uv}
\qquad(uv\in E(B)).
$$

Dados exponentes reales arbitrarios $r_B\ge2$, fijemos $\alpha_{vB}=d_{vB}^{r_B/2}$ para $v\in V(B)$ y $\alpha_{vB}=0$ en los demás casos. Entonces

$$
\sum_B\alpha_{vB}\le1,
\qquad
|R_{uv}|^{r_B}
 =\alpha_{uB}\alpha_{vB}|R^B_{uv}|^{r_B}
\qquad(uv\in E(B)).
\tag{2.6}
$$

**Demostración.** El argumento de separación también cubre las piezas singulares. Trabajemos en una componente conexa a la vez. Si una componente tiene más de un bloque, elijamos un bloque hoja $B$, denotemos por $v$ su único vértice de corte y fijemos $U=V(B)\setminus\{v\}$. No hay aristas desde $U$ a vértices fuera de $B$. Al indexar esos otros vértices mediante $W$, la matriz PSD actual tiene, por tanto, la forma

$$
\begin{pmatrix}
A&b&0\\
b^T&d&c^T\\
0&c&C
\end{pmatrix}
$$

en el orden $U,v,W$. La semidefinitud positiva implica $b\in\operatorname{range}A$: todo vector de $\ker A$ debe ser ortogonal a $b$, como se deduce al variar la coordenada del vértice de corte en la forma cuadrática. Elijamos $u$ con $Au=b$. La pieza hoja

$$
M^B=\begin{pmatrix}A&b\\b^T&b^Tu\end{pmatrix}
$$

es PSD, porque su forma cuadrática en $(x,t)$ es $(x+tu)^TA(x+tu)$. Después de restar esta pieza, la matriz restante sobre $v,W$ es PSD: su forma cuadrática en $(t,w)$ es la forma cuadrática original en $(-tu,t,w)$. Esto preserva cada entrada de arista en su lado respectivo y divide la diagonal en $v$ en partes no negativas. El argumento también cubre $A=0$, cuando la semidefinitud positiva fuerza $b=0$ y puede tomarse $u=0$.

Eliminemos $U$ y repitamos. Una componente restante con un solo bloque se convierte en su pieza PSD final. Las entradas diagonales aisladas que queden forman $D$. La iteración finita prueba (2.5), incluidas las cotas de presupuesto diagonal, porque las entradas diagonales originales son uno.

Para la normalización, la desigualdad PSD

$$
|M^B_{uv}|^2\le d_{uB}d_{vB}
$$

muestra que una entrada diagonal cero fuerza a anular la fila y la columna correspondientes. Normalicemos a longitud unitaria un vector de Gram en cada vértice de masa diagonal positiva. En cada vértice de diagonal cero, insertemos un nuevo vector unitario ortogonal a todos los vectores normalizados y a todos los demás vectores insertados. La matriz resultante pertenece a $\mathcal R(B)$, y la factorización indicada de las entradas de arista se cumple incluso cuando una masa diagonal es cero. La pertenencia única de cada arista identifica su entrada en $M^B$ con su entrada en $R$.

Finalmente, (2.5) da $0\le d_{vB}\le1$. Como $r_B/2\ge1$,

$$
0\le d_{vB}^{r_B/2}\le d_{vB}.
$$

Sumar esta desigualdad prueba la cota del presupuesto categórico, y elevar la factorización en valor absoluto a la potencia real positiva $r_B$ prueba (2.6). $\square$

### 2.4. Los dos resultados de localidad

La ecuación (2.6) proporciona los presupuestos por vértice para las dos construcciones anteriores. Los primeros momentos transfieren objetivos con signo; los momentos sobre matchings transfieren marginales exactas y la cota de producto.

**Asignación por bloques.** La construcción de primeros momentos recupera la identidad de asignación por bloques demostrada en el Paper III [3]:

$$
\Phi_G(w)=
\max_{\substack{S_B\subseteq V(B)\text{ for every block }B\\
S_B\cap S_{B'}=\varnothing\ (B\ne B')}}
\sum_B\Phi_{B[S_B]}(w|_{E(B[S_B])}).\tag{2.7}
$$

Aquí, un subgrafo inducido vacío o de un solo vértice tiene valor cero. Para recordar por qué la identidad es válida con pesos de cualquier signo, se descompone una matriz factible arbitraria en sus piezas por bloques y se normalizan como antes. Las asignaciones independientes por vértice producen sumas directas factibles cuyo vector esperado de coordenadas al cuadrado es el original. Alguna asignación tiene valor objetivo al menos igual a esa esperanza, y sus matrices principales seleccionadas tienen valor a lo sumo igual a los correspondientes términos del lado derecho. Recíprocamente, las matrices óptimas sobre conjuntos seleccionados de vértices disjuntos dos a dos pueden combinarse por suma directa, con vectores unitarios independientes en todos los vértices no utilizados. Esto realiza cada candidato del lado derecho. Ninguna dirección requiere una condición de signo.

**Proposición 2.7 (localidad de la racionalidad universal).** Un grafo simple finito $G$ es universalmente racional si y solo si cada bloque $B\in\mathcal B(G)$ es universalmente racional.

**Demostración.** La racionalidad universal es hereditaria para subgrafos inducidos. En efecto, sea $H=G[S]$ y extiéndase un objetivo racional en $E(H)$ por cero en todas las demás aristas. Restringir una matriz de correlación factible a $S$ da una desigualdad entre los dos óptimos; extender una matriz factible sobre $H$ mediante una matriz identidad sobre $V(G)\setminus S$ da la desigualdad inversa. Por lo tanto, los óptimos son iguales. Como cada bloque es inducido, la racionalidad universal de $G$ implica la de cada bloque.

Recíprocamente, supóngase que cada bloque es universalmente racional. Cada subgrafo inducido $B[S_B]$ es entonces universalmente racional por el mismo argumento. Para un objetivo racional, cada término del lado derecho de (2.7) es racional. Solo hay finitas asignaciones, de modo que su máximo es racional. Si $G$ no tiene aristas, el óptimo es cero y la condición sobre los bloques es vacía. $\square$

El segundo resultado de localidad usa los momentos sobre matchings de la misma asignación.

**Teorema 2.8 (región exacta de retención por bloques).** Sea $G$ un grafo simple finito arbitrario y sea $\mathcal B(G)$ la familia de bloques del grafo que contienen una arista. Cada arista de $G$ pertenece a un único bloque. Asignemos un exponente real $r_B\ge2$ a cada bloque $B\in\mathcal B(G)$. El conjunto de vectores de factores $t=(t_B)_{B\in\mathcal B(G)}\in[0,1]^{\mathcal B(G)}$ para los que, para todo $R\in\mathcal R(G)$, el objetivo

$$
z_{uv}=t_B|R_{uv}|^{r_B}
\qquad(uv\in E(B))
$$

es admisible para Poisson es exactamente

$$
\prod_{B\in\mathcal B(G)}[0,\kappa_{r_B}(B)].
\tag{2.8}
$$

**Demostración.** Supongamos $0\le t_B\le\kappa_{r_B}(B)$ para cada bloque. Fijemos $R\in\mathcal R(G)$ y apliquemos el Lema 2.6 para obtener matrices locales normalizadas $R^B$ y presupuestos categóricos $\alpha_{vB}$. Por el Lema 2.5, cada extremo $\kappa_{r_B}(B)$ es admisible. Por tanto, existe una ley local de Poisson para matchings con marginales exactas

$$
m^B_{uv}=t_B|R^B_{uv}|^{r_B}.
$$

Apliquemos el Teorema 2.2 a leyes locales independientes y a los presupuestos $\alpha$. Como una arista tiene un único bloque de origen, su marginal resultante es

$$
\alpha_{uB}\alpha_{vB}m^B_{uv}
=t_B|R_{uv}|^{r_B}.
$$

La ley construida satisface la cota de producto, lo que prueba la suficiencia para cada matriz, incluidas aquellas cuyas piezas tienen masas diagonales nulas.

Para la necesidad, fijemos un bloque $B$ y una matriz arbitraria $T\in\mathcal R(B)$. Extendámosla a $V(G)$ mediante la suma directa de $T$ sobre $V(B)$ y la matriz identidad sobre los demás vértices. Esta extensión pertenece a $\mathcal R(G)$. Toda arista fuera de $B$ tiene entrada matricial cero: las entradas entre los dos conjuntos de vértices son cero, las entradas entre vértices nuevos distintos son cero y las entradas en pares dentro de $V(B)$ que no son aristas de $B$ son cero por la condición de soporte de $T$. En consecuencia, la propiedad global supuesta proporciona una ley de matching cuyas marginales en $E(B)$ son $t_B|T_e|^{r_B}$. Restrinjamos el matching muestreado a $E(B)$ y fijemos todas las demás actividades en cero en su cota de producto. Esto proporciona la propiedad local de Poisson para todo $T\in\mathcal R(B)$, por lo que $t_B\in\mathcal A_{r_B}(B)=[0,\kappa_{r_B}(B)]$.

Cuando no hay bloques que contengan una arista, el vector de factores es el único vector indexado por el conjunto vacío; ambos lados de (2.8) consisten en ese vector. $\square$

**Corolario 2.9 (localidad exacta de la constante uniforme).** Para todo grafo simple finito $G$ y todo real $r\ge2$,

$$
\ \kappa_r(G)=\min_{B\in\mathcal B(G)}\kappa_r(B)\ ,
\tag{2.9}
$$

donde el mínimo sobre la familia vacía se define como uno.

**Demostración.** Apliquemos el Teorema 2.8 con todos los exponentes iguales a $r$ y todos los factores de retención iguales a $t$. Los factores universalmente admisibles son precisamente los que pertenecen a todos los intervalos $[0,\kappa_r(B)]$. El Lema 2.5 identifica su extremo derecho con $\kappa_r(G)$. $\square$

La cota inferior de los exponentes es esencial. En un camino con dos aristas, tomemos sus dos vectores hoja ortonormales y su vector central como la suma normalizada de ambos. Las magnitudes de ambas aristas son $1/\sqrt2$. Para $0<r<2$, la suma de sus potencias es $2^{1-r/2}>1$, mientras que un matching de este camino contiene a lo sumo una arista. Por tanto, la retención completa falla, aunque cada puente individual tiene constante de retención uno. El Teorema 2.8 se enuncia para el rango en que los presupuestos diagonales siguen siendo presupuestos categóricos.

Si las leyes locales también satisfacen (2.3), el Corolario 2.3 preserva esas cotas homogéneas. Esta propiedad local adicional se utiliza en el Corolario 5.3.

La separación y la factorización del Lema 2.6 utilizan los bloques del grafo y la pertenencia única de sus aristas. Cuando varias piezas PSD contribuyen a una misma arista, la entrada de arista es una suma antes de tomar su potencia absoluta, por lo que esa descomposición no proporciona (2.6).

Para un grafo obtenido al unir un libro $B_m$, $m\ge1$, y un cuadrado en un vértice, una asignación por vértice atribuye el vértice compartido a lo sumo a uno de esos bloques. Las mismas elecciones dan, por lo tanto, los estados de asignación utilizados en la optimización exacta y los conjuntos compatibles de aristas utilizados en una ley de matching. Los cálculos locales siguientes dan factores cuadráticos por bloque de $1/3$ y $7/8$, respectivamente. La región completa por bloques es el producto de sus intervalos, mientras que el factor uniforme del grafo es $1/3$. La racionalidad universal se deduce de los dos oráculos locales. Este ejemplo también explica por qué un factor uniforme puede ocultar información que conserva el enunciado por bloques.

## 3. Optimización racional y obstrucciones irracionales

### 3.1. Soporte de dos coordenadas

El oráculo para libros se apoya en una reducción del soporte. El argumento se aplica a coeficientes de cualquier signo. Preserva un valor propio mientras mejora un objetivo lineal; la optimalidad global proporciona la comparación final.

**Lema 3.1 (soporte de dos coordenadas).** Sea $n\ge1$, sean $D_a=\operatorname{diag}(a_1,\ldots,a_n)$ y $D_b=\operatorname{diag}(b_1,\ldots,b_n)$ matrices diagonales reales, y sea $c\in\mathbb R$. El máximo

$$
\Psi(D_a,D_b,c)=\max_{\|u\|=\|v\|=1}
\bigl(u^TD_a u+v^TD_b v+c(u^Tv)^2\bigr)\tag{3.1}
$$

admite un par maximizador para el cual $|\operatorname{supp}u\cup\operatorname{supp}v|\le2$.

**Demostración.** La compacidad proporciona un par maximizador. Si $n=1$, la afirmación es inmediata. Si $c=0$, elijamos $u$ y $v$ por separado entre los vectores coordenados que maximizan las respectivas entradas diagonales. Supongamos, por tanto, $n\ge2$ y $c\ne0$.

Supongamos primero que las entradas $b_i$ son distintas. Tomemos un maximizador global $(u,v)$. Para este $u$ fijo, el vector $v$ debe ser un vector propio unitario del mayor valor propio $\mu$ de

$$
M=D_b+cuu^T.
$$

El valor óptimo es, por tanto, $u^TD_a u+\mu$. Sea $\eta=u^Tv$. La ecuación de vectores propios es

$$
(\mu-b_i)v_i=cu_i\eta\qquad(1\le i\le n).
$$

Supongamos primero $\mu\notin\{b_1,\ldots,b_n\}$. En este caso $\eta\ne0$, pues, de lo contrario, la ecuación anterior forzaría $v=0$. Tomar el producto interno con $u$ después de despejar $v_i$ da

$$
\sum_i p_i=1,\qquad
\sum_i\frac{p_i}{\mu-b_i}=\frac1c,\qquad p_i=u_i^2\ge0.\tag{3.2}
$$

Mantengamos $\mu$ fijo y maximicemos $\sum_i a_i p_i$ sobre el politopo definido por (3.2). Este politopo es no vacío y compacto. Un maximizador extremo $p'$ tiene a lo sumo dos coordenadas positivas: si hubiera tres coordenadas positivas, un vector no nulo soportado en ellas podría anular ambas filas de igualdades, y perturbaciones suficientemente pequeñas en ambas direcciones contradirían la extremalidad.

Definamos

$$
u'_i=\sqrt{p'_i},\qquad
w=(\mu I-D_b)^{-1}u',\qquad v'=\frac{w}{\|w\|}.
$$

El vector $w$ es no nulo, y (3.2) da $c\,u'^Tw=1$. En consecuencia,

$$
(D_b+cu'u'^T)w=D_b w+u'=\mu w.
$$

Tanto $u'$ como $v'$ están soportados en las a lo sumo dos coordenadas positivas de $p'$, y

$$
u'^TD_a u'+v'^TD_b v'+c(u'^Tv')^2
=\sum_i a_i p'_i+\mu
\ge u^TD_a u+\mu.
$$

El nuevo par es factible para (3.1), cuyo máximo global es la expresión situada más a la derecha. Por tanto, se alcanza la igualdad y $(u',v')$ es un maximizador global.

Supongamos ahora $\mu=b_j$. Si $\eta\ne0$, la coordenada $j$ de la ecuación de vectores propios da $u_j=0$. Si $\eta=0$, esa ecuación da $(D_b-b_jI)v=0$; como los $b_i$ son distintos, se deduce $v=\pm e_j$ y, de nuevo, $u_j=0$. Elijamos $i\ne j$ que maximice $a_i$ entre los índices restantes. Entonces

$$
e_i^TD_a e_i+e_j^TD_b e_j+c(e_i^Te_j)^2
=a_i+b_j\ge u^TD_a u+\mu.
$$

La factibilidad y la optimalidad global vuelven a forzar la igualdad. Esto proporciona un maximizador soportado en $\{i,j\}$.

Finalmente, permitamos entradas repetidas en $D_b$. Sea $\Psi_2(D_a,D_b,c)$ el máximo de (3.1) restringido a pares cuya unión de soportes tiene tamaño a lo sumo dos. El conjunto factible restringido es una unión finita de compactos. Tanto para el máximo irrestricto como para el restringido, reemplazar $D_b$ por $\widetilde D_b$ cambia el valor a lo sumo en

$$
\max_i|b_i-\widetilde b_i|,
$$

porque $\|v\|=1$. Aproximemos $D_b$ mediante matrices diagonales con entradas distintas. La igualdad $\Psi=\Psi_2$ recién demostrada pasa al límite, y el máximo restringido se alcanza. $\square$

La extensión con acoplamiento diagonal, con $c(u^TD_0v)^2$ en lugar de $c(u^Tv)^2$, se enuncia y demuestra en el Lema C.1. Proporciona la reducción a un número finito de ramas para la casa.

### 3.2. Un oráculo racional exacto para libros

Denotemos los centros de $B_m$ por $x,y$ y sus hojas por $1,\ldots,m$. Asignemos a las aristas $xi$, $yi$ y $xy$ los pesos $a_i$, $b_i$ y $c$, respectivamente. En toda representación de Gram compatible con el soporte, los vectores hoja son ortonormales. Las partes residuales de los dos vectores centrales generan un espacio de dimensión a lo sumo dos. Elegir una base ortonormal en ese espacio residual da la representación exacta

$$
\Phi_{B_m}(a,b,c)=\Psi(D_a,D_b,c),
\qquad
D_a=\operatorname{diag}(a_1,\ldots,a_m,0,0),\quad
D_b=\operatorname{diag}(b_1,\ldots,b_m,0,0).
$$

Recíprocamente, cualesquiera vectores unitarios $u,v\in\mathbb R^{m+2}$, junto con los primeros $m$ vectores de la base estándar como hojas, dan una representación de Gram del libro compatible con el soporte. Así, las dos coordenadas adicionales son direcciones residuales efectivas en esta equivalencia. En particular, $m=0$ produce un problema bidimensional; el puente tiene valor $\max(0,c)$.

Sean

$$
\mathcal E_3=
\left\{(r,s,t):
\begin{pmatrix}1&r&s\\r&1&t\\s&t&1\end{pmatrix}\succeq0\right\},
\qquad
h(\alpha,\beta,\gamma)=\max_{(r,s,t)\in\mathcal E_3}
(\alpha r+\beta s+\gamma t).
$$

**Proposición 3.2 (oráculo racional para libros y reconstrucción).** Extendamos $a,b$ mediante dos entradas cero. Para todo $m\ge0$ y toda elección real de los coeficientes,

$$
\Phi_{B_m}(a,b,c)
=\max_{1\le i<j\le m+2}
\frac{a_i+a_j+b_i+b_j+c+h(a_i-a_j,b_i-b_j,c)}2.\tag{3.3}
$$

Para datos racionales, el valor y un vector maximizador de $\mathcal Q_2(B_m)\cap\mathbb Q^{E(B_m)}$ son computables mediante $\binom{m+2}{2}$ llamadas de tamaño fijo al oráculo racional y en tiempo polinomial de bits.

**Demostración.** En el plano de coordenadas indexado por $i,j$, escribamos

$$
u=(\cos\theta,\sin\theta),\qquad
v=(\cos\phi,\sin\phi).
$$

El objetivo es

$$
\frac{a_i+a_j+b_i+b_j+c
+(a_i-a_j)\cos(2\theta)
+(b_i-b_j)\cos(2\phi)
+c\cos(2\theta-2\phi)}2.
$$

Las tres correlaciones de esta expresión forman un punto de $\mathcal E_3$ con una representación de Gram plana. Todo objetivo lineal sobre $\mathcal E_3$ tiene un maximizador de ese tipo. Para verificarlo y explicitar la aritmética exacta utilizada aquí, elijamos dos vectores unitarios con producto interno $t$. Maximizar el producto interno de un tercer vector unitario con su combinación lineal da

$$
h(\alpha,\beta,\gamma)
=\max_{-1\le t\le1}
\left(\sqrt{\alpha^2+\beta^2+2\alpha\beta t}+\gamma t\right).\tag{3.4}
$$

El tercer vector maximizador puede elegirse en el mismo plano, incluso cuando la combinación lineal se anula. Schmidt [20, Sección III, ecuaciones (61) y (65)–(67)] estudia el problema correspondiente del estado fundamental de Heisenberg de tres espines; al invertir los signos de los acoplamientos se obtiene esta formulación mediante la función soporte. El Paper III [3] utiliza el mismo cálculo del eliptope $3\times3$. La derivación se incluye aquí para cubrir coeficientes nulos y empates, y para dar una reconstrucción racional explícita.

Para completar la exposición, (3.4) admite el siguiente oráculo racional finito. Sus candidatos de extremo son

$$
(t,H)=(-1,|\alpha-\beta|-\gamma),\qquad
(t,H)=(1,|\alpha+\beta|+\gamma).
$$

Si $\alpha\beta\gamma<0$, formemos también

$$
t_*=
\frac{(\alpha\beta/\gamma)^2-\alpha^2-\beta^2}{2\alpha\beta}.
$$

Cuando $t_*\in[-1,1]$, incluyamos el candidato

$$
\left(t_*,
-\frac{\alpha\beta}{2\gamma}
-\frac{\gamma(\alpha^2+\beta^2)}{2\alpha\beta}\right).
$$

Estos candidatos agotan las posibilidades: un máximo interior con $\alpha\beta\gamma\ne0$ satisface

$$
\frac{\alpha\beta}{\sqrt{\alpha^2+\beta^2+2\alpha\beta t}}+\gamma=0,
$$

lo que requiere $\alpha\beta\gamma<0$ y da $t=t_*$. Si algún coeficiente de ese producto es cero, basta un extremo. Seleccionemos un candidato de valor máximo $H$ y fijemos $\sigma=H-\gamma t\ge0$. Si $\sigma>0$, tomemos

$$
r=\frac{\alpha+\beta t}{\sigma},\qquad
s=\frac{\beta+\alpha t}{\sigma}.
$$

Si $\sigma=0$, tomemos $r=1$ y $s=t$. En ambos casos, $(r,s,t)$ es un punto plano óptimo de $\mathcal E_3$. En efecto, para vectores unitarios $Y,Z$ con $Y^TZ=t$, tomemos $X=(\alpha Y+\beta Z)/\sigma$ cuando $\sigma>0$ y $X=Y$ cuando $\sigma=0$. Estas son las correlaciones $r=X^TY$, $s=X^TZ$ y $t=Y^TZ$. Todos los números indicados son racionales cuando los datos son racionales.

Recíprocamente, rotemos una realización plana de $(r,s,t)$ de modo que $X=(1,0)$, y escribamos los argumentos de $Y,Z$ como $2\theta,2\phi$. Los correspondientes vectores de ángulo mitad $u,v$ realizan el valor de (3.3). El Lema 3.1 muestra que algún par de coordenadas alcanza el óptimo irrestricto del libro, lo que prueba la fórmula.

Para un par maximizador $i<j$ y su maximizador plano racional $(r,s,t)$, las coordenadas cuadradas óptimas son

$$
\begin{aligned}
z_{xi}&=(1+r)/2,&z_{xj}&=(1-r)/2,\\
z_{yi}&=(1+s)/2,&z_{yj}&=(1-s)/2,\\
z_{xy}&=(1+t)/2.
\end{aligned}\tag{3.5}
$$

Fijemos en cero los demás cuadrados de entradas centro–hoja y omitamos toda coordenada que involucre una hoja auxiliar. La realización por ángulos mitad demuestra que este vector pertenece al propio $\mathcal Q_2(B_m)$. Las entradas de Gram no tienen por qué ser racionales; la salida racional afirmada consiste en sus cuadrados.

Cada candidato requiere un número acotado de operaciones aritméticas racionales, pruebas de signo y comparaciones. Las longitudes de numeradores y denominadores permanecen acotadas por una constante multiplicada por la longitud de los coeficientes de entrada. Por tanto, tomar el máximo sobre $\binom{m+2}{2}$ candidatos requiere tiempo polinomial de bits, sin parámetro de aproximación. $\square$

Por ejemplo, $B_1$ con $(a_1,b_1,c)=(1,1,-1)$ tiene valor $5/4$ y cuadrados óptimos $(3/4,3/4,1/4)$. En el diamante $B_2$, los pesos $a=(1,0)$, $b=(0,1)$ y $c=1$ dan valor $9/4$, cuadrados centro–hoja $(3/4,1/4)$ y $(1/4,3/4)$, y cuadrado central $3/4$.

### 3.3. La envolvente convexa y una formulación extendida mediante matrices de orden tres

Para $1\le i<j\le m+2$, sea $L_{ij}:\mathcal E_3\to\mathbb R^{E(B_m)}$ la aplicación afín definida por (3.5), con las mismas convenciones para ceros y coordenadas auxiliares.

**Proposición 3.3 (envolvente afín de eliptopos y formulación extendida semidefinida).** La imagen cuadrática convexificada de un libro es

$$
\mathcal H_2(B_m)
=\operatorname{conv}\left(
\bigcup_{1\le i<j\le m+2}L_{ij}(\mathcal E_3)
\right).\tag{3.6}
$$

Admite una formulación extendida semidefinida explícita con $\binom{m+2}{2}$ bloques semidefinidos positivos de orden tres y $O(m^2)$ variables escalares cuando $m\to\infty$.

**Demostración.** Todo punto de rango a lo sumo dos de $\mathcal E_3$ tiene la realización plana utilizada antes, por lo que su imagen mediante $L_{ij}$ pertenece a $\mathcal Q_2(B_m)$. Todo punto de $\mathcal E_3$ es una combinación convexa de puntos de ese tipo. Una forma elemental de verlo es perturbar una matriz definida positiva en una dirección simétrica no nula con diagonal cero. El intervalo factible del parámetro es cerrado y acotado, y sus extremos son singulares. La matriz original es una combinación convexa de esos extremos. Una matriz que ya es singular no necesita descomposición. Se deduce que $L_{ij}(\mathcal E_3)\subseteq\mathcal H_2(B_m)$.

Recíprocamente, la Proposición 3.2 establece que ambos lados de (3.6) tienen la misma función de soporte para todo vector de pesos reales. Ambos lados son compactos y convexos, por lo que coinciden.

Para la formulación extendida, introduzcamos una matriz $M^{ij}\in\mathbb S_+^3$ y un escalar $\lambda_{ij}$ para cada par, con

$$
\operatorname{diag}M^{ij}
=(\lambda_{ij},\lambda_{ij},\lambda_{ij}),
\qquad
\sum_{i<j}\lambda_{ij}=1.\tag{3.7}
$$

Reemplacemos las cantidades de (3.5) por sus formas homogéneas

$$
\begin{aligned}
\widehat z^{ij}_{xi}&=(\lambda_{ij}+M^{ij}_{12})/2,&
\widehat z^{ij}_{xj}&=(\lambda_{ij}-M^{ij}_{12})/2,\\
\widehat z^{ij}_{yi}&=(\lambda_{ij}+M^{ij}_{13})/2,&
\widehat z^{ij}_{yj}&=(\lambda_{ij}-M^{ij}_{13})/2,\\
\widehat z^{ij}_{xy}&=(\lambda_{ij}+M^{ij}_{23})/2,
\end{aligned}
$$

omitiendo nuevamente las coordenadas auxiliares y fijando las demás coordenadas en cero. La proyección es $z=\sum_{i<j}\widehat z^{ij}$. La semidefinitud positiva implica $\lambda_{ij}\ge0$. Cuando $\lambda_{ij}>0$, la matriz normalizada $M^{ij}/\lambda_{ij}$ pertenece a $\mathcal E_3$ y contribuye con el término correspondiente de la combinación convexa. Cuando $\lambda_{ij}=0$, todas las filas y columnas de $M^{ij}$ se anulan. Por tanto, la proyección es exactamente (3.6). $\square$

### 3.4. Optimización exacta con bloques que son libros o grafos libres de triángulos arbitrarios

Para bloques libres de triángulos arbitrarios, el Paper II [2] identifica la imagen cuadrática convexificada con el politopo de matchings y proporciona el oráculo local.

**Teorema 3.4 (optimización racional exacta por bloques).** Supongamos que cada bloque de un grafo simple finito $G$ es un libro o un grafo libre de triángulos. Para todo vector racional de pesos de aristas $w$, se pueden calcular $\Phi_G(w)$ y un vector maximizador de $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$ de manera exacta en tiempo polinomial en la codificación binaria de $G$ y $w$.

**Demostración.** La construcción se desarrolla mediante estados de asignación, cálculos locales y una cota de bits.

**Estados de asignación.** Se utiliza la identidad de asignación por bloques (2.7). El siguiente programa dinámico evalúa su máximo sin enumerar todas las asignaciones.

Trabajemos en una componente conexa y enraicemos su árbol de incidencia bloque–vértice en un vértice del grafo. Para un vértice $v$, sean $\mathcal B^+(v)$ sus bloques hijos. Definamos $F_v^0$ como el valor óptimo de los descendientes cuando $v$ está libre para asignarse a lo sumo a un bloque hijo, y $F_v^1$ como el valor óptimo de los descendientes cuando $v$ ya está asignado a su bloque padre y no está disponible para sus bloques hijos. En un vértice hoja ambos valores son cero. Siempre se cumple

$$
F_v^0\ge F_v^1,\qquad \Delta_v:=F_v^1-F_v^0\le0.
$$

Para un bloque $B$ con vértice padre $p$ y vértices hijos $U=V(B)\setminus\{p\}$, sea $G_B^t$ el valor óptimo en ese bloque y sus descendientes, con $p$ asignado a $B$ exactamente cuando $t=1$. Entonces

$$
G_B^t=\sum_{v\in U}F_v^0+
\max_{\substack{S\subseteq V(B)\\\mathbf1_{\{p\in S\}}=t}}
\left[\Phi_{B[S]}(w)+\sum_{v\in S\cap U}\Delta_v\right].\tag{3.8}
$$

La asignación a $B$ no requiere una arista incidente no nula: la fila de un vértice asignado puede estar aislada. Esta convención es esencial cuando $t=1$.

Una vez calculados los valores enviados por los bloques hijos, la recurrencia del vértice es

$$
\begin{aligned}
F_v^1&=\sum_{B\in\mathcal B^+(v)}G_B^0,\\
F_v^0&=F_v^1+
\max\left(0,\max_{B\in\mathcal B^+(v)}(G_B^1-G_B^0)\right),
\end{aligned}\tag{3.9}
$$

donde el máximo de la colección vacía junto con $0$ es $0$. Un vértice puede no asignarse a ningún bloque hijo o asignarse a uno de ellos. El valor de la componente es $F_r^0$ en su raíz $r$; se suman estos valores sobre las componentes.

**Bloques libres de triángulos.** Todo subgrafo inducido $B[S]$ es libre de triángulos, por lo que $\Phi_{B[S]}(w)$ coincide con su peso máximo de matching, permitiendo el matching vacío [2]. Para cualquier matching de ese tipo, pueden liberarse los vértices hijos seleccionados que no pertenezcan a su conjunto de extremos: no contribuyen al valor de las aristas, y sus cargos $\Delta_v$ son no positivos. Un vértice padre requerido se conserva incluso si no está emparejado. Por tanto, fijemos $\Delta_p=0$ y asignemos a cada arista el peso modificado

$$
\widetilde w_{uv}=w_{uv}+\Delta_u+\Delta_v.\tag{3.10}
$$

El máximo de (3.8) es exactamente el peso máximo de matching para $\widetilde w$ sobre $B-p$ cuando $t=0$, y sobre $B$ cuando $t=1$. Si $M$ es un matching óptimo, tomemos $S=V(M)$ cuando $t=0$ y $S=V(M)\cup\{p\}$ cuando $t=1$. Esto prueba ambas desigualdades necesarias para la reducción. Son llamadas ordinarias a matching de peso máximo sobre grafos libres de triángulos arbitrarios; los grafos no tienen por qué ser bipartitos.

**Bloques libro.** Supongamos que $B=B_m$ tiene conjunto de centros $\{x,y\}$ y conjunto de hojas $L_B$. Para cada estado padre $t$, enumeremos

$$
S=H\cup L\cup P_t,
\qquad
H\subseteq\{x,y\},\quad
L\subseteq L_B,\quad |L|\le2,
\qquad
P_t=\begin{cases}\varnothing,&t=0,\\\{p\},&t=1,\end{cases}
$$

y conservemos solo los conjuntos con $\mathbf1_{\{p\in S\}}=t$. Hay a lo sumo $4(1+m+\binom m2)$ candidatos por estado padre, y cada uno tiene a lo sumo cinco vértices.

Estos candidatos bastan para (3.8). Si un conjunto seleccionado arbitrario contiene ambos centros, apliquemos el Lema 3.1 a su libro inducido. Existe un optimizador local cuyas correlaciones centro–hoja no nulas involucran a lo sumo dos hojas efectivas. Liberemos las demás hojas seleccionadas, salvo un vértice padre requerido. El valor de las aristas se preserva y los cargos no positivos solo pueden mejorar. Si el conjunto seleccionado tiene un centro, su grafo inducido es una estrella, por lo que su matching óptimo utiliza a lo sumo una arista; liberemos todas las demás hojas seleccionadas salvo un padre requerido. Si no tiene centros, no tiene aristas y pueden liberarse todas las hojas seleccionadas salvo un padre requerido. Esto produce un conjunto de la lista indicada con valor no menor.

Para cada conjunto candidato, calculemos previamente

$$
V_{B,S}=\Phi_{B[S]}(w)
$$

y un vector cuadrado óptimo racional. Con ambos centros presentes se trata de un libro con a lo sumo tres hojas, resuelto por la Proposición 3.2. Con a lo sumo un centro se trata de una estrella o de un conjunto independiente, resuelto por un matching de una sola arista o vacío. La comparación local de (3.8) utiliza entonces $V_{B,S}+\sum_{v\in S\cap U}\Delta_v$. Las constantes $V_{B,S}$ dependen únicamente de los pesos originales de las aristas; los cargos de los descendientes se añaden después de evaluar el oráculo local.

**Complejidad de bits.** Sea $\ell$ una cota para las longitudes binarias de los numeradores y denominadores positivos de los pesos de entrada, escritos en forma reducida. Hay un número polinomial de estados candidatos de libros. Cada uno tiene a lo sumo cinco vértices, por lo que su valor y sus coordenadas cuadradas reconstruidas utilizan un número acotado de operaciones racionales sobre un número acotado de coeficientes de entrada. Las longitudes de sus numeradores y denominadores son $O(\ell+1)$, con una constante absoluta independiente del tamaño de $G$.

Sea $\mathcal K$ el conjunto de todos los pesos de entrada y de todos los valores de estados de libros calculados previamente, y sea $N=|\mathcal K|$. Elijamos el entero positivo

$$
D=\prod_{q\in\mathcal K}\operatorname{den}(q).
$$

Entonces $\log_2 D=O(N(\ell+1))$, lo que es polinomial en el tamaño de la entrada. Después de multiplicar por $D$, todos los valores calculados previamente son enteros. Las recurrencias (3.8)–(3.10) utilizan solo suma, resta, comparación y sumas de pesos de aristas de un matching, por lo que todo valor posterior enviado y todo peso modificado de matching también es entero a esta escala. No se introduce ningún denominador nuevo.

Sus magnitudes también están controladas. Sea $W=\sum_{e\in E(G)}|w_e|$. Por su interpretación como óptimos, todos los valores enviados sin escalar pertenecen a $[0,W]$: el vector con todas las coordenadas de arista cero es factible bajo cada estado, y cada coordenada cuadrada de arista pertenece a $[0,1]$. Por tanto, $|\Delta_v|\le W$ y $|\widetilde w_e|\le3W$. Como $W\le |E(G)|2^\ell$, las cantidades escaladas tienen longitud binaria

$$
O\bigl(\log D+\ell+\log(|E(G)|+1)\bigr).
$$

Hay un número polinomial de estados y dos llamadas de tiempo polinomial a matching con pesos enteros por bloque libre de triángulos. Por tanto, tanto el número de operaciones aritméticas como las longitudes de los operandos son polinomiales. La descomposición por bloques y el reconocimiento de las dos clases locales permitidas también son polinomiales.

Finalmente, reconstruyamos los estados maximizadores recorriendo las elecciones en sentido inverso. Utilicemos el vector cuadrado racional previamente calculado en cada estado de libro elegido y el vector de incidencia del matching en cada estado libre de triángulos elegido; fijemos cero en las demás aristas. Los conjuntos seleccionados de vértices son disjuntos por construcción. Sus realizaciones de Gram se combinan mediante suma directa, con vectores unitarios independientes en los vértices no utilizados, por lo que el vector racional resultante pertenece a $\mathcal Q_2(G)$ y alcanza el valor calculado. Esto también prueba la afirmación sobre la salida. $\square$

El Teorema 3.4 proporciona la afirmación de optimización del Corolario 5.3 y también cubre grafos con bloques libres de triángulos de mayor tamaño. La clasificación cordal que sigue utiliza su caso particular en que cada bloque es un libro.

### 3.5. La frontera cordal exacta

**Teorema 3.5 (racionalidad universal en grafos cordales).** Para un grafo cordal finito $G$, las siguientes condiciones son equivalentes:

1. $\Phi_G(w)$ es racional para todo vector de pesos racionales $w$.
2. Para todo $w$ racional, un óptimo pertenece a $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$.
3. Cada bloque de $G$ es un libro.
4. $G$ no contiene un $K_4$ inducido ni un gem inducido $K_1\vee P_4$.

Cuando se cumplen estas condiciones, el Teorema 3.4 calcula el valor y un vector óptimo de coordenadas cuadradas en tiempo polinomial. Cuando fallan, los pesos en $\{-1,0,1\}$ ya proporcionan un valor irracional.

**Demostración.** El Teorema 3.4 prueba $3\Rightarrow2$, y evaluar un objetivo racional en un optimizador racional prueba $2\Rightarrow1$. Las implicaciones restantes requieren un hecho estructural y dos testigos explícitos.

Primero, un grafo cordal 2-conexo con número de clique a lo sumo tres es un 2-árbol. Para tres vértices es un triángulo. Para un grafo mayor, elijamos un vértice simplicial $v$. La 2-conectividad da $\deg(v)\ge2$, y la cota de clique da $\deg(v)\le2$. Sus dos vecinos $a,b$ son adyacentes. Eliminar $v$ preserva la 2-conectividad: si $z$ fuera un vértice de corte de $G-v$, añadir $v$ no podría unir componentes distintas de $(G-v)-z$, porque sus vecinos restantes pertenecen a una sola componente. Esto convertiría a $z$ en un vértice de corte de $G$. Por inducción, $G-v$ se expresa como un 2-árbol, y añadir $v$ sobre la arista $ab$ completa la construcción.

Segundo, todo 2-árbol que no es un libro contiene un gem inducido. Después de los primeros cuatro vértices, el grafo es un diamante; fijemos su arista central $ab$. Mientras los nuevos vértices se añadan sobre $ab$, el grafo es un libro. En la primera adición sobre una arista diferente, escribamos esa arista como $au$, donde $u$ es una hoja existente, y llamemos $z$ al nuevo vértice. Elijamos otra hoja anterior $v$. Los cinco vértices $\{a,b,u,v,z\}$ tienen exactamente las aristas

$$
ab,\ au,\ bu,\ av,\ bv,\ az,\ uz.
$$

El vértice $a$ es universal, y los otros cuatro inducen el camino $v-b-u-z$. Las inserciones posteriores del 2-árbol no añaden aristas entre vértices existentes, por lo que este gem inducido persiste. Recíprocamente, un libro no contiene un $K_4$ ni un gem: su número de clique es a lo sumo tres, y todo subgrafo inducido de cinco vértices que contiene ambos centros tiene dos vértices universales, mientras que un gem tiene solo uno. Un subgrafo inducido con a lo sumo un centro es una estrella o un conjunto independiente.

Todo bloque de un grafo cordal es inducido y cordal. Los dos párrafos anteriores prueban $4\Rightarrow3$. Recíprocamente, un $K_4$ o un gem inducido pertenece a un solo bloque porque es 2-conexo, por lo que $3\Rightarrow4$.

Falta mostrar que el fallo de la condición 4 contradice la condición 1. Si $F$ es inducido en $G$, extendamos los pesos de $F$ con cero en todas las demás aristas. Restringir una matriz factible a $F$ da
$\Phi_G\le\Phi_F$. Extender una realización de Gram sobre $F$ mediante vectores unitarios mutuamente ortogonales fuera de ella da la desigualdad inversa. Por tanto, el óptimo de una obstrucción inducida se transfiere exactamente.

En el grafo de soporte completo $K_4$, utilicemos

$$
w_{12}=w_{23}=w_{34}=1,\qquad w_{14}=-1,\qquad w_{13}=w_{24}=0.
$$

Las dos aristas de peso cero siguen siendo coordenadas de Gram permitidas. Fijemos vectores unitarios $u_1,u_3$ y sea $t=|\langle u_1,u_3\rangle|$. Las elecciones de $u_2,u_4$ son independientes. Los mayores valores propios de $P_1+P_3$ y $P_3-P_1$, donde $P_i=u_iu_i^T$, son $1+t$ y $\sqrt{1-t^2}$. Ambos pueden alcanzarse, por lo que

$$
\Phi_{K_4}(w)=\max_{0\le t\le1}\bigl(1+t+\sqrt{1-t^2}\bigr)=1+\sqrt2.
\tag{3.11}
$$

La desigualdad de Cauchy–Schwarz prueba la última cota, con igualdad en $t=1/\sqrt2$. Por ejemplo, la alcanzan vectores planos con ángulos $0,\pi/8,\pi/4,3\pi/8$.

Para el gem, el Apéndice A demuestra que los pesos del ápice $(-1,1,1,-1)$ y los pesos del camino $(1,-1,1)$ tienen óptimo exacto $\Phi$ que satisface

$$
4\Phi^4+171\Phi^3-1367\Phi^2+3684\Phi-3436=0,
\qquad \frac94<\Phi<\frac52.
\tag{3.12}
$$

El denominador reducido de una raíz racional dividiría a cuatro, y ningún racional de ese tipo pertenece a este intervalo abierto. Por tanto, ambas obstrucciones tienen valores irracionales para pesos enteros. Sus extensiones desde subgrafos inducidos contradicen la condición 1. Esto prueba la equivalencia. $\square$

Los grafos cordales y libres de gems son los grafos ptolemaicos clásicos [4]. Así, el Teorema 3.5 caracteriza la salida racional universal en grafos cordales mediante la propiedad de ser ptolemaicos y libres de $K_4$. La complejidad con salida algebraica es una cuestión distinta.

### 3.6. Más allá de los grafos cordales: la casa

**Proposición 3.6 (irracionalidad de la casa).** Sea $H$ el grafo con ciclo $1$–$2$–$3$–$4$–$1$ y vértice de techo $5$ adyacente a $1$ y $2$. Para los pesos enteros

$$
w_{14}=w_{23}=1,\qquad w_{34}=0,\qquad
w_{12}=-1,\qquad w_{15}=w_{25}=2,
$$

el óptimo exacto es

$$
\Phi_H(w)=20-12\sqrt2>3.
\tag{3.13}
$$

En particular, la casa no es universalmente racional.

**Demostración.** El Apéndice C reduce toda representación de Gram factible a tres ramas de coordenadas. Dos tienen máximos a lo sumo tres. La rama restante es

$$
S(t,p,q)=3-pq-(p+q+pq)t^2+2t\sqrt{pq(1-p)(1-q)},\qquad 0\le p,q\le1.
$$

Sean $V=20-12\sqrt2$, $y=(3\sqrt2-4)/2$, $D=p+q+pq$ y $B=\sqrt{pq(1-p)(1-q)}$. La identidad de suma de cuadrados (C.7),

$$
D(V-S(t,p,q))=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2,
$$

da $S(t,p,q)\le V$ cuando $D>0$. Si $D=0$, entonces $p=q=0$ y $S=3<V$. La representación explícita de cinco vectores (C.8) alcanza $V$. $\square$

La casa es un bloque no cordal sin $K_4$ ni gem inducidos. Por lo tanto, excluir estos dos subgrafos inducidos no caracteriza la racionalidad universal fuera de los grafos cordales. La herencia para subgrafos inducidos también muestra que todo grafo universalmente racional carece de casas inducidas.

Al combinar la clase positiva con las obstrucciones inducidas se obtiene

$$
\begin{aligned}
&\{G:\text{each block is a book or triangle-free}\}\\
&\quad\subseteq\{G:G\text{ is universally rational}\}\\
&\quad\subsetneq\{G:G\text{ has no induced }K_4\text{ or gem}\}.
\end{aligned}
$$

La inclusión izquierda es el Teorema 3.4. La inclusión derecha se deduce de la herencia para subgrafos inducidos, demostrada en la Proposición 2.7: un objetivo irracional sobre un $K_4$ o gem inducido conserva su valor al extenderlo por cero. La casa demuestra que la inclusión es estricta.

![Tres obstrucciones de irracionalidad y el caso abierto de la rueda](figures/rationality-obstructions-es.svg)

**Figura 1.** Los grafos $K_4$, el gem y la casa admiten óptimos irracionales para pesos enteros. La casa muestra que excluir $K_4$ y gems inducidos no caracteriza la racionalidad universal. La racionalidad universal de la rueda de cinco vértices $W_4$ permanece abierta.

## 4. Leyes exactas de Poisson con número de matching a lo sumo dos

El criterio finito de esta sección convierte la cota de producto en restricciones de capacidad por pares. Los libros, el cuadrado, el pentágono y los grafos bipartitos completos de anchura dos proporcionan entonces resultados locales explícitos para la composición por bloques.

### 4.1. Libros y puentes

**Proposición 4.1 (constantes exactas de los libros).** Para todo $r\ge2$ real, $\kappa_r(B_m)=1/3$ cuando $m\ge1$, y $\kappa_r(K_2)=1$.

**Demostración.** Para una representación de Gram de un libro con el soporte prescrito, la desigualdad de Bessel da un presupuesto unitario en cada vértice central para sus correlaciones con las hojas ortonormales. El cuadrado de la arista central es a lo sumo uno. Por tanto,

$$
\sum_{e\in E(B_m)}R_e^2\le3.
$$

Como $|R_e|\le1$ y $r\ge2$, se cumple la desigualdad $|R_e|^r\le R_e^2$. Asígnese masa $|R_e|^r/3$ a cada arista individual y la masa residual al matching vacío. La ley resultante tiene las marginales requeridas y

$$
Z_M(a)=1+\sum_e\frac{|R_e|^r}{3}a_e
\le\exp\left(\sum_e\frac{|R_e|^r}{3}a_e\right).
$$

Para $m\ge1$, realícense los dos vértices centrales y una hoja mediante el mismo vector unitario, y las hojas restantes mediante vectores ortonormales perpendiculares a él. Las magnitudes de las tres aristas de ese triángulo son uno. Un matching contiene a lo sumo una de esas tres aristas, por lo que todo factor universal $t$ debe satisfacer $3t\le1$. Esto prueba optimalidad. En un puente, una ley de Bernoulli realiza cualquier coordenada de arista potenciada en $[0,1]$ y satisface (1.1), lo que prueba el factor uno. $\square$

### 4.2. Un criterio finito de capacidad por pares

Para un grafo simple finito $G$, sea $\nu(G)$ su número de matching y sea

$$
\mathcal D(G)=\{\{e,f\}\subseteq E(G):e\text{ and }f\text{ are disjoint}\}.
$$

Cada elemento de $\mathcal D(G)$ es un par no ordenado y se cuenta una sola vez. Cuando $\nu(G)\le2$, los únicos matchings posibles son el vacío, las aristas individuales y los pares de $\mathcal D(G)$.

La siguiente desigualdad es el caso de número de clique dos de Motzkin–Straus [8, Teorema 1]; véase también [5, ecuación (1)]. Se incluye una demostración breve por compresión.

**Lema 4.2 (desigualdad de compatibilidad ponderada).** Si $\nu(G)\le2$, entonces, para cualesquiera números no negativos $b_e$,

$$
\sum_{\{e,f\}\in\mathcal D(G)}b_eb_f
\le\frac14\left(\sum_{e\in E(G)}b_e\right)^2.
\tag{4.1}
$$

**Demostración.** Considérese el grafo de compatibilidad cuyos vértices son las aristas de $G$, donde la adyacencia significa disjunción. No contiene triángulos, pues tres aristas disjuntas dos a dos formarían un matching de tamaño tres. Sea $F(b)$ el lado izquierdo de (4.1), y manténgase fijo $S=\sum_e b_e$.

Si dos vértices no adyacentes $e,f$ tienen pesos positivos, el término $b_eb_f$ no aparece en $F$. Con las demás coordenadas fijas, $F$ tiene la forma $b_eA_e+b_fA_f+C$, cuyos coeficientes son independientes de $b_e,b_f$. Trasladar el peso combinado al extremo con mayor coeficiente no disminuye $F$, conserva $S$ y reduce el número de coordenadas positivas. Se repite este paso hasta que el soporte positivo sea una clique. El proceso termina porque el número de coordenadas positivas disminuye en cada paso. En un grafo libre de triángulos, las cliques tienen tamaño a lo sumo dos. En el vector final, $F$ es cero o el producto de dos números no negativos con suma $S$, por lo que es a lo sumo $S^2/4$. Como las transformaciones nunca disminuyeron $F$, la misma cota superior se cumple para el vector original. Esto también cubre $S=0$. $\square$

**Teorema 4.3 (criterio exacto de capacidades de pares).** Sea $G$ un grafo simple finito con $\nu(G)\le2$, y sea $z\in\mathbb R_{\ge0}^{E(G)}$. Entonces $z$ es admisible en el sentido de Poisson si y solo si existen números $q_{ef}$, indexados por $\{e,f\}\in\mathcal D(G)$, que satisfacen

$$
\begin{aligned}
0\le q_{ef}&\le2z_ez_f
&& (\{e,f\}\in\mathcal D(G)),\\
\sum_{f:\{e,f\}\in\mathcal D(G)}q_{ef}&\le z_e
&& (e\in E(G)),\\
\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}&\ge\sum_{e\in E(G)}z_e-1.
\end{aligned}
\tag{4.2}
$$

Para $z$ fijo, este es un problema finito de factibilidad lineal. Se aplica a datos marginales no negativos arbitrarios; no es necesario que provengan de una matriz PSD ni de una ley de matching preexistente.

**Demostración.** Supóngase primero que una ley $\mu$ realiza $z$ y satisface (1.1). Defínase

$$
q_{ef}=\Pr_\mu(M=\{e,f\}).
$$

Como todo matching tiene tamaño a lo sumo dos, la masa de la arista individual $e$ y la masa del vacío son necesariamente

$$
p_e=z_e-\sum_{f:\{e,f\}\in\mathcal D(G)}q_{ef},
\qquad
p_\varnothing=1-\sum_ez_e+\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}.
\tag{4.3}
$$

Su no negatividad da la segunda y la tercera línea de (4.2), mientras que $q_{ef}\ge0$ es inmediato.

Para obtener la cota de cada par, fíjese un par disjunto. Si $z_e=0$ o $z_f=0$, entonces $0\le q_{ef}\le\min(z_e,z_f)=0$, y la cota se cumple. En otro caso, elíjanse actividades $a_e=t/z_e$, $a_f=t/z_f$ y cero en las demás aristas. Las marginales exactas y la expansión en dos coordenadas dan

$$
1+2t+\frac{q_{ef}}{z_ez_f}\,t^2\le e^{2t}
\qquad(t\ge0).
$$

Para $t>0$, réstese $1+2t$ y divídase por $t^2$. El límite elemental

$$
\lim_{t\downarrow0}\frac{e^{2t}-1-2t}{t^2}=2
$$

da $q_{ef}\le2z_ez_f$.

Recíprocamente, supóngase que (4.2) es factible. Asígnese masa $q_{ef}$ a cada matching de dos aristas $\{e,f\}$, la masa $p_e$ de (4.3) a $\{e\}$ y la masa $p_\varnothing$ de (4.3) al matching vacío. Todas las masas son no negativas. Cada par se cuenta dos veces en la suma de los totales de incidencia de aristas, por lo que estas masas suman uno. Su marginal en $e$ es exactamente $z_e$.

Para $a\ge0$, póngase $s=\sum_ez_ea_e$. La función generadora de esta ley es exactamente

$$
Z_\mu(a)=1+s+\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}a_ea_f.
$$

Las cotas de los pares y el Lema 4.2 con $b_e=z_ea_e$ dan

$$
\sum_{\{e,f\}\in\mathcal D(G)}q_{ef}a_ea_f
\le2\sum_{\{e,f\}\in\mathcal D(G)}(z_ea_e)(z_fa_f)
\le\frac{s^2}{2}.
$$

Como $s\ge0$, la serie exponencial da $1+s+s^2/2\le e^s$. Esto prueba (1.1) para todo vector de actividades no negativas. $\square$

**Corolario 4.4 (leyes racionales y cotas homogéneas).** Bajo las hipótesis del Teorema 4.3:

1. Si $z$ es racional y admisible en el sentido de Poisson, existe una ley de matching cuya masa en cada matching es racional. Tal ley se obtiene de una solución racional de (4.2), mediante (4.3).
2. Toda ley de matching de Poisson con marginales $z$ satisface las cotas homogéneas (2.3).

**Demostración.** Para la primera afirmación, (4.2) tiene coeficientes y lados derechos racionales. Su región factible es un politopo acotado, pues cada coordenada está entre cero y $2z_ez_f$. Un politopo racional acotado no vacío tiene un vértice racional: en un vértice, un conjunto de rango completo de restricciones lineales activas determina las coordenadas mediante un sistema lineal racional. Al sustituir ese punto en (4.3), se obtienen masas racionales para las aristas individuales y el vacío. Si $\mathcal D(G)$ es vacío, no hay coordenadas de pares y las mismas fórmulas ya proporcionan una ley racional. Con $m=|E(G)|$, el programa lineal tiene $|\mathcal D(G)|\le\binom m2$ variables y $2|\mathcal D(G)|+m+1$ desigualdades escalares, lo que también da una construcción finita exacta mediante programación lineal racional.

Para la segunda afirmación, considérese cualquier ley que satisface (1.1). La necesidad del Teorema 4.3 acota sus masas efectivas de pares. Por tanto, el argumento de suficiencia acota su propio término homogéneo cuadrático por $s^2/2$. Sus términos constante y lineal son exactamente $1$ y $s$, y todos los términos de mayor grado se anulan. Estas son precisamente las desigualdades (2.3) para todo grado. $\square$

El teorema incluye todos los casos degenerados. Si $\mathcal D(G)=\varnothing$, el criterio se reduce a $\sum_ez_e\le1$ y la ley construida solo utiliza el vacío y aristas individuales. Si $E(G)=\varnothing$, el vector marginal de dimensión cero se realiza mediante el matching vacío con probabilidad uno. No se requieren hipótesis adicionales como $z_e\le1$ ni las desigualdades de capacidad de vértices del grafo original: cuando el programa lineal es factible, estas se deducen de la ley de matching explícita.

La conclusión homogénea del Corolario 4.4 no es una cota multivariada coeficiente a coeficiente por $\exp(\sum_ez_ea_e)$. Por ejemplo, la ley que asigna masa $1/2$ a cada matching perfecto de un ciclo de cuatro vértices tiene todas sus marginales iguales a $1/2$ y satisface el Teorema 4.3. El monomio de un par de aristas opuestas tiene coeficiente $1/2$ en su polinomio generador y coeficiente $1/4$ en esa exponencial. La desigualdad homogénea controla la suma de todos los términos de un grado dado una vez fijado el vector de actividades no negativas.

### 4.3. El cuadrado y su curva para potencias

**Corolario 4.5 (criterio de capacidades del ciclo de cuatro vértices).** Para el etiquetado cíclico de aristas $0,1,2,3$ y cualquier $z\ge0$,

$$
z\in\mathcal P(C_4)
\quad\Longleftrightarrow\quad
\min(z_0,z_2,2z_0z_2)
+\min(z_1,z_3,2z_1z_3)
\ge\sum_{i=0}^3z_i-1.
\tag{4.4}
$$

**Demostración.** Las únicas variables de pares son $q_{02}$ y $q_{13}$. Sus restricciones de capacidad e incidencia equivalen, independientemente, a

$$
0\le q_{02}\le\min(z_0,z_2,2z_0z_2),
\qquad
0\le q_{13}\le\min(z_1,z_3,2z_1z_3).
$$

Su suma máxima posible es el lado izquierdo de (4.4), por lo que la restricción de normalización restante del Teorema 4.3 es factible exactamente cuando se cumple (4.4). Elegir ambas variables en las cotas superiores indicadas proporciona una ley explícita mediante (4.3). $\square$

**Teorema 4.6 (retención óptima en el cuadrado).** Para todo punto $x$ del politopo de matchings de $C_4$, el vector $(7/8)x$ es admisible en el sentido de Poisson. Ningún factor uniforme mayor funciona. La obstrucción se realiza mediante una matriz de Gram con el soporte prescrito, por lo que la misma constante óptima se cumple en $\mathcal Q_2(C_4)$.

**Demostración.** Sean $u=\max(x_0,x_2)$ y $v=\max(x_1,x_3)$. Los cuatro presupuestos de vértices implican $u+v\le1$. El vector está dominado por $(u,v,u,v)$, y la selección independiente de aristas conserva la admisibilidad de Poisson.

Auméntese $u$ hasta $1-v$ si es necesario, y aplíquese luego la clausura hacia abajo. Por tanto, basta tratar $u+v=1$. Póngase $t=7/8$ y supóngase, por simetría, que $v\le1/2$. Si tanto $tu$ como $tv$ son a lo sumo $1/2$, la diferencia en (4.4) es

$$
2[(tu-1/2)^2+(tv-1/2)^2]\ge0.
$$

En otro caso, $tu>1/2$ y el criterio es

$$
1-t(u+2v)+2t^2v^2
=\frac78-t+2(tv-1/4)^2\ge0.\tag{4.5}
$$

Para probar optimalidad, fíjese $(u,v)=(5/7,2/7)$. El lado izquierdo de (4.5) es igual a

$$
\frac{(8t-7)(t-7)}{49}<0\qquad(7/8<t\le1).
$$

Para realizar la obstrucción como matriz de Gram, elíjanse vectores ortonormales $e,f$, póngase $\alpha=\sqrt{5/7}$ y $\beta=\sqrt{2/7}$, y tómese

$$
(v_0,v_1,v_2,v_3)=(e,\alpha e+\beta f,f,\beta e-\alpha f).
$$

Los cuatro vectores son unitarios, los dos productos internos correspondientes a no aristas se anulan y los cuadrados de las coordenadas de arista son $(5/7,2/7,5/7,2/7)$. $\square$

Para matchings bipartitos, la propiedad P3 de Gandhi et al. se refiere a subconjuntos de aristas incidentes en un mismo vértice [6]. El Teorema II.3 de Chekuri et al., en el contexto de intersección de matroides, controla una familia dentro de una clase de equivalencia de uno de los matroides [7]. Estos son los alcances pertinentes al compararlos con la prueba de producto sobre todas las aristas de (1.1).

**Teorema 4.7 (curva exacta de retención potenciada del cuadrado).** Para $r\ge2$, póngase $\rho=r/2$ y, para $0\le\theta\le1/2$, escríbase $U_\rho(\theta)=(1-\theta)^\rho$ y $V_\rho(\theta)=\theta^\rho$. Entonces

$$
\kappa_r(C_4)=
\frac{2}{\displaystyle\max_{0\le\theta\le1/2}
\left[U_\rho(\theta)+2V_\rho(\theta)+
\sqrt{U_\rho(\theta)^2+4U_\rho(\theta)V_\rho(\theta)-4V_\rho(\theta)^2}\right]}.
\tag{4.6}
$$

Equivalentemente,

$$
\kappa_r(C_4)=\min_{0\le\eta\le1/2}
\left[(1-2\eta+2\eta^2)^{2/r}+\eta^{2/r}\right]^{r/2}.
\tag{4.7}
$$

Existe un único umbral $r_0=2\rho_0>2$ de retención completa. El par $(\rho_0,\theta_0)$ es la única solución con $\rho_0\ge1$ y $0<\theta_0<1/2$ de

$$
\begin{aligned}
(1-\theta_0)^{\rho_0}+2\theta_0^{\rho_0}-2\theta_0^{2\rho_0}&=1,\\
(1-\theta_0)^{\rho_0-1}
&=2\theta_0^{\rho_0-1}(1-2\theta_0^{\rho_0}).
\end{aligned}
\tag{4.8}
$$

La función $r\mapsto\kappa_r(C_4)$ es continua, aumenta estrictamente de $7/8$ a $1$ en $[2,r_0]$ y vale $1$ para todo $r\ge r_0$. Para $2\le r<r_0$, el máximo de (4.6) tiene un único maximizador interior. En $r=r_0$, sus maximizadores son exactamente $0$ y $\theta_0$; para $r>r_0$, solo $0$ lo maximiza. El Apéndice B proporciona el intervalo aritmético $2.457914286470267<r_0<2.457914286470268$.

**Demostración.** En una representación de Gram unitaria de $C_4$ con el soporte prescrito, los dos vecinos de cada vértice son ortogonales. La desigualdad de Bessel da $R_i^2+R_{i+1}^2\le1$ para cada par cíclico de aristas. Por consiguiente,

$$
u=\max(R_0^2,R_2^2),\qquad v=\max(R_1^2,R_3^2)
$$

satisfacen $u+v\le1$: cualquier arista de un par opuesto es incidente con cualquier arista del otro. Intercámbiense los pares para que $v\le u$ y luego auméntese $u$ hasta $1-v$. Todo punto de la imagen no convexificada $\mathcal Q_r(C_4)$ está, por tanto, dominado por $(U_\rho(\theta),V_\rho(\theta),U_\rho(\theta),V_\rho(\theta))$ para algún $\theta\in[0,1/2]$. Recíprocamente, todo vector de este tipo pertenece a la imagen no convexificada: tómense vectores ortonormales $e,f$ y los cuatro vectores unitarios

$$
e,\quad\sqrt{1-\theta}\,e+\sqrt\theta\,f,\quad f,\quad
\sqrt\theta\,e-\sqrt{1-\theta}\,f.
$$

Sus dos productos internos de no aristas se anulan y sus cuadrados de arista son $(1-\theta,\theta,1-\theta,\theta)$. La clausura hacia abajo del Lema 2.5 hace, por tanto, que esta familia sea necesaria y suficiente para la retención universal.

Fíjese $\theta$, abréviese $U=U_\rho(\theta)$, $V=V_\rho(\theta)$ y sea $0\le t\le1$. Como $tV\le1/2$, el Corolario 4.5 equivale a

$$
J_{\rho,t}(\theta):=tU+2tV-2t^2V^2\le1.
\tag{4.9}
$$

Cuando $tU>1/2$, esto se obtiene por sustitución directa en (4.4). Cuando $tU\le1/2$, la holgura de capacidad es $2[(tU-1/2)^2+(tV-1/2)^2]\ge0$, y (4.9) también se cumple porque $tU\le1/2$ y $2tV-2(tV)^2\le1/2$. El lado izquierdo de (4.9) aumenta estrictamente con $t\in[0,1]$, pues $U+2V-4tV^2>0$. La menor raíz de su ecuación de frontera da el máximo factor admisible sobre este rayo:

$$
T_\rho(\theta)=\min\{1,\tau_\rho(\theta)\},\qquad
\tau_\rho(\theta)=
\frac{2}{U+2V+\sqrt{U^2+4UV-4V^2}}.
\tag{4.10}
$$

Aquí $U\ge V$ implica que el radicando es al menos $U^2>0$. Como $\tau_\rho(0)=1$, minimizar (4.10) sobre $\theta$ da (4.6) sin truncamiento adicional.

Para la segunda fórmula, póngase $D(\eta)=1-2\eta+2\eta^2$. En la frontera correspondiente a la menor raíz, $\eta=tV$ y $tU=D(\eta)$, por lo que $t=[D(\eta)^{1/\rho}+\eta^{1/\rho}]^\rho$. Recíprocamente, $\eta\in[0,1/2]$ parametriza todas estas raíces: la razón $\eta/D(\eta)$ aumenta de cero a uno porque $D(\eta)-\eta D'(\eta)=1-2\eta^2>0$, y la derivada de $1-t(U+2V)+2t^2V^2$ en la raíz asociada es $(2\eta^2-1)/t<0$. Esto prueba (4.7). Para $\rho=1$, su objetivo es $7/8+2(\eta-1/4)^2$, lo que recupera el valor óptimo $7/8$.

Póngase $F_\rho(\theta)=J_{\rho,1}(\theta)$. Para $0<\theta\le1/2$ y $\rho\ge1$,

$$
\partial_\rho F_\rho(\theta)
=(1-\theta)^\rho\log(1-\theta)
+2\theta^\rho(1-2\theta^\rho)\log\theta<0.
\tag{4.11}
$$

Por tanto, los exponentes $\rho\ge1$ para los que $F_\rho\le1$ en todo punto forman un intervalo superior cerrado. Este intervalo es no vacío, porque $F_2(\theta)=1-2\theta+3\theta^2-2\theta^4<1$ para $0<\theta\le1/2$. Su extremo $\rho_0$ es mayor que uno, pues $F_1(1/4)=9/8$. Existe un contacto interior en $\rho_0$. En efecto, uniformemente para $\rho$ en un subintervalo compacto de $(1,\infty)$, se cumple $F_\rho(\theta)\le1-\theta+2\theta^\rho<1$ para $\theta$ positivo suficientemente pequeño, mientras que $F_{\rho_0}(1/2)<1$. Si no hubiese contacto interior, la compacidad lejos de cero y la continuidad darían retención completa para un exponente menor que $\rho_0$.

Para probar unicidad, para $\rho>1$ y $0<t\le1$ defínase

$$
\ell_{\rho,t}(\theta)
=(\rho-1)\log\frac{1-\theta}{\theta}
-\log\bigl(2(1-2t\theta^\rho)\bigr).
$$

El signo de $\partial_\theta J_{\rho,t}$ es opuesto al de $\ell_{\rho,t}$. El signo de $\ell'_{\rho,t}$ coincide con el de $N_{\rho,t}$, donde

$$
\begin{aligned}
N_{\rho,t}(\theta)
&=2t\theta^\rho(2\rho-1-\rho\theta)-(\rho-1),\\
N'_{\rho,t}(\theta)
&=2t\rho\theta^{\rho-1}
\bigl(2\rho-1-(\rho+1)\theta\bigr)>0
\qquad(0<\theta<1/2).
\end{aligned}
\tag{4.12}
$$

Como $\ell_{\rho,t}(\theta)\to+\infty$ cuando $\theta\downarrow0$, este patrón de signos permite a lo sumo un máximo local interior de $J_{\rho,t}$; cualquier punto crítico anterior es un mínimo local. En $t=\kappa_{2\rho}(C_4)<1$, (4.9) debe ser una igualdad en un punto interior: sus valores en los extremos son estrictamente menores que uno y, de otro modo, la compacidad permitiría un factor mayor. Por tanto, el maximizador es único. Para $\rho=1$, la misma conclusión se deduce directamente de $J_{1,t}(\theta)=t+t\theta-2t^2\theta^2$. En $\rho_0$, el contacto interior también es único. Por debajo de $\rho_0$, el único máximo local interior de $F_\rho$ supera uno, mientras que todo mínimo local es menor que uno; por encima de $\rho_0$, (4.11) da $F_\rho(\theta)<1$ para todo $\theta$ positivo. Estas observaciones prueban la unicidad en (4.8) y todas las afirmaciones sobre los maximizadores.

Finalmente, (4.7) es un mínimo sobre un compacto de una función conjuntamente continua, por lo que su valor es continuo. Para $\eta>0$ fijo, su objetivo aumenta estrictamente con $\rho$: escribiendo $w=D(\eta)^{1/\rho}/[D(\eta)^{1/\rho}+\eta^{1/\rho}]$, la derivada logarítmica es $-w\log w-(1-w)\log(1-w)>0$. Por debajo del umbral, el mínimo es menor que uno y, por tanto, su minimizador satisface $\eta>0$. Comparar en un minimizador del mayor exponente prueba el aumento estricto. El valor alcanza uno en $r_0=2\rho_0$ y permanece constante desde allí. $\square$

**Observación (retención no convexificada y convexificada).** Sea $P_M(C_4)$ el politopo de matchings. Para todo $r\ge2$,

$$
\mathcal H_r(C_4)=P_M(C_4),\qquad
\sup\{t\in[0,1]:t\mathcal H_r(C_4)\subseteq\mathcal P(C_4)\}=7/8.
\tag{4.13}
$$

Para la primera inclusión, el vector alternado dominante de la demostración del Teorema 4.7 satisface $U_\rho+V_\rho\le1$. Es el vector marginal de una ley que asigna masas $U_\rho,V_\rho$ a los dos matchings perfectos y la masa restante al matching vacío; la selección independiente trata el vector no convexificado dominado. Recíprocamente, todo vector de incidencia de un matching pertenece a $\mathcal Q_r(C_4)$: asígnese el mismo vector unitario a los extremos de cada arista del matching y úsense vectores mutuamente ortogonales para pares distintos y vértices no cubiertos. La convexificación da la inclusión inversa. La segunda identidad es el Teorema 4.6. Así, la mejora con el exponente del Teorema 4.7 se pierde al convexificar el dominio marginal, en concordancia con la no convexidad de $\mathcal P(C_4)$ establecida en el Ejemplo 2.4.

![La curva de retención del ciclo de cuatro vértices y el valor constante sobre el dominio convexificado](figures/c4-retention-curve-es.svg)

**Figura 2.** La curva de retención de la imagen potenciada del Teorema 4.7 alcanza uno en $r_0$, mientras que la retención sobre el dominio convexificado permanece en $7/8$. La curva se dibuja a partir de evaluaciones numéricas de la fórmula exacta; el intervalo riguroso de la transición se certifica en el Apéndice B.

### 4.4. El pentágono y los bloques bipartitos completos de ancho dos

El criterio de capacidad de pares también determina las curvas exactas de otras dos familias de bloques. Sus comportamientos ya difieren en el exponente cuadrático.

**Proposición 4.8 (curvas del pentágono y de ancho dos).** Para todo real $r\ge2$,

$$
\kappa_r(C_5)=1,\qquad
\kappa_r(K_{2,m})=\kappa_r(C_4)\quad(m\ge2).
\tag{4.14}
$$

En consecuencia, $r_{\mathrm{full}}(C_5)=2$ y $r_{\mathrm{full}}(K_{2,m})=r_0(C_4)$ para $m\ge2$.

**Demostración.** El Apéndice D reduce el dual de (4.2) a pruebas binarias para el grafo de compatibilidad bipartito de $K_{2,m}$, y a esas pruebas junto con una prueba en el vector de mitades para $C_5$. En el pentágono, los menores principales de caminos y la restricción cuadrática del politopo de matchings demuestran todas las pruebas; la retención independiente da los exponentes mayores. En $K_{2,m}$, la convexidad reduce cada prueba binaria a dos coordenadas no nulas en cada fila. Las configuraciones resultantes se controlan mediante la curva exacta del cuadrado y una desigualdad elemental de tres columnas. Un cuadrado inducido da la cota inversa. $\square$

**Corolario 4.9 (bloques sin triángulos de número de matching a lo sumo dos).** Supongamos que cada bloque $B$ de $G$ es libre de triángulos y satisface $\nu(B)\le2$. Entonces, para $r\ge2$,

$$
\kappa_r(G)=
\begin{cases}
\kappa_r(C_4),&\text{if some block is }K_{2,m}\text{ with }m\ge2,\\
1,&\text{otherwise}.
\end{cases}
\tag{4.15}
$$

**Demostración.** Un grafo 2-conexo no trivial, libre de triángulos y con número de matching a lo sumo dos es $C_5$ o $K_{2,m}$, $m\ge2$, como se demuestra en el Apéndice D. Los demás bloques son puentes. Se aplican la Proposición 4.8, la constante de los puentes y el Corolario 2.9. $\square$

Estos resultados se refieren a las imágenes por potencias sin convexificar. En particular, la retención completa sobre $\mathcal Q_2(C_5)$ no se extiende a su envolvente convexa; el Apéndice D da una obstrucción explícita. La sección siguiente sitúa estas curvas exactas dentro de la teoría general de los umbrales finitos.

### 4.5. Una consecuencia de concentración

La comparación de productos da la forma habitual de Poisson de la cota de Chernoff para la cola superior.

**Corolario 4.10 (cota de Chernoff).** Supongamos que una ley de matching satisface (1.1). Para $0\le c_e\le1$, sean $X=\sum_e c_e\mathbf1_{e\in M}$ y $\mu=\mathbb EX=\sum_e c_ez_e$. Entonces

$$
\mathbb E e^{\lambda X}\le\exp\bigl((e^\lambda-1)\mu\bigr)
\qquad(\lambda\ge0).\tag{4.16}
$$

Para $\mu>0$ y $\delta\ge0$,

$$
\Pr\{X\ge(1+\delta)\mu\}
\le\left(\frac{e^\delta}{(1+\delta)^{1+\delta}}\right)^\mu.
$$

**Demostración.** En (1.1), sustituir $a_e=e^{\lambda c_e}-1$. La convexidad da $e^{\lambda c_e}-1\le c_e(e^\lambda-1)$, lo que prueba (4.16). Aplicar la desigualdad de Markov y elegir $\lambda=\log(1+\delta)$. Si $\mu=0$, entonces $X=0$ casi seguramente. $\square$

## 5. Umbrales de retención y consecuencias globales

Las leyes exactas por bloques determinan familias concretas de grafos. El mismo teorema de asignación también distingue una pregunta estructural general —si la retención completa ocurre en algún exponente finito— del cálculo de su umbral óptimo.

### 5.1. Exponentes de retención completa

Defínase el umbral de retención completa en el rango del teorema por bloques mediante

$$
r_{\mathrm{full}}(G)
=\inf\{r\ge2:\kappa_r(G)=1\},
\qquad \inf\varnothing=\infty.
\tag{5.1}
$$

**Proposición 5.1 (umbral finito y localidad exacta).** Un grafo simple finito tiene umbral de retención completa finito si y solo si es libre de triángulos. En ese caso,

$$
2\le r_{\mathrm{full}}(G)\le4,
\qquad
\kappa_r(G)=1\quad(r\ge r_{\mathrm{full}}(G)),
\tag{5.2}
$$

y

$$
r_{\mathrm{full}}(G)
=\max_{B\in\mathcal B(G)}r_{\mathrm{full}}(B),
\tag{5.3}
$$

donde el máximo sobre un conjunto de bloques vacío es dos.

**Demostración.** Supóngase que $G$ es libre de triángulos, $R\in\mathcal R(G)$ y $r\ge4$. Independientemente en cada vértice $u$, propóngase la arista $uv$ con probabilidad $|R_{uv}|^{r/2}$, o ninguna arista con la probabilidad restante. Estas probabilidades satisfacen los presupuestos de vértices porque

$$
\sum_{v\in N(u)}|R_{uv}|^{r/2}
\le\sum_{v\in N(u)}|R_{uv}|^2\le1
$$

por Bessel. Consérvese una arista exactamente cuando ambos extremos la proponen. El resultado es un matching con marginal exacta $|R_e|^r$. Para un matching $F$, las elecciones de sus extremos son independientes, por lo que su probabilidad de inclusión es $\prod_{e\in F}|R_e|^r$. Un conjunto que no es matching tiene probabilidad de inclusión cero. Al expandir el producto se obtiene, por tanto,

$$
Z_M(a)
\le\prod_e(1+a_e|R_e|^r)
\le\exp\!\left(\sum_e a_e|R_e|^r\right).
$$

Esta construcción también prueba todas las cotas homogéneas (2.3). En consecuencia, hay retención completa para todo $r\ge4$.

Si $G$ contiene un triángulo, asígnese a sus tres vértices el mismo vector unitario y a todos los demás vértices vectores unitarios mutuamente ortogonales y perpendiculares a él. La matriz de correlación resultante con el soporte prescrito tiene las tres coordenadas del triángulo iguales a uno. Todo matching utiliza a lo sumo una arista del triángulo, por lo que $\kappa_r(G)\le1/3$ para todo $r>0$. Por tanto, el umbral es infinito.

Para cualquier grafo fijo, los exponentes de retención completa forman un intervalo superior: si $r'\ge r$, entonces $|R_e|^{r'}\le|R_e|^r$, y la selección independiente conserva la admisibilidad. El intervalo es cerrado en $[2,\infty)$ porque, para cada $R$ fijo, el vector potenciado varía continuamente con $r$ y $\mathcal P(G)$ es cerrado por el Lema 2.5. Por tanto, un ínfimo finito se alcanza. La identidad de localidad por bloques del Corolario 2.9 afirma que un exponente pertenece al intervalo global exactamente cuando pertenece al intervalo de cada bloque, lo que prueba (5.3). $\square$

Los bosques tienen umbral dos, mientras que el ciclo de cuatro vértices tiene el umbral estrictamente mayor calculado en el Teorema 4.7. Si $r_{\mathrm P}=\sup_{G\text{ triangle-free}}r_{\mathrm{full}}(G)$ es el umbral uniforme sobre todos los grafos finitos libres de triángulos, las cotas actuales dan

$$
r_0(C_4)\le r_{\mathrm P}\le4.
$$

La Proposición 4.8 da los umbrales exactos de $C_5$ y $K_{2,m}$. Reducir el intervalo universal para grafos libres de triángulos sigue abierto.

### 5.2. Marginales de mínimos locales y cotas por instancia

Para el exponente cuadrático, la construcción de mínimos locales proporciona un factor universal de $1/2$ en grafos libres de triángulos. Su fórmula marginal exacta también da una cota que depende de la instancia. El ingrediente probabilístico es el caso de lectura dos de la desigualdad de Hölder generalizada de Finner [19].

**Proposición 5.2 (ley de mínimos locales y retención por instancia).** Sea $G$ un grafo simple finito y sea $x\in\mathbb R_{\ge0}^{E(G)}$ arbitrario. Póngase $d_x(v)=\sum_{e\ni v}x_e$. Asígnese a cada arista de tasa positiva un reloj exponencial independiente de tasa $x_e$, y sea $M_0$ el conjunto de aristas cuyos relojes preceden a todos los relojes en conflicto. Entonces $M_0$ es una ley de matching de Poisson con marginales exactas

$$
\lambda_{uv}=d_x(u)+d_x(v)-x_{uv},
\qquad
p_e=\begin{cases}x_e/\lambda_e,&x_e>0,\\0,&x_e=0.\end{cases}
\tag{5.4}
$$

Por tanto, todo vector $0\le z\le p$ es admisible en el sentido de Poisson. Si $x\ne0$, defínase $\Lambda(x)=\max_{e:x_e>0}\lambda_e$ y

$$
\tau(x)=\min\{1,\Lambda(x)^{-1}\};
\qquad \tau(0)=1.
\tag{5.5}
$$

Entonces $\tau(x)x$ es admisible en el sentido de Poisson. Si $d_x(v)\le1$ para todo vértice, entonces $p_e\ge x_e/(2-x_e)$ y $\tau(x)\ge1/2$. En consecuencia, $\kappa_r(G)\ge1/2$ para todo $G$ libre de triángulos y todo $r\ge2$.

**Demostración.** Ignórense las aristas de tasa cero. El soporte vacío da el matching vacío, por lo que puede suponerse que alguna tasa es positiva. Los relojes exponenciales independientes no empatan con probabilidad uno. Dos aristas en conflicto no pueden tener ambas el reloj menor, por lo que $M_0$ es un matching. La carrera exponencial entre una arista y sus conflictos da marginal $p_e=x_e/\lambda_e$, donde $\lambda_e\ge x_e>0$. En un grafo simple, sumar los grados de los dos extremos cuenta la arista dos veces y cada otra arista en conflicto una sola vez, lo que da (5.4).

Para probar la cota de producto, considérese primero una ley de matching arbitraria con marginales positivas y póngase $b_e=p_ea_e$. Su función generadora es multiafín en $b$, tiene coeficientes no negativos y ningún monomio contiene aristas en conflicto. Para un par en conflicto con actividades positivas, manténganse fijas su suma y todas las demás coordenadas. La función generadora es afín respecto de esta redistribución. Trasladar la masa combinada a uno de los extremos no puede disminuirla, conserva $\sum_e b_e$ y reduce el soporte positivo. Repetir esta operación reduce la prueba a actividades cuyo soporte es un matching $S$.

Para $M_0$, fíjese tal soporte y condiciónese en todos los relojes fuera de $S$. Sea $R_i$ el mínimo reloj en conflicto con $i\in S$, con $R_i=\infty$ cuando no hay conflictos, y póngase $Q_i=1-e^{-x_iR_i}$. Condicionalmente a los relojes externos, los eventos de selección de los elementos de $S$ son independientes. Por tanto,

$$
Z_{M_0}(a)=\mathbb E\prod_{i\in S}(1+a_iQ_i).
$$

Cada arista externa intersecta a lo sumo dos elementos de $S$. Así, cada reloj externo independiente afecta a lo sumo dos factores, y la desigualdad de Hölder con dependencia a lo sumo dos da

$$
\mathbb E\prod_i F_i\le\prod_i(\mathbb EF_i^2)^{1/2}.
$$

Para este caso particular, intégrense sucesivamente las variables independientes y aplíquese Cauchy–Schwarz a los a lo sumo dos factores afectados en cada paso, usando el factor constante $1$ si solo hay un factor afectado. Sustitúyanse esos factores por sus normas condicionales $L^2$. Esto no crea nuevas dependencias, y las normas condicionales sucesivas se convierten en las normas completas $L^2$ de las funciones originales por Fubini.

Escríbase $s_i=\lambda_i-x_i$. Cuando $s_i>0$, el mínimo $R_i$ es exponencial de tasa $s_i$, y la integración directa da

$$
\mathbb EQ_i=p_i,
\qquad
\mathbb EQ_i^2
=\frac{2x_i^2}{(s_i+x_i)(s_i+2x_i)}
\le2p_i^2.
$$

Cuando $s_i=0$, $Q_i=p_i=1$ y se cumple la misma desigualdad. Por tanto,

$$
Z_{M_0}(a)
\le\prod_{i\in S}\sqrt{1+2a_ip_i+2a_i^2p_i^2}
\le e^{\sum_i a_ip_i},
$$

porque $e^{2b}\ge1+2b+2b^2$ para $b\ge0$. La compresión prueba la cota para todo vector de actividades no negativas, bajo esta misma ley fija.

La selección independiente prueba la admisibilidad de todo $z\le p$. Como $\tau(x)\lambda_e\le1$, se aplica a $z=\tau(x)x$. Bajo los presupuestos de grado, $\lambda_e\le2-x_e\le2$, lo que da las mejoras enunciadas y la cota uniforme de retención de un medio. En particular, $\Lambda(x)\le1$ garantiza retención completa para ese vector de entrada.

Finalmente, tómese $R\in\mathcal R(G)$ para un grafo libre de triángulos y elíjanse vectores unitarios de Gram $u_v$. Los vecinos de cada vértice son no adyacentes dos a dos, por lo que sus vectores son ortonormales. Para $r\ge2$, Bessel da

$$
\sum_{v\in N(u)}|R_{uv}|^r
\le\sum_{v\in N(u)}|\langle u_u,u_v\rangle|^2\le1.
$$

Aplíquese la conclusión de presupuesto de grado con $x_e=|R_e|^r$. $\square$

### 5.3. Optimización y retención en bloques ensamblados

**Corolario 5.3 (optimización y retención por bloques).** Supóngase que cada bloque de $G$ es un libro, un pentágono o un grafo bipartito completo $K_{2,m}$ con $m\ge2$. Entonces:

1. Para todo vector racional de pesos $w$, el valor $\Phi_G(w)$ y un vector óptimo de $\mathcal Q_2(G)\cap\mathbb Q^{E(G)}$ pueden calcularse exactamente en tiempo polinomial.
2. Para todo $R\in\mathcal R(G)$ y todo real $r\ge2$, la condición (1.1) puede realizarse con
   $$z_e=\rho_B(r)|R_e|^r\quad(e\in E(B)),$$
   donde, simultáneamente,
   $$
   \rho_B(r)=\begin{cases}
   1,&B=K_2\text{ or }C_5,\\
   \kappa_r(C_4),&B=K_{2,m},\ m\ge2,\\
   1/3,&B=B_m,\ m\ge1.
   \end{cases}\tag{5.6}
   $$
3. Cada factor de (5.6) es óptimo uniformemente sobre las matrices soportadas en su bloque. El conjunto completo de factores universalmente admisibles que son constantes en cada bloque es el producto de los intervalos cerrados correspondientes $[0,\rho_B(r)]$.

La ley global resultante también satisface (2.3). Para $r=2$, el factor en cada $K_{2,m}$ es $7/8$.

**Demostración.** La Proposición 4.1, el Teorema 4.7 y la Proposición 4.8 identifican las constantes locales. El Teorema 2.8 da el producto completo de sus intervalos admisibles, y el Corolario 2.9 da la constante uniforme del grafo. Cada bloque de la lista tiene número de matching a lo sumo dos, por lo que el Corolario 4.4 muestra que su ley local de Poisson satisface (2.3). Se aplican los presupuestos PSD de (2.6) y el Corolario 2.3 para preservar estas cotas homogéneas en la ley ensamblada. La afirmación de optimización se deduce del Teorema 3.4 porque todos los bloques del enunciado que no son libros son libres de triángulos. $\square$

Si la matriz suministrada $R$ tiene entradas racionales y $r=2$, la construcción tiene una descripción racional compacta. La separación de bloques hoja resuelve $Au=b$ sobre los racionales y asigna $b^Tu$; los cuadrados locales normalizados son $(M^B_{uv})^2/(d_{uB}d_{vB})$ cuando ambos factores diagonales son positivos, y cero en otro caso. Las probabilidades categóricas son los presupuestos diagonales racionales. Cada ley local se obtiene mediante una construcción sobre aristas individuales o una solución racional del sistema de capacidad por pares. No se necesitan raíces cuadradas ni enumerar todos los matchings globales.

### 5.4. Constantes de grafos completos y la serie de Poisson

En la notación de [12], los parámetros denominados $r$ y $B$ corresponden a $s$ y $2s-1$ en el Corolario 5.4; aquí $r$ sigue denotando el exponente de la potencia.

**Corolario 5.4 (constantes de grafos completos).** Las constantes siguientes no dependen del exponente $r>0$. Para $s\ge2$,

$$
\kappa_r(K_{2s-1})=\frac1{2s-1},
\qquad
\kappa_r(K_{2s})=\frac{\theta_s}{s(2s-1)},
\tag{5.7}
$$

donde $\theta_s$ es el tamaño esperado óptimo de matching con comparación de Poisson y medias comunes de pruebas perfectas determinado en [12, Teoremas 3.1–3.2]. En particular,

$$
\kappa_r(K_4)=\frac{3-\sqrt3}{6},
\qquad
\kappa_r(K_5)=\frac15.
\tag{5.8}
$$

Para órdenes pares al menos seis, estas constantes son trascendentales por [12, Teorema 3.2]. El puente satisface $\kappa_r(K_2)=1$.

**Demostración.** La matriz de correlación con todas sus entradas iguales a uno pertenece a $\mathcal R(K_n)$ y produce el vector potenciado de unos para todo $r>0$. Cualquier otro vector potenciado pertenece al cubo de coordenadas $[0,1]^{E(K_n)}$. Por tanto, la clausura hacia abajo da la reducción exacta

$$
\kappa_r(K_n)=\max\{t\in[0,1]:t\mathbf1\in\mathcal P(K_n)\}.
$$

Para $n=2s-1$, un matching tiene a lo sumo $s-1$ aristas, por lo que marginales uniformes $t$ requieren $\binom{2s-1}{2}t\le s-1$. Así, $t\le1/(2s-1)$. Muestree un matching perfecto uniforme de $K_{2s}$ y elimine la arista incidente en un vértice designado. La ley restante tiene marginales uniformes $1/(2s-1)$ y satisface la comparación completa de Poisson por [12, Teorema 2.2 y Corolario 2.3]. Esto alcanza la cota.

Para $n=2s$, las marginales uniformes $t$ dan masa $s(2s-1)t$ y la misma media $st$ en cada prueba perfecta. El teorema de masa óptima de [12] acota esta masa por $\theta_s$ y construye una ley de Poisson que la alcanza con marginales uniformes de arista. Esto prueba (5.7).

En $K_4$, el valor también se obtiene directamente del Teorema 4.3. Un matching tiene tamaño a lo sumo dos, por lo que $6t\le2$. Sus tres pares de aristas disjuntas tienen masa total a lo sumo $6t^2$, mientras que la normalización requiere masa total de pares al menos $6t-1$. Por tanto,

$$
6t^2-6t+1\ge0,\qquad 0\le t\le\frac13,
$$

lo que da $t\le\tau:=(3-\sqrt3)/6$. En $t=\tau$, asígnese a cada uno de los tres matchings de dos aristas la masa $2\tau^2$ y a cada uno de los seis matchings de una arista la masa $\tau-2\tau^2$. Asígnese masa cero al matching vacío. Estas masas son no negativas, suman uno y alcanzan las cotas de pares con igualdad, por lo que el Teorema 4.3 prueba la cota de Poisson. Esto recupera $\theta_2/6$ de [12].

Para $K_5$, la ley uniforme sobre sus quince matchings de dos aristas tiene marginal de arista $1/5$ y masa de par $1/15\le2/25$, por lo que el Teorema 4.3 también da una demostración directa del valor para orden impar. $\square$

Por lo tanto, los datos marginales racionales admisibles de Poisson del Teorema 4.3 admiten leyes factibles racionales, mientras que el mayor factor universal de retención de un bloque puede ser irracional. Mediante el Teorema 2.8, estas constantes de grafos completos sirven directamente como factores locales por bloque junto con los libros y los ciclos de longitud cuatro.

### 5.5. Grafos con bloques clique

**Corolario 5.5 (grafos con bloques clique).** Supóngase que todo bloque de $G$ es una clique y que $G$ tiene una arista. Sea $\omega$ el mayor orden de un bloque. Para todo $r\ge2$,

$$
\kappa_r(G)=\min_{B\in\mathcal B(G)}\kappa_r(K_{|B|})
=\kappa_r(K_\omega).
\tag{5.9}
$$

Por tanto, la constante es $1$ para $\omega=2$, es $1/\omega$ para $\omega$ impar, es $(3-\sqrt3)/6$ para $\omega=4$ y es trascendental para $\omega\ge6$ par. Un grafo sin aristas tiene constante uno.

**Demostración.** La primera identidad es el Corolario 2.9. Las constantes de grafos completos no aumentan con el orden: extiéndase una matriz sobre $K_n$ a $K_m$, $m\ge n$, mediante suma directa con una matriz identidad, aplíquese cualquier ley universalmente válida en $K_m$ y restrínjase su matching a los vértices originales. Esto prueba $\kappa_r(K_m)\le\kappa_r(K_n)$ y da la segunda identidad. Las afirmaciones aritméticas se deducen del Corolario 5.4. $\square$

**Tabla 1. Resultados locales de racionalidad y retención.** Las entradas de retención usan $r\ge2$; las cotas inferiores y superiores se indican expresamente. La optimización racional se refiere a todo objetivo racional e incluye un vector óptimo de coordenadas al cuadrado racionales.

| Familia de bloques | Optimización cuadrática racional | Retención de Poisson |
|---|---|---|
| Puente $K_2$ | Sí | $1$ |
| Libro $B_m$, $m\ge1$ | Sí | $1/3$ |
| Ciclo de cuatro vértices $C_4$ | Sí | Curva exacta (4.7), de $7/8$ a $1$ |
| Pentágono $C_5$ | Sí | $1$ para todo $r\ge2$ |
| Bipartito completo $K_{2,m}$, $m\ge2$ | Sí | La curva del cuadrado $\kappa_r(C_4)$ |
| Bloque general libre de triángulos | Sí | Al menos $1/2$; exactamente $1$ para $r\ge4$ |
| Clique impar $K_{2s-1}$, $s\ge3$ | No universalmente | $1/(2s-1)$ |
| Clique par $K_{2s}$, $s\ge2$ | No universalmente | $\theta_s/[s(2s-1)]$ |
| Gem | No universalmente (Apéndice A) | A lo sumo $1/3$ |
| Casa | No universalmente (Proposición 3.6) | A lo sumo $1/3$ |

La Proposición 2.7 da la localidad exacta de la racionalidad universal; el Teorema 3.4 proporciona optimizadores racionales y un algoritmo en tiempo polinomial para las filas positivas. El Teorema 2.8 combina factores de retención mediante leyes categóricas de matchings. Así, las dos columnas usan la misma descomposición y conservan sus respectivas hipótesis locales.

## 6. Companion formal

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
0<D\le 2^{64(L+1)(m+32m^2)},
\qquad \operatorname{den}(M)\mid D
$$

para cada mensaje intermedio $M$ del programa dinámico. Las cotas de numeradores, pesos modificados, cálculos internos de matching y coordenadas de salida se demuestran por separado. El teorema computacional final acota una máquina de Turing binaria, con todas las rutinas locales y el preprocesamiento del grafo instanciados.

El [companion formal](../05_formalization/companion-es.md) proporciona el mapa completo de enunciados y los comandos de reproducción. La [guía de fuentes](../05_formalization/source/README.md) identifica las versiones fijadas de Lean `4.35.0-rc3` y Mathlib. La auditoría final comprueba los tipos exactos del kernel y sus dependencias transitivas, admite únicamente `propext`, `Classical.choice` y `Quot.sound`, y vincula los hashes de las fuentes y los objetos compilados. Los 200 endpoints auditados originales conservan su identidad histórica; los endpoints de cierre añadidos tienen un inventario separado. La Conjetura 7.1 y las preguntas que la Sección 7 deja expresamente abiertas permanecen abiertas.

## 7. Preguntas adicionales

### 7.1. Racionalidad más allá de los grafos cordales

La Proposición 2.7 reduce la racionalidad universal a los bloques. La clase positiva del Teorema 3.4 y las obstrucciones de la Sección 3 dejan abierta la siguiente posibilidad.

**Conjetura 7.1.** Un grafo es universalmente racional si y solo si cada bloque es un libro o es libre de triángulos.

La casa respalda la necesidad afirmada en la Conjetura 7.1, pero no la establece. La rueda de cinco vértices $W_4:=K_1\vee C_4$ es otro caso de prueba: es un único bloque no cordal con triángulos, no es un libro y no tiene $K_4$, gem ni casa inducidos. La racionalidad universal de $W_4$ refutaría la Conjetura 7.1; un óptimo irracional aportaría otra obstrucción.

Una familia relacionada consiste en un triángulo y un ciclo sin cuerdas $C_k$, $k\ge4$, que comparten exactamente una arista. El caso $k=4$ es la casa. Bajo la Conjetura 7.1, estos grafos formarían una familia infinita de subgrafos inducidos prohibidos mínimos: cada uno es un grafo 2-conexo con un triángulo que no es un libro, mientras que cada subgrafo inducido propio solo tiene bloques libres de triángulos y, posiblemente, un triángulo. Por lo tanto, los casos $k\ge5$ ofrecen una extensión sistemática del cálculo de la casa.

### 7.2. Constantes y umbrales óptimos de retención

Para el exponente cuadrático, la Proposición 5.2 da la siguiente cota inferior. La cota superior se deduce del grafo bipartito $C_4$ y de su valor óptimo $\kappa_2(C_4)=7/8$ en el Teorema 4.6:

$$
\frac12\le\inf_{G\text{ triangle-free}}\kappa_2(G)
\le\inf_{G\text{ bipartite}}\kappa_2(G)\le\frac78.
$$

Los valores exactos de estos ínfimos, y si coinciden, permanecen abiertos. El Teorema 2.8 reduce cada problema a bloques. La Proposición 4.8 determina las curvas de $C_5$ y $K_{2,m}$, y el Corolario 4.9 abarca todo grafo libre de triángulos cuyos bloques tienen número de matching a lo sumo dos. Por tanto, nuevas obstrucciones locales deben involucrar bloques de mayor número de matching.

La Proposición 5.1 resuelve cuándo es finito el umbral de retención completa. La Proposición 4.8 da umbral dos para el pentágono y el umbral del cuadrado para todo $K_{2,m}$ con $m\ge2$. El umbral universal óptimo libre de triángulos permanece abierto. El intervalo universal actual es $r_0(C_4)\le r_{\mathrm P}\le4$. Los exponentes mixtos tienen una interpretación directa: un bloque cuadrado por encima de su umbral tiene factor uno, mientras que otro bloque puede conservar su propio exponente y factor local en el Teorema 2.8.

## Apéndice A. La obstrucción del gem

Este apéndice proporciona la cota superior completa, una construcción que la alcanza y la obstrucción aritmética utilizada en el Teorema 3.5. La cota superior abarca toda representación de Gram factible.

Sea el gem con vértice universal $0$ y camino $1-2-3-4$. Asígnense a sus aristas los pesos

$$
w_{01}=-1,\quad w_{02}=w_{03}=1,\quad w_{04}=-1,
\qquad w_{12}=w_{34}=1,\quad w_{23}=-1.
$$

Las no aristas prescritas son $13,14,24$.

**Proposición A.1 (óptimo exacto del gem).** Defínase

$$
H(\lambda)=2+\lambda-\lambda^2+\frac{2\lambda^3}{(\lambda+2)^2},
\qquad P(\lambda)=2\lambda^4+9\lambda^3+6\lambda^2+4\lambda-8.
\tag{A.1}
$$

Entonces $\Phi=H(\lambda_*)$, donde $\lambda_*$ es la única raíz positiva de $P$. Además, $9/4<\Phi<5/2$ y $\Phi$ es irracional.

### A.1. Reducción de una realización arbitraria

Sean $u_1,u_2,u_3,u_4$ los vectores unitarios de Gram del camino. Los cambios sucesivos de signo a lo largo del camino permiten que

$$
x=\langle u_1,u_2\rangle\ge0,\qquad
y=\langle u_2,u_3\rangle\ge0,\qquad
z=\langle u_3,u_4\rangle\ge0.
$$

Estos cambios de signo conservan las coordenadas al cuadrado y los proyectores $P_i=u_iu_i^T$. Póngase $\delta_1=1-x^2$ y $\delta_2=1-z^2$. Ordenar los vectores del camino como $(u_1,u_4,u_2,u_3)$ da un bloque principal identidad en las dos primeras coordenadas. Su complemento de Schur es

$$
\begin{pmatrix}\delta_1&y\\y&\delta_2\end{pmatrix}\succeq0.
$$

Por consiguiente,

$$
0\le \delta_1,\delta_2\le1,\qquad y\ge0,\qquad y^2\le \delta_1\delta_2.
\tag{A.2}
$$

Para el vértice universal, defínase $T=P_2+P_3-P_1-P_4$ y $\lambda=\max\{0,\lambda_{\max}(T)\}$. Un vector unitario en una dirección propia máxima alcanza el valor propio positivo; una dirección ortogonal adicional permite el valor cero. Así, optimizar el vértice universal da exactamente

$$
2-\delta_1-\delta_2-y^2+\lambda.
\tag{A.3}
$$

La cota $T\preceq P_2+P_3\preceq2I$ implica $0\le\lambda\le2$. Si $\lambda=0$, (A.3) es a lo sumo dos. Supóngase en adelante que $\lambda>0$.

### A.2. La restricción espectral y una cota escalar uniforme

Escríbase $U=[u_1,u_4]$ y $W=[u_2,u_3]$. Las columnas de $U$ son ortonormales, por lo que $UU^T$ es una proyección ortogonal y

$$
(\lambda I+UU^T)^{-1}
=\frac1\lambda I-\frac1{\lambda(\lambda+1)}UU^T.
$$

Póngase $K=\lambda I+UU^T\succ0$. Tomar los dos complementos de Schur de la matriz por bloques $\begin{pmatrix}K&W\\W^T&I_2\end{pmatrix}$ muestra que $WW^T\preceq K$ si y solo si $W^TK^{-1}W\preceq I_2$. Por tanto,

$$
T\preceq\lambda I
\quad\Longleftrightarrow\quad
W^T(\lambda I+UU^T)^{-1}W\preceq I_2.
$$

Sustituir las entradas de Gram del camino y multiplicar por $\lambda(\lambda+1)>0$ da

$$
M(\lambda)=
\begin{pmatrix}
\lambda^2-\delta_1&-(\lambda+1)y\\
-(\lambda+1)y&\lambda^2-\delta_2
\end{pmatrix}\succeq0.
$$

En el valor propio máximo positivo efectivo, esta matriz es singular. En efecto, si $T\xi=\lambda \xi$ con $\xi\ne0$, entonces $W^T\xi\ne0$: de lo contrario, $\lambda\|\xi\|^2=-\|U^T\xi\|^2\le0$. Además, $\xi=(\lambda I+UU^T)^{-1}W(W^T\xi)$, por lo que $W^T\xi$ es un vector no nulo del núcleo de $I_2-W^T(\lambda I+UU^T)^{-1}W$. Por tanto,

$$
\lambda^2\ge \delta_1,\delta_2,
\qquad
(\lambda^2-\delta_1)(\lambda^2-\delta_2)=y^2(\lambda+1)^2.
\tag{A.4}
$$

Sea $\Delta=\delta_1+\delta_2$. Expandir (A.4) y usar $\delta_1\delta_2\ge y^2$ da

$$
\Delta=\lambda^2+\frac{\delta_1\delta_2-y^2(\lambda+1)^2}{\lambda^2}
\ge\lambda^2-y^2-\frac{2y^2}{\lambda}.
\tag{A.5}
$$

La desigualdad entre las medias aritmética y geométrica aplicada a los factores no negativos de (A.4) da $2\lambda^2-\Delta\ge2(\lambda+1)y$. Como $\Delta\ge2\sqrt{\delta_1\delta_2}\ge2y$, se deduce que

$$
y\le\frac{\lambda^2}{\lambda+2}.
\tag{A.6}
$$

Combinar (A.3), (A.5) y (A.6) da la cota superior uniforme

$$
2-\Delta-y^2+\lambda
\le2+\lambda-\lambda^2+\frac{2y^2}{\lambda}
\le H(\lambda).
\tag{A.7}
$$

### A.3. Realización de la cota

Para cualquier $0<\lambda\le2$, póngase $y=\lambda^2/(\lambda+2)\in(0,1]$ y elíjase

$$
u_1=e_1,\quad u_4=e_2,\quad
u_2=\sqrt{1-y}\,e_1+\sqrt y\,e_3,\quad
u_3=\sqrt{1-y}\,e_2+\sqrt y\,e_3.
\tag{A.8}
$$

Los vectores son unitarios y satisfacen las ortogonalidades de no aristas requeridas. Sus correlaciones sobre el camino dan $\delta_1=\delta_2=y$, por lo que (A.5)–(A.7) son igualdades.

En el subespacio generado por $(e_1+e_2)/\sqrt2$ y $e_3$, el operador $T$ se representa mediante

$$
\begin{pmatrix}
-y&\sqrt{2y(1-y)}\\
\sqrt{2y(1-y)}&2y
\end{pmatrix}.
$$

Su ecuación característica es $t^2-yt-2y=0$. Como $\lambda^2=y(\lambda+2)$, su valor propio positivo es $\lambda$ y el otro valor propio es $y-\lambda<0$. La dirección perpendicular $(e_1-e_2)/\sqrt2$ tiene valor propio $-y$. Un vector explícito para el vértice universal es la normalización de

$$
\sqrt{y(1-y)}(e_1+e_2)+(\lambda+y)e_3.
$$

Este vector es no nulo y es un vector propio de valor propio $\lambda$. El objetivo resultante es $H(\lambda)$. En $\lambda=0$, tómese $u_1=u_2=e_1$, $u_3=u_4=e_2$ y un vector ortogonal para el vértice universal; esto da $H(0)=2$. Por tanto,

$$
\Phi=\max_{0\le\lambda\le2}H(\lambda).
\tag{A.9}
$$

### A.4. La raíz maximizante y la irracionalidad

La derivación da

$$
H'(\lambda)=-\frac{P(\lambda)}{(\lambda+2)^3},
\qquad
P'(\lambda)=8\lambda^3+27\lambda^2+12\lambda+4>0
\quad(\lambda\ge0).
$$

Como $P(0)=-8$ y $P(2)=128$, $P$ tiene una raíz positiva $\lambda_*$, y $H$ aumenta antes de esa raíz y disminuye después. En particular, es el único maximizador de (A.9). Las cotas racionales exactas son

$$
P(13/20)=-2909/80000<0<32/81=P(2/3).
$$

El polinomio del óptimo puede verificarse mediante una identidad directa. Defínase

$$
Q(v)=4v^4+171v^3-1367v^2+3684v-3436
$$

y

$$
\begin{aligned}
J(\lambda)={}&\lambda^8-5\lambda^7-26\lambda^6-33\lambda^5
+43\lambda^4+84\lambda^3\\
&-156\lambda^2-496\lambda-416.
\end{aligned}
$$

Para $\lambda\ne-2$, la expansión da

$$
(\lambda+2)^8Q(H(\lambda))=P(\lambda)^2J(\lambda).
\tag{A.10}
$$

Una forma de comprobar (A.10) es sustituir $H(\lambda)=(-\lambda^4-\lambda^3+2\lambda^2+12\lambda+8)/(\lambda+2)^2$ y eliminar el denominador. En $\lambda_*$, el lado derecho se anula, mientras que $\lambda_*+2>0$, lo que prueba $Q(\Phi)=0$ sin un cálculo de irreducibilidad ni una identificación numérica de la raíz.

Finalmente,

$$
H(2/3)=\frac{83}{36}>\frac94,
\qquad
\frac52-H(\lambda)
=\frac{2\lambda^4+2\lambda^3+(\lambda-2)^2}{2(\lambda+2)^2}>0
\quad(\lambda\ge0).
\tag{A.11}
$$

El numerador de la segunda expresión es positivo en cero y para todo $\lambda$ positivo. Por tanto, $9/4<\Phi<5/2$. Una raíz racional de $Q$ en términos reducidos tiene denominador divisor de su coeficiente principal cuatro. Estos números son múltiplos enteros de $1/4$, y ninguno está estrictamente entre $9/4$ y $10/4$. Por tanto, $\Phi$ es irracional. Esto prueba la Proposición A.1. $\square$

La construcción es un 2-árbol de cinco vértices con pesos en $\{-1,1\}$. Proporciona una obstrucción aritmética a extender la salida universalmente racional más allá de los libros dentro de los 2-árboles.

**Corolario A.2 (resultado escalar de la raíz positiva).** El polinomio $P$ tiene exactamente una raíz no negativa. Toda raíz de este tipo $\lambda$ satisface

$$
\frac{13}{20}<\lambda<\frac23,
\qquad \frac94<H(\lambda)<\frac52,
\qquad H(\lambda)\notin\mathbb Q.
$$

**Demostración.** La monotonía estricta de $P$ en la semirrecta no negativa, sus valores extremos indicados y la continuidad dan existencia, unicidad y el intervalo para $\lambda$. En todo este intervalo,

$$
\begin{aligned}
4(\lambda+2)^2\bigl(H(\lambda)-9/4\bigr)
&=-4\lambda^4-4\lambda^3-\lambda^2+12\lambda-4\\
&>-4(2/3)^4-4(2/3)^3-(2/3)^2+12(13/20)-4\\
&=\frac{559}{405}>0.
\end{aligned}
\tag{A.12}
$$

Esto da la cota inferior estricta sin comparar $H(\lambda)$ con un máximo ni con el valor de un testigo. La cota superior es (A.11). La identidad (A.10) da $Q(H(\lambda))=0$, y el argumento de raíces racionales anterior prueba la irracionalidad. $\square$

## Apéndice B. Un certificado aritmético del umbral del ciclo de cuatro vértices

Este apéndice encierra el umbral del Teorema 4.7 mediante aritmética racional exacta y cotas explícitas para los restos de series.

**Proposición B.1 (intervalo certificado del umbral).** El umbral de retención completa del ciclo de cuatro vértices satisface

$$
2.457914286470267<r_0<2.457914286470268.
\tag{B.1}
$$

**Demostración.** Úsese la notación $F_\rho(\theta)=J_{\rho,1}(\theta)$ de la demostración del Teorema 4.7. Todos los decimales finitos siguientes denotan números racionales exactos:

$$
\begin{aligned}
r_-&=2.457914286470267,& r_+&=2.457914286470268,\\
\rho_-&=r_-/2,&\rho_+&=r_+/2,\\
\theta_w&=0.24289184930011182,\\
\theta_-&=0.24289184930011180707,&
\theta_+&=0.24289184930011180709.
\end{aligned}
\tag{B.2}
$$

Las cotas de series racionales exactas descritas a continuación dan

$$
\begin{aligned}
F_{\rho_-}(\theta_w)-1
&>2.3304\cdot10^{-16},\\
F'_{\rho_+}(\theta_-)/\rho_+
&>1.0785\cdot10^{-20},\\
F'_{\rho_+}(\theta_+)/\rho_+
&<-1.7278\cdot10^{-20},\\
(1-\theta_-)^{\rho_+}+2\theta_+^{\rho_+}
-2\theta_+^{2\rho_+}-1
&<-2.7023\cdot10^{-17}.
\end{aligned}
\tag{B.3}
$$

La primera desigualdad descarta la retención completa en $r_-$. Las dos siguientes sitúan un máximo local interior de $F_{\rho_+}$ en $[\theta_-,\theta_+]$. El análisis de signos de (4.12) muestra que hay a lo sumo un máximo local interior. En todo este intervalo,

$$
F_{\rho_+}(\theta)
\le(1-\theta_-)^{\rho_+}+2\theta_+^{\rho_+}
-2\theta_+^{2\rho_+}<1.
$$

Aquí el primer sumando disminuye con $\theta$ y la función $v\mapsto2v-2v^2$ aumenta en $[0,1/2]$. Junto con $F_{\rho_+}(0)=1$ y $F_{\rho_+}(1/2)<1$, esto prueba la retención completa en $r_+$. De hecho, $F_{\rho_+}(\theta)<1$ para todo $\theta\le1/2$ positivo. Como el Teorema 4.7 prueba un contacto interior en el propio umbral, $r_0<r_+$. La desigualdad inferior también es estricta, porque la obstrucción en $r_-$ tiene una brecha estrictamente positiva. Esto prueba (B.1). $\square$

### B.1. Intervalos exactos para potencias

Para $0<q\le1$ racional, póngase $z=(1-q)/(1+q)$ y $L_n(z)=2\sum_{j=0}^{n-1}z^{2j+1}/(2j+1)$. La expansión del logaritmo en términos positivos y una cola geométrica dan

$$
L_n(z)\le-\log q\le
L_n(z)+\frac{2z^{2n+1}}{(2n+1)(1-z^2)}.
\tag{B.4}
$$

Para $y\ge0$ y $y<m+2$ racionales, escríbase $E_m(y)=\sum_{j=0}^{m}y^j/j!$ y $R_m(y)=y^{m+1}/[(m+1)!(1-y/(m+2))]$. Como las razones entre términos omitidos sucesivos son a lo sumo $y/(m+2)$,

$$
E_m(y)\le e^y\le E_m(y)+R_m(y).
\tag{B.5}
$$

Si $0\le\ell\le-\log q\le u$, con extremos racionales $\ell,u$, y $\gamma\ge0$ es racional, con $\gamma u<m+2$, tomar recíprocos da las cotas enteramente racionales

$$
\frac{1}{E_m(\gamma u)+R_m(\gamma u)}
\le q^\gamma\le\frac{1}{E_m(\gamma\ell)}.
\tag{B.6}
$$

El verificador utiliza $n=110$, $m=90$ y redondeo hacia afuera sobre una malla racional de paso $10^{-60}$. Todas las operaciones posteriores usan fracciones exactas. Los casos $q=1$ o $\gamma=0$ devuelven el valor exacto uno. La condición de (B.5) se comprueba en cada evaluación.

Para los signos de las derivadas, la expresión evaluada es

$$
F'_\rho(\theta)/\rho
=2\theta^{\rho-1}(1-2\theta^\rho)
-(1-\theta)^{\rho-1}.
$$

El factor $1-2\theta^\rho$ es positivo en ambos puntos de prueba, por lo que los productos de intervalos tienen sus cotas usuales para factores positivos. Para la primera y la última línea de (B.3), la monotonía de $2v-2v^2$ en $[0,1/2]$ permite sustituir la cota inferior o superior de la potencia antes de evaluar ese polinomio. Esto evita la pérdida innecesaria de tratar sus dos términos de manera independiente.

### B.2. Cálculo exacto

El script suplementario `verify_c4_power_curve.py` evalúa las cotas racionales anteriores con fracciones exactas y reconstruye las cuatro desigualdades estrictas de (B.3). También comprueba la identidad en $r=2$ que da lugar al valor $7/8$. Los intervalos resultantes se registran en `c4_power_curve_certificate.json`.

Una evaluación separada de alta precisión da $r_0\approx2.4579142864702678960$ y $\theta_0\approx0.2428918493001118200$, en concordancia con (B.1).

## Apéndice C. El óptimo irracional exacto de la casa

Este apéndice demuestra la Proposición 3.6. Primero da una reducción a un número finito de ramas para pesos arbitrarios de ambos signos y luego acota la única rama que puede superar las dos alternativas racionales. Todos los espacios vectoriales del argumento son reales.

### C.1. Acoplamiento diagonal y soporte en dos coordenadas

La siguiente forma del argumento de soporte de la Sección 3 permite un acoplamiento variable entre las dos direcciones laterales de la casa.

**Lema C.1 (soporte con acoplamiento diagonal).** Sean $D_a,D_b,D_0$ matrices diagonales reales del mismo orden positivo, y sea $c\in\mathbb R$. El máximo

$$
\max_{\|u\|=\|v\|=1}
\left(u^TD_a u+v^TD_b v+c(u^TD_0v)^2\right)
\tag{C.1}
$$

tiene un par maximizante cuyo soporte conjunto de coordenadas tiene tamaño a lo sumo dos.

**Demostración.** El orden uno es inmediato. Si $c=0$, se elige una coordenada maximizante para cada forma cuadrática diagonal por separado. Supongamos $c\ne0$ y, primero, que las entradas $b_i$ de $D_b$ son distintas. Se elige un par maximizante global $(u,v)$, donde $v$ es un autovector unitario correspondiente al mayor autovalor de

$$
D_b+c(D_0u)(D_0u)^T,
$$

y se denota ese autovalor por $\mu$. Si $\mu\ne b_i$ para todo $i$, la ecuación de autovectores, con $p_i=u_i^2$, da

$$
\sum_i p_i=1,\qquad
\sum_i\frac{d_i^2p_i}{\mu-b_i}=\frac1c,
\qquad p_i\ge0,
\tag{C.2}
$$

donde $d_i$ son las entradas de $D_0$. En efecto, $\langle D_0u,v\rangle$ no puede anularse, pues entonces $v$ sería un autovector de $D_b$ con autovalor $\mu$.

Se maximiza $\sum_i a_ip_i$ sobre el politopo no vacío (C.2). Un maximizante extremo $p'$ tiene a lo sumo dos entradas positivas: tres entradas positivas permitirían una perturbación no nula apoyada en ellas que preservara ambas igualdades. Se define $u'_i=\sqrt{p'_i}$. El vector

$$
w=(\mu I-D_b)^{-1}D_0u'
$$

no es nulo por (C.2), y la misma igualdad da
$(D_b+c(D_0u')(D_0u')^T)w=\mu w$. Por tanto, $v'=w/\|w\|$ tiene soporte contenido en el de $u'$, y el objetivo de $(u',v')$ es

$$
\sum_i a_ip'_i+\mu\ge\sum_i a_ip_i+\mu.
$$

El lado derecho es el máximo global original. El nuevo par es factible, de modo que hay igualdad. Esta comparación sirve para ambos signos de $c$; no requiere que $\mu$ siga siendo el mayor autovalor después de reemplazar $u$.

Si $\mu=b_j$, la ecuación de autovectores en la coordenada $j$ implica $d_ju_j=0$. De lo contrario, forzaría $\langle D_0u,v\rangle=0$ y, por ser distintos los $b_i$, daría $v=\pm e_j$, una contradicción. Así, $e_j$ también es un autovector del mayor autovalor de la actualización original. Cuando $d_j\ne0$, se tiene $u_j=0$; se elige $i\ne j$ que maximice $a_i$ y se usa $(u',v')=(e_i,e_j)$. Cuando $d_j=0$, se elige cualquier $i$ que maximice $a_i$ y se usa el mismo par. Su acoplamiento es cero y su objetivo es al menos el máximo original, por lo que vuelve a ser un maximizante global.

Finalmente, se aproxima $D_b$ por matrices diagonales con entradas distintas. Cambiar sus entradas en a lo sumo $\varepsilon$ altera en a lo sumo $\varepsilon$ tanto el máximo irrestricto como el máximo sobre pares con soporte conjunto de tamaño a lo sumo dos. Este último dominio es una unión finita de conjuntos compactos. La igualdad de ambos máximos pasa al límite y el máximo restringido se alcanza. $\square$

### C.2. Tres ramas para la casa

Se etiqueta el ciclo de la casa como $1,2,3,4$ y se une el vértice del techo $5$ con $1,2$. Escribimos

$$
(a,b,c,d,\alpha,\beta)
=(w_{14},w_{23},w_{12},w_{34},w_{15},w_{25}).
$$

Sea $T(\alpha,\beta,c)$ el óptimo del triángulo con pesos $w_{15}=\alpha$, $w_{25}=\beta$ y $w_{12}=c$, dado por la Proposición 3.2. Definimos

$$
M_{C_4}(a,b,c,d)=\max\{0,a,b,c,d,a+b,c+d\}
$$

y, para $0\le t,p,q\le1$, ponemos

$$
\begin{aligned}
S_w(t,p,q)={}&dt^2+(1-t^2)(ap+bq)
+\alpha(1-p)+\beta(1-q)\\
&+c\bigl((1-p)(1-q)+t^2pq\bigr)
+2|c|t\sqrt{pq(1-p)(1-q)}.
\end{aligned}
\tag{C.3}
$$

**Proposición C.2 (identidad de ramas finitas).** Para todo vector de pesos reales,

$$
\Phi_{\mathrm{house}}(w)=
\max\left\{M_{C_4}(a,b,c,d),\;
T(\alpha,\beta,c)+\max(0,d),\;
\max_{0\le t,p,q\le1}S_w(t,p,q)\right\}.
\tag{C.4}
$$

**Demostración.** Se cambian signos de los vectores de Gram para que $R_{34}=t\ge0$. Para $t<1$, se elige

$$
u_3=e_1,\qquad u_4=te_1+\sqrt{1-t^2}\,e_2.
$$

Las no aristas $13,24$ fuerzan que las componentes de $u_1,u_2$ en este plano estén, respectivamente, en las direcciones $e_2$ y $\sqrt{1-t^2}e_1-te_2$. Sus componentes restantes pertenecen a un espacio ortogonal común. Las no aristas $35,45$ sitúan a $u_5$ en ese espacio. Se elige $u_5$ como su primera coordenada; dos coordenadas adicionales bastan para las componentes restantes de $u_1,u_2$.

En consecuencia, para $t$ fijo, optimizar $u_1,u_2$ equivale exactamente a (C.1), más $dt^2$, con

$$
\begin{aligned}
D_a&=\operatorname{diag}\bigl(a(1-t^2),\alpha,0,0\bigr),\\
D_b&=\operatorname{diag}\bigl(b(1-t^2),\beta,0,0\bigr),\\
D_0&=\operatorname{diag}(-t,1,1,1).
\end{aligned}
\tag{C.5}
$$

La primera coordenada es la dirección lateral, la segunda es la del techo y las dos últimas son direcciones adicionales comunes. Recíprocamente, todo par de vectores coordenados unitarios en (C.5) da una representación factible de la casa. En $t=1$, la construcción mostrada sigue siendo factible. Una representación factible arbitraria en ese extremo tiene $R_{14}=R_{23}=0$ y se representa tomando ambas coordenadas laterales iguales a cero: después de fijar $u_5$, se necesitan a lo sumo dos direcciones adicionales comunes. Así, el extremo queda incluido sin un argumento de límite.

El Lema C.1 deja cuatro tipos de pares de coordenadas. Una dirección lateral con una adicional, o dos direcciones adicionales, anula las correlaciones del techo. Su valor está acotado por $M_{C_4}$. Para ver esta cota directamente, se escribe la matriz de Gram del cuadrado de la base en forma bipartita $\left(\begin{smallmatrix}I&C\\C^T&I\end{smallmatrix}\right)$. La semidefinitud positiva hace de $C$ una contracción, de modo que los cuadrados de sus entradas forman una matriz no negativa con sumas de filas y columnas a lo sumo uno. Pertenecen al politopo de matchings bipartito. El máximo de cualquier objetivo con pesos de ambos signos sobre ese politopo es $M_{C_4}$, y cada matching se realiza asignando un vector unitario común a cada par emparejado y vectores ortogonales a los demás vértices.

Una dirección del techo con una adicional anula las correlaciones laterales. El triángulo aporta a lo sumo $T(\alpha,\beta,c)$ y la arista inferior a lo sumo $\max(0,d)$. Estos valores se alcanzan simultáneamente colocando el triángulo y los dos vértices inferiores en espacios ortogonales.

Para una dirección lateral con la del techo, sean $p,q$ las coordenadas laterales al cuadrado de $u_1,u_2$. Sus coordenadas del techo al cuadrado son $1-p,1-q$. La correlación central tiene la forma
$-t\sqrt{pq}\pm\sqrt{(1-p)(1-q)}$. Elegir el signo relativo que maximiza su contribución con coeficiente $c$ da exactamente (C.3). Recíprocamente, cada terna de parámetros de (C.3) es factible con esa elección de signo. Esto prueba ambas desigualdades de (C.4). $\square$

### C.3. Un certificado de suma de cuadrados y una configuración que lo alcanza

Para los pesos de la Proposición 3.6,

$$
(a,b,c,d,\alpha,\beta)=(1,1,-1,0,2,2),
$$

la rama del cuadrado en (C.4) vale $2$. La del triángulo vale $3$: si $h=|\langle u_1,u_2\rangle|$, maximizar el vector del techo da $2(1+h)-h^2=3-(1-h)^2\le3$, con igualdad en $h=1$.

La rama restante es

$$
S(t,p,q)=3-pq-(p+q+pq)t^2
+2t\sqrt{pq(1-p)(1-q)}.
\tag{C.6}
$$

Se define $y=(3\sqrt2-4)/2$, $V=20-12\sqrt2$, $D=p+q+pq$ y $B=\sqrt{pq(1-p)(1-q)}$. Una sola identidad da la cota global:

$$
\ D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.\ 
\tag{C.7}
$$

Para verificarla, se expanden ambos lados y se usa $B^2=pq(1-p)(1-q)$, $2y^2=17-12\sqrt2$ y $8y=12\sqrt2-16$. Para $D>0$, todos los términos del lado derecho son no negativos, por lo que $S(t,p,q)\le V$. Si $D=0$, la no negatividad de $p,q$ fuerza $p=q=0$ y $S=3$. Como $\sqrt2<17/12$, se tiene $V>3$. Así, todas las ramas de (C.4) están acotadas por $V$, incluido el caso degenerado.

Dentro de la rama escalar, la igualdad se cumple exactamente cuando $p=q=y$ y $t=\sqrt2-1$. Si $pq=0$, entonces $B=0$ y $S\le3<V$. En otro caso, los coeficientes positivos de (C.7) fuerzan $p=q=y$ y $Dt=B$. Como $0<y<1$ y $(2+y)(\sqrt2-1)=1-y$, esta última igualdad da $t=\sqrt2-1$. Recíprocamente, estos parámetros anulan todos los términos del lado derecho de (C.7).

Para alcanzar la cota, se toma $t=\sqrt2-1$ y se usan los siguientes vectores unitarios de $\mathbb R^3$:

$$
\begin{aligned}
u_3&=e_1,&
u_4&=te_1+\sqrt{1-t^2}\,e_2,&
u_5&=e_3,\\
u_1&=\sqrt y\,e_2+\sqrt{1-y}\,e_3,\\
u_2&=\sqrt y\bigl(\sqrt{1-t^2}\,e_1-te_2\bigr)
+\sqrt{1-y}\,e_3.
\end{aligned}
\tag{C.8}
$$

Aquí $0<t,y<1$. Los vectores tienen normas unitarias y sus productos interiores en $13,24,35,45$ se anulan. Sus correlaciones al cuadrado relevantes son

$$
\begin{aligned}
R_{12}^2&=12-8\sqrt2,\\
R_{14}^2=R_{23}^2&=10-7\sqrt2,\\
R_{15}^2=R_{25}^2&=3-\tfrac32\sqrt2.
\end{aligned}
\tag{C.9}
$$

Así, el objetivo vale

$$
-(12-8\sqrt2)+2(10-7\sqrt2)
+4\left(3-\tfrac32\sqrt2\right)
=20-12\sqrt2.
$$

La matriz de Gram de (C.8) pertenece a $\mathcal R(\mathrm{house})$, por lo que se alcanza la cota superior. El valor es irracional porque $\sqrt2$ es irracional. Esto demuestra la Proposición 3.6. $\square$

## Apéndice D. Retención exacta en el pentágono y los bloques de ancho dos

### D.1. Pruebas binarias a partir del dual de capacidad de pares

Sea $G$ un grafo con número de matching a lo sumo dos, y sea $z\ge0$. Su grafo de compatibilidad tiene conjunto de vértices $E(G)$, con adyacencia cuando dos aristas son disjuntas. Escribimos $\mathcal D=\mathcal D(G)$. Por el Teorema 4.3, $z$ es Poisson-admisible precisamente cuando el máximo de $\sum_{\{e,f\}\in\mathcal D}q_{ef}$, sujeto a

$$
0\le q_{ef}\le2z_ez_f,\qquad
\sum_{f:\{e,f\}\in\mathcal D}q_{ef}\le z_e,
$$

es al menos $z(E)-1$. La dualidad de programación lineal expresa ese máximo como

$$
\min_{u\in[0,1]^{E(G)}}
\left(\sum_e z_eu_e+
2\sum_{\{e,f\}\in\mathcal D}z_ez_f(1-u_e-u_f)_+\right).
\tag{D.1}
$$

En efecto, se usan variables no negativas $u_e$ para los presupuestos de incidencia y se eliminan las variables de las capacidades de pares. Reemplazar cualquier $u_e>1$ por $1$ mantiene nulos sus términos incidentes de parte positiva y no puede aumentar el objetivo.

La reducción a pruebas binarias también se obtiene directamente
mediante flujo con capacidades finitas. Escribamos $m=\sum_e z_e$ y
$c_{ef}=2z_ez_f$ cuando las aristas son compatibles, con
$c_{ef}=0$ en caso contrario. Duplicamos el conjunto de índices de
aristas y asignamos presupuestos $z_e$ a los vértices de ambos lados.
El criterio de flujo máximo y corte mínimo, seguido de la
simetrización del flujo, afirma que las masas de pares requeridas
existen exactamente cuando
$$
C(A,B):=z(E\setminus A)+z(B)+
\sum_{e\in A,\,f\notin B}c_{ef}\ \ge\ 2(m-1)
\qquad(A,B\subseteq E).
$$
Este criterio también demuestra la igualdad primal-dual (D.1), con
ambos extremos alcanzados. Un vector dual binario es el complemento
del indicador de un conjunto $S$; su desigualdad dual es
precisamente (D.2).

$$
F_z(S):=1-\sum_{e\in S}z_e+
2\sum_{\substack{\{e,f\}\in\mathcal D\\e,f\in S}}z_ez_f\ge0.
\tag{D.2}
$$

En el vector de mitades es $z(E)/2\ge z(E)-1$, o $z(E)\le2$. Estas pruebas implican la factibilidad de una sola ley mediante el Teorema 4.3.

Para redondear un corte del grafo duplicado, sea
$T=\{e:(e\in A)\Longleftrightarrow(e\in B)\}$.
Supongamos que el grafo de compatibilidad inducido por $T$ es
bipartito, con clases de color $T_0,T_1$, y pongamos
$S_i=(A\setminus B)\cup T_i$.
Al desarrollar las dos holguras binarias se obtiene
$$
F_z(S_0)+F_z(S_1)\ \le\ C(A,B)-2(m-1).
$$
Los términos lineales coinciden. Cada par compatible contenido en
$T$ tiene colores opuestos y no contribuye a ninguno de los dos
términos cuadráticos; las demás contribuciones de pares quedan
acotadas por las capacidades correspondientes del corte. Por tanto,
las pruebas binarias implican todas las desigualdades de corte cuando
el grafo de compatibilidad es bipartito.

En el pentágono de compatibilidad, el mismo redondeo se aplica cuando
$A\ne B$: en ese caso $T$ omite un vértice y el grafo de
compatibilidad restante es bipartito. Si $A=B$, la no negatividad
de las capacidades da $C(A,A)\ge m$, y esta cantidad es al menos
$2(m-1)$ cuando $m\le2$. En consecuencia, las pruebas binarias
bastan en el caso bipartito; para el pentágono bastan junto con la
prueba del vector de medios, $m\le2$. La necesidad se obtiene
evaluando (D.1) en esos mismos vectores duales. En ambos casos, estas
pruebas finitas producen una sola ley que satisface simultáneamente
todas las desigualdades de Poisson, por el Teorema 4.3.

### D.2. Retención completa en el pentágono

Sea $z$ el vector cíclico de correlaciones de aristas al cuadrado de una matriz en $\mathcal R(C_5)$. Las coordenadas adyacentes suman a lo sumo uno por la desigualdad de Bessel. También $z(E)\le2$, pues la imagen cuadrática pertenece al politopo de matchings [2]. El grafo de compatibilidad es a su vez un pentágono. Por tanto, se satisface la prueba del vector de mitades y resta demostrar (D.2).

Para $|S|\le1$, el resultado es inmediato. Para dos aristas que se encuentran, se usa la cota de suma adyacente. Para dos aristas disjuntas, se usa

$$
1-u-v+2uv=(1-u)(1-v)+uv\ge0
\qquad(0\le u,v\le1).
\tag{D.3}
$$

Tres aristas consecutivas, con correlaciones al cuadrado $a,b,c$, forman un camino inducido de cuatro vértices. Su determinante principal da $1-a-b-c+ac\ge0$, que implica (D.2). Cualquier otro conjunto de tres aristas consta de un par adyacente y una arista disjunta de ambas; se aplica (D.3) a la suma del par y a la tercera coordenada.

Para cuatro aristas sucesivas $a,b,c,d$, sea $x=1-b-c\ge0$. Los dos determinantes principales de caminos de cuatro vértices dan holguras no negativas

$$
u=x-a(1-c),\qquad v=x-d(1-b).
$$

Escribiendo $F=F_z(S)=x-a(1-2c)-d(1-2b)+2ad$, la expansión directa da

$$
xF=uv+acv+bdu+ad(1-3bc).
\tag{D.4}
$$

Todos los términos son no negativos, porque

$$
1-3bc=\tfrac14+\tfrac34(b-c)^2
+\tfrac34(1-b-c)(1+b+c)\ge\tfrac14.
$$

Si $x>0$, esto demuestra $F\ge0$. Si $x=0$ y $b,c<1$, las restricciones de holgura fuerzan $a=d=0$, lo que da $F=0$. Los dos extremos restantes son $b=1,c=0$, que fuerza $a=0$ y da $F=d$, y $c=1,b=0$, que fuerza $d=0$ y da $F=a$. Así, la prueba de cuatro aristas vale en todo el dominio cerrado.

Para las cinco aristas, sea $s$ la mayor suma adyacente. Si $s\ge1/2$, se etiqueta un par adyacente que la alcanza como $b,c$. La expresión de cuatro aristas anterior es no negativa, y añadir la coordenada restante $e$ la cambia en $e(2s-1)\ge0$. Si $s\le1/2$, sea $m=\sum_i z_i$, con índices cíclicos. Una segunda identidad da directamente la prueba de soporte completo:

$$
\begin{aligned}
F_z(E(C_5))={}&(m-1)^2+\sum_i z_i^2\\
&+\sum_i(z_i+z_{i+1})
\bigl(\tfrac12-z_i-z_{i+1}\bigr)\ge0.
\end{aligned}
\tag{D.5}
$$

Los últimos factores son no negativos en este caso. Por tanto, se satisfacen todas las pruebas duales. El Teorema 4.3 da retención cuadrática completa, y la retención independiente da retención completa para todo $r\ge2$. Como los factores de retención son a lo sumo uno, $\kappa_r(C_5)=1$.

La distinción respecto de la imagen convexificada es esencial. En tres aristas sucesivas, se toman coordenadas $(1/4,3/4,1/4)$ y se fijan las otras dos en cero. Este vector es la combinación convexa, con coeficientes $1/4$ y $3/4$, del matching sobre las dos aristas exteriores y del matching de una sola arista central. Así, pertenece a $\mathcal H_2(C_5)=P_M(C_5)$. Su única coordenada de par positiva tendría que ser al menos $1/4$, pero su capacidad en (4.2) es $2(1/4)^2=1/8$. No es Poisson-admisible.

### D.3. Reducción al cuadrado de los bloques de ancho dos

En $K_{2,m}$, sean $x=(x_i)$ e $y=(y_i)$ las dos filas de correlaciones al cuadrado. La ortogonalidad de las hojas y de los dos vértices de la parte de tamaño dos da

$$
x_i,y_i\ge0,\qquad
\sum_i x_i\le1,\qquad\sum_i y_i\le1,\qquad
x_i+y_i\le1.
\tag{D.6}
$$

De hecho, el argumento siguiente se aplica a todos los datos que satisfacen (D.6). Se fija $p=r/2\ge1$ y $0\le t\le\kappa_r(C_4)$, y se define $a_i=tx_i^p$, $b_i=ty_i^p$. La compatibilidad es bipartita: solo son compatibles entradas de filas opuestas y columnas distintas. Para cada prueba binaria, fijar en cero las entradas omitidas preserva (D.6). Por tanto, basta demostrar (D.2) sobre todo el soporte restante. Con $A=\sum_i a_i$ y $B=\sum_i b_i$, esto equivale a

$$
T:=A+B-2AB+2\sum_i a_ib_i\le1.
\tag{D.7}
$$

Se fija la primera fila. Entonces

$$
T=A+t\sum_i(1-2A+2a_i)y_i^p.
$$

Se elimina cada coordenada de la segunda fila con coeficiente negativo, lo cual no puede disminuir $T$. Sobre el politopo restante
$0\le y_i\le1-x_i$, $\sum_i y_i\le1$, el objetivo es convexo, de modo que un vértice alcanza su máximo. En un vértice, a lo sumo una coordenada positiva está estrictamente por debajo de su capacidad, pues dos de ellas permitirían perturbaciones opuestas. Si dos coordenadas positivas alcanzan sus capacidades, suman $2-x_i-x_j\ge1$, sin dejar espacio para una tercera coordenada positiva. Por tanto, la segunda fila puede reemplazarse por una con a lo sumo dos entradas positivas sin disminuir $T$. Se aplica el mismo argumento a la primera fila manteniendo fija esta segunda fila. Ambas filas tienen ahora a lo sumo dos entradas positivas y (D.6) sigue cumpliéndose.

Siempre $A,B\le t\le1$. Si los dos soportes son disjuntos, entonces
$1-T=(1-A)(1-B)+AB\ge0$. Si su unión tiene tamaño a lo sumo dos, los datos antes de tomar potencias satisfacen los presupuestos de un cuadrado. Sean $u,v$ los máximos de sus dos pares opuestos. Toda elección entre pares distintos es adyacente, por lo que $u+v\le1$. Así, los datos están dominados por el vector alternado de correlaciones de Gram al cuadrado $(1-v,v,1-v,v)$ de la demostración del Teorema 4.7. Tomar potencias $p$ preserva la dominación. La curva del cuadrado y la retención independiente prueban (D.7).

El único caso restante tiene una columna compartida y una columna exclusiva en cada fila. Se denotan por $x,y$ las coordenadas compartidas antes de tomar potencias, de modo que $x+y\le1$, y se escribe $a=tx^p$, $b=ty^p$. Si $U,V$ son los marginales de potencias en las columnas exclusivas, entonces $1-T$ es afín por separado en

$$
0\le U\le t(1-x)^p,\qquad
0\le V\le t(1-y)^p.
\tag{D.8}
$$

En cualquier esquina con $U=0$ o $V=0$, quedan a lo sumo dos columnas y se aplica el caso del cuadrado. En la cuarta esquina, al menos uno de $x,y$ es a lo sumo $1/2$. Así, $U\ge a$ o $V\ge b$. Con $A=a+U$ y $B=b+V$, se tiene $AB\ge2ab$, y

$$
1-T=(1-A)(1-B)+AB-2ab\ge0.
\tag{D.9}
$$

Aquí $A,B\le1$ también en esa esquina, pues $x^p+(1-x)^p\le1$ y su análoga para $y$ valen para $p\ge1$. La afinidad por separado demuestra todo el rectángulo. Esto completa todas las pruebas binarias y da $\kappa_r(K_{2,m})\ge\kappa_r(C_4)$.

Para la desigualdad inversa, se extiende cualquier matriz de Gram con soporte en el cuadrado a $K_{2,m}$ asignando a cada hoja añadida un nuevo vector unitario ortogonal. Restringir una ley de matchings al cuadrado preserva sus marginales y todas las desigualdades de productos Poisson. Por tanto, $\kappa_r(K_{2,m})\le\kappa_r(C_4)$. Esto demuestra la Proposición 4.8.

### D.4. La clasificación de bloques

Sea $B$ un grafo 2-conexo no trivial, libre de triángulos y con $\nu(B)\le2$. Si no es bipartito, un ciclo impar tiene longitud al menos cinco y a lo sumo cinco, pues un ciclo de longitud al menos siete contiene un matching de tamaño tres. Así, $B$ contiene $C_5$. Una cuerda formaría un triángulo. Una arista que uniera ese ciclo con un vértice exterior, junto con un matching perfecto de los cuatro vértices restantes del ciclo, daría un matching de tamaño tres. Por conectividad, $B=C_5$.

Si $B$ es bipartito, el teorema de matching bipartito da una cobertura de vértices de tamaño dos. Si sus vértices están en partes opuestas, toda arista incide en uno de dos centros opuestos, lo que produce un bosque y contradice la 2-conectividad. Así, la cobertura pertenece a una misma parte. Cada vértice de la otra parte tiene grado al menos dos y es adyacente a ambos vértices de la cobertura. No puede haber otro vértice en la parte de la cobertura, pues quedaría aislado. Por tanto, $B=K_{2,m}$ con $m\ge2$. Esto demuestra la clasificación usada en el Corolario 4.9.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) asistió en el desarrollo y la comprobación de los argumentos, la formalización de los resultados en Lean y la preparación del manuscrito, mientras que Claude (Anthropic) ayudó a auditar las demostraciones y revisar el texto. El autor conserva la responsabilidad por los argumentos, las referencias, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

1. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Paper I, Preprint 1.0.1. [DOI: 10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117).
2. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Paper II, Preprint 1.0. [DOI: 10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172).
3. J. P. Traverso Gianini. *Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity*. Paper III, Preprint 1.0. [DOI: 10.5281/zenodo.24989840](https://doi.org/10.5281/zenodo.24989840). [Fuente versionada](https://github.com/jtraverso/lovasz-theta/tree/paper-iii-v1.0/preprints/PSD-QUADRATIC-III).
4. E. Howorka. A characterization of ptolemaic graphs. *Journal of Graph Theory* **5**(3) (1981), 323–331. [DOI: 10.1002/jgt.3190050314](https://doi.org/10.1002/jgt.3190050314).
5. V. Nikiforov. *An extension of Maclaurin's inequality*. [arXiv:math/0608199](https://arxiv.org/abs/math/0608199).
6. R. Gandhi, S. Khuller, S. Parthasarathy, and A. Srinivasan. Dependent rounding and its applications to approximation algorithms. *Journal of the ACM* **53** (2006), 324–360. [DOI: 10.1145/1147954.1147956](https://doi.org/10.1145/1147954.1147956). [Manuscrito de los autores](https://www.cs.umd.edu/~srin/PDF/2005/depround-dec05.pdf).
7. C. Chekuri, J. Vondrák, and R. Zenklusen. Dependent randomized rounding via exchange properties of combinatorial structures. *Proceedings of FOCS 2010*, 575–584. [DOI: 10.1109/FOCS.2010.60](https://doi.org/10.1109/FOCS.2010.60). [Manuscrito de los autores](https://chekuri.cs.illinois.edu/papers/swap-rounding-focs.pdf).
8. T. S. Motzkin and E. G. Straus. Maxima for graphs and a new proof of a theorem of Turán. *Canadian Journal of Mathematics* **17** (1965), 533–540. [DOI: 10.4153/CJM-1965-053-6](https://doi.org/10.4153/CJM-1965-053-6).
9. C. Ling, J. Nie, L. Qi, and Y. Ye. Biquadratic optimization over unit spheres and semidefinite programming relaxations. *SIAM Journal on Optimization* **20**(3) (2009), 1286–1310. [DOI: 10.1137/080729104](https://doi.org/10.1137/080729104). [Manuscrito institucional](https://ira.lib.polyu.edu.hk/bitstream/10397/4766/1/Ling_Biquadratic_optimization_unit.pdf).
10. K. Joag-Dev and F. Proschan. Negative association of random variables, with applications. *The Annals of Statistics* **11**(1) (1983), 286–295. [DOI: 10.1214/aos/1176346079](https://doi.org/10.1214/aos/1176346079).
11. Y. Yang and Q. Yang. On solving biquadratic optimization via semidefinite relaxation. *Computational Optimization and Applications* **53**(3) (2012), 845–867. [DOI: 10.1007/s10589-012-9462-2](https://doi.org/10.1007/s10589-012-9462-2). [Manuscrito cargado por los autores](https://www.researchgate.net/publication/257549040_On_solving_biquadratic_optimization_via_semidefinite_relaxation).
12. J. P. Traverso Gianini. *Poisson bounds for marked matchings and the optimal retained mass*. Preprint 1.0, 7 de diciembre de 2026. [Manuscrito versionado](https://github.com/jtraverso/poisson-matchings/blob/v1.0/preprints/POISSON/01_manuscript/poisson-matchings-en.md).
13. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25**(1) (1979), 1–7. [Artículo original](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf).
14. L. Lovász, M. Saks, and A. Schrijver. Orthogonal representations and connectivity of graphs. *Linear Algebra and its Applications* **114–115** (1989), 439–454. [DOI: 10.1016/0024-3795(89)90475-8](https://doi.org/10.1016/0024-3795(89)90475-8). [Artículo original](https://ir.cwi.nl/pub/10069/10069D.pdf).
15. U. Feige and J. Vondrák. Approximation algorithms for allocation problems: Improving the factor of $1-1/e$. *Proceedings of the 47th IEEE Symposium on Foundations of Computer Science (FOCS)*, 2006, 667–676. [Manuscrito de los autores](https://theory.stanford.edu/~jvondrak/data/alloc-focs.pdf).
16. C. Chekuri, J. Vondrák, and R. Zenklusen. *Submodular function maximization via the multilinear relaxation and contention resolution schemes*. [arXiv:1105.4593v5](https://arxiv.org/abs/1105.4593v5), 2014.
17. S. Bruggmann and R. Zenklusen. *An optimal monotone contention resolution scheme for bipartite matchings via a polyhedral viewpoint*. [arXiv:1905.08658v1](https://arxiv.org/abs/1905.08658v1), 2019.
18. P. Nuti and J. Vondrák. Towards an optimal contention resolution scheme for matchings. *Mathematical Programming* **210**(1) (2025), 761–792. [DOI: 10.1007/s10107-024-02178-w](https://doi.org/10.1007/s10107-024-02178-w). [arXiv:2211.03599v2](https://arxiv.org/abs/2211.03599v2).
19. H. Finner. A generalization of Hölder's inequality and some probability inequalities. *Annals of Probability* **20**(4) (1992), 1893–1901. [DOI: 10.1214/aop/1176989534](https://doi.org/10.1214/aop/1176989534).
20. H.-J. Schmidt. *Theory of ground states for classical Heisenberg spin systems III*. [arXiv:1707.06512v2](https://arxiv.org/abs/1707.06512v2) (2017).
