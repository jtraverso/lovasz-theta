# Dualidad semidefinida con óptimos alcanzados y cajas de perturbación exactas para el número theta de Lovász

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Nota de investigación · Borrador 0.1 para revisión del autor · 8 de diciembre de 2026**  
**Repositorio:** https://github.com/jtraverso/lovasz-theta

## Resumen

Para un grafo finito no vacío, el programa semidefinido de traza uno que define el número theta de Lovász tiene un óptimo dual alcanzado. Esta nota presenta una demostración directa para una matriz objetivo real simétrica arbitraria y la formaliza en Lean. Una perturbación de la identidad escalada realiza una caja completa de coordenadas de aristas. La separación del hipógrafo resultante en su óptimo produce un funcional de soporte cuyo coeficiente de la función objetivo es positivo. Sus coeficientes de aristas determinan un certificado dual en el valor primal exacto, sin tomar límites de certificados duales aproximados. Un segundo resultado caracteriza la positividad semidefinida robusta para un centro diagonal escalar y una envolvente simétrica no negativa entrada a entrada: basta comprobar la matriz de la envolvente inferior. Para un grafo, esto da un criterio matricial exacto para la caja de coordenadas de aristas. La interpretación espectral da el radio $1/(n\rho(A_G))$ si el grafo tiene alguna arista. El criterio matricial, los resultados de alcanzabilidad y los lemas reutilizables de separación y perturbación están verificados en Lean 4.36.0; las veintiuna declaraciones seleccionadas utilizan solo los tres axiomas estándar. La contribución es una demostración formal modular de la dualidad semidefinida clásica y de sus ingredientes de matrices de intervalo, con una aplicación posterior en teoría de grafos.

**Clasificación Matemática de Materias 2020.** Primaria 90C22, 68V20. Secundaria 05C50, 15A48.

**Palabras clave.** Número theta de Lovász, programación semidefinida, dualidad con óptimo alcanzado, matrices de intervalo, Lean.

## 1. Introducción

El número theta de Lovász [1] acota superiormente el número de independencia y la capacidad de Shannon de un grafo. Su representación semidefinida de traza uno y el programa dual asociado son clásicos; Rendl [3, capítulo 18] los obtiene utilizando la matriz estrictamente factible $I/n$. Esta nota aísla una demostración de la alcanzabilidad del dual que resulta apropiada para su reutilización en un asistente de pruebas. Utiliza la separación geométrica [2, secciones 5.2–5.3] y una perturbación cuantitativa de la misma matriz $I/n$.

En toda la nota, $G=(V,E)$ es un grafo simple finito, $n=|V|\ge1$, y todas las matrices son reales e indexadas por $V$. Denotamos por $I$ la identidad, por $J$ la matriz de unos y por $\langle C,X\rangle=\sum_{i,j}C_{ij}X_{ij}$. Sea $C$ simétrica y pongamos

$$
\begin{aligned}
\mathcal F(G)&=\{X\succeq0:\operatorname{tr}X=1,\quad
 X_{ij}=0\text{ para }ij\in E\},\\
p_C(G)&=\sup_{X\in\mathcal F(G)}\langle C,X\rangle .
\end{aligned}
\tag{1.1}
$$

Para $C=J$, este es $\vartheta(G)$ en la convención de traza uno.

**Teorema 1.1 (dualidad con óptimo alcanzado).** El supremo en (1.1) es un máximo y

$$
p_C(G)=\min\{t\in\mathbb R:\ tI-C+Y\succeq0,\ 
 Y_{ij}=0\text{ si }ij\notin E\}.
\tag{1.2}
$$

El mínimo se toma sobre $t$ e $Y$. Una matriz factible $Y$ es simétrica, pues $C$ y $tI-C+Y$ lo son. En particular, existe un certificado con $t=p_C(G)$.

La demostración hace explícita la positividad del multiplicador de la función objetivo. Para ello las perturbaciones se indexan por *todos los pares ordenados* de vértices y solo se restringen sus promedios simétricos en las aristas. No es necesario elegir una orientación de las aristas, construir un cociente por las coordenadas redundantes ni emplear un solucionador SDP abstracto en la demostración formal.

El tamaño exacto de una caja de perturbación se relaciona con la teoría de matrices de intervalo simétricas [4]. La sección 2 da un criterio de una sola matriz para toda la caja. La sección 3 utiliza una subcaja de radio positivo para demostrar el Teorema 1.1. La sección 4 describe la arquitectura formal y la aplicación que la motivó.

## 2. Una sola prueba para un intervalo de matrices

El siguiente hecho elemental es útil independientemente de los grafos.

**Teorema 2.1 (criterio de intervalo con centro diagonal).** Sea $W=W^T$ una matriz con entradas no negativas y sea $c\in\mathbb R$. Son equivalentes las condiciones

$$
\begin{aligned}
&cI+Z\succeq0\quad\text{para todo }Z=Z^T
                 \text{ con }|Z_{ij}|\le W_{ij},\\
&cI-W\succeq0.
\end{aligned}
\tag{2.1}
$$

**Demostración.** La necesidad resulta de tomar $Z=-W$. Recíprocamente, dado un vector real $v$, pongamos $a_i=|v_i|$. Cada sumando satisface

$$
Z_{ij}v_iv_j\ge -W_{ij}a_i a_j .
$$

Como $\sum_i v_i^2=\sum_i a_i^2$,

$$
v^T(cI+Z)v\ge a^T(cI-W)a\ge0 .
$$

La simetría da la positividad semidefinida requerida. $\square$

Para un grafo $G$, sea $A_G$ su matriz de adyacencia. Dado un arreglo $u=(u_{ij})$, definimos su parte simétrica de aristas por

$$
(S_G(u))_{ij}=
\begin{cases}
(u_{ij}+u_{ji})/2,&ij\in E,\\
0,&ij\notin E.
\end{cases}
\tag{2.2}
$$

En particular, su diagonal es nula. Si $\delta\ge0$ y $|u_{ij}|\le\delta$, entonces $|(S_G(u))_{ij}|\le\delta(A_G)_{ij}$. Recíprocamente, el arreglo con todas las entradas iguales a $-\delta$ da $S_G(u)=-\delta A_G$. El Teorema 2.1 da, por tanto, el siguiente criterio exacto.

**Corolario 2.2 (caja de coordenadas de aristas).** Para $\delta\ge0$,

$$
\begin{split}
&\frac1n I+S_G(u)\succeq0\quad
     \text{para todo }u\text{ con }|u_{ij}|\le\delta\\
&\hspace{25mm}\Longleftrightarrow\quad
     \frac1n I-\delta A_G\succeq0 .
\end{split}
\tag{2.3}
$$

Cada matriz de la primera línea tiene traza uno. La igualdad en (2.3) está incluida.

La interpretación espectral de (2.3) es inmediata. Para una matriz no negativa y simétrica $A_G$, su mayor valor propio es igual a su radio espectral: para todo vector real $v$, la desigualdad $|v^TA_Gv|\le |v|^TA_G|v|$ y la cota de Rayleigh dan la afirmación al evaluar los vectores propios. Si $G$ tiene una arista, el vector unitario con entradas positivas iguales en sus dos extremos tiene cociente de Rayleigh uno, de modo que $\rho(A_G)>0$. El mayor radio admisible en (2.3) es entonces

$$
\delta_G=\frac{1}{n\rho(A_G)} .
\tag{2.4}
$$

Para un grafo sin aristas, todo radio no negativo es admisible. La fórmula (2.4) es la consecuencia espectral clásica de la equivalencia matricial formal (2.3); la reformulación mediante valores propios no es una declaración auditada por separado en la biblioteca actual.

Para demostrar la dualidad basta utilizar $\delta=1/n^2$. En efecto, toda matriz simétrica $Z$ con $|Z_{ij}|\le\delta$ satisface

$$
\left|v^TZv\right|
\le\delta\sum_{i,j}|v_iv_j|
\le\delta n\sum_i v_i^2,
\tag{2.5}
$$

donde la última desigualdad resulta de sumar $2|v_iv_j|\le v_i^2+v_j^2$. Por tanto, la caja $|u_{ij}|\le1/n^2$ se realiza mediante las matrices semidefinidas positivas de traza uno $I/n+S_G(u)$. Esta cota es uniforme, incluidos los grafos sin aristas.

## 3. Dualidad en el óptimo

### 3.1. Compacidad y dualidad débil

Una matriz semidefinida positiva $X$ tiene una factorización de Gram real. En consecuencia,

$$
 |X_{ij}|\le\frac{X_{ii}+X_{jj}}{2}\le1
$$

cuando $\operatorname{tr}X=1$. La sección semidefinida positiva de traza uno es cerrada y está contenida en la caja compacta de matrices con entradas en $[-1,1]$. Su intersección con las restricciones de aristas es compacta. Una matriz con una entrada diagonal igual a uno y todas las demás nulas pertenece a $\mathcal F(G)$. Por tanto, la función objetivo lineal continua alcanza su máximo. En toda la sección de traza uno alcanza asimismo un mínimo finito; fijemos una cota inferior $L$ de ese mínimo.

Para la dualidad débil, supongamos $S=tI-C+Y\succeq0$ e $Y$ soportada en las aristas. Si $X\in\mathcal F(G)$, entonces $\langle Y,X\rangle=0$. El teorema del producto de Schur implica $S\odot X\succeq0$, de donde

$$
0\le\boldsymbol{1}^T(S\odot X)\boldsymbol{1}
=\langle S,X\rangle=t-\langle C,X\rangle .
\tag{3.1}
$$

En particular, $p_C(G)\le t$ para todo valor factible del dual.

### 3.2. Un funcional de soporte con coeficiente objetivo positivo

Sea $p=p_C(G)$ y consideremos el siguiente subconjunto convexo de $\mathbb R^{V\times V}\times\mathbb R$:

$$
\mathcal H=\left\{(u,z):
\begin{array}{l}
\text{existe }X\succeq0,\ \operatorname{tr}X=1,\\
X_{ij}=(u_{ij}+u_{ji})/2\text{ para }ij\in E,\\
z\le\langle C,X\rangle-L
\end{array}\right\}.
\tag{3.2}
$$

La convexidad resulta de mezclar las matrices asociadas con dos puntos de $\mathcal H$. Por (2.5) y la elección de $L$, el conjunto contiene

$$
\{u:|u_{ij}|<1/n^2\}\times(-\infty,0).
\tag{3.3}
$$

Este es un abierto no vacío en el espacio *completo* de coordenadas. La alcanzabilidad del primal da $(0,p-L)\in\mathcal H$. Este punto no es interior, pues todo $(0,z)\in\mathcal H$ cumple $z\le p-L$ por (1.1).

**Lema 3.1 (soporte no degenerado).** Existe un funcional lineal $f(u,z)=\ell(u)+\beta z$ con $\beta>0$ tal que

$$
\ell(u)+\beta z\le\beta(p-L)
\qquad ((u,z)\in\mathcal H).
\tag{3.4}
$$

**Demostración.** La separación geométrica de Hahn–Banach proporciona un funcional lineal de soporte no nulo en $(0,p-L)$, puesto que $\mathcal H$ es convexo y tiene interior no vacío. El punto $(0,p-L-1)$ pertenece a $\mathcal H$, por lo que la comparación con él implica $\beta\ge0$.

Si $\beta=0$, entonces $\ell(u)\le0$ para todo arreglo de coordenadas proyectadas realizado en $\mathcal H$. Para cualquier arreglo $x$, un $a>0$ suficientemente pequeño sitúa tanto $(ax,0)$ como $(-ax,0)$ en $\mathcal H$, por la caja cerrada obtenida de (2.5). Por tanto $\ell(x)=0$. Esto contradice $f\ne0$. Luego $\beta>0$. $\square$

La demostración del Lema 3.1 es abstracta: utiliza el interior no vacío, el punto inferior y la existencia de un múltiplo positivo de toda dirección proyectada a un nivel fijo. No depende del grafo ni de la función objetivo matricial.

### 3.3. Del funcional al certificado matricial

Sea $E^{ij}$ el arreglo elemental de coordenadas cuya única entrada no nula, igual a uno, está en $(i,j)$. Definimos $B_{ij}=\ell(E^{ij})$ en las aristas y $B_{ij}=0$ fuera de ellas. Para toda matriz semidefinida positiva $X$ de traza uno, tomemos $u_{ij}=X_{ij}$ en las aristas y cero fuera de ellas. Como $X$ es simétrica, el punto $(u,\langle C,X\rangle-L)$ pertenece a $\mathcal H$. Al sustituirlo en (3.4) y cancelar el desplazamiento se obtiene

$$
\langle C,X\rangle+\frac{\langle B,X\rangle}{\beta}\le p .
\tag{3.5}
$$

Sea

$$
Y=-\frac{B+B^T}{2\beta}.
\tag{3.6}
$$

El soporte de $Y$ está contenido en las aristas y $\langle Y,X\rangle=-\langle B,X\rangle/\beta$ para toda matriz simétrica $X$. De (3.5) se deduce que

$$
\langle pI-C+Y,X\rangle\ge0
$$

en toda la sección semidefinida positiva de traza uno. Para concluir que $pI-C+Y\succeq0$, basta evaluar $X=vv^T/\sum_i v_i^2$ para cada vector real no nulo $v$. Al multiplicar por $\sum_i v_i^2$ se obtiene la forma cuadrática no negativa requerida; el vector nulo es inmediato. La matriz es simétrica. La ecuación (3.6) es un certificado dual en el valor exacto $p$. Junto con (3.1) y la alcanzabilidad del primal, esto demuestra el Teorema 1.1. $\square$

## 4. Arquitectura formal y alcance

El desarrollo formal [10] utiliza Lean [5] y mathlib [6]. La demostración depende de la separación geométrica de Hahn–Banach, compacidad elemental, positividad matricial y el teorema del producto de Schur. No depende de un solucionador numérico de SDP ni de un límite de certificados duales aproximados. Sus componentes centrales son el lema abstracto de soporte no degenerado y el lema de perturbación matricial; pueden invocarse sin importar una demostración específica de grafos.

La motivación fue la formalización del Mycielskiano generalizado a toda altura [8]. El preprint original utilizaba la biblioteca *LovaszTheta* de Jinshan Mu [7]. Esa biblioteca obtiene primero un certificado dual para cada $t>\vartheta(G)$ y utiliza una subsucesión compacta de las matrices resultantes para alcanzar el óptimo. El argumento de esta nota utiliza en cambio un funcional de soporte en el óptimo. Se implementó de forma independiente sobre mathlib. Se conservan la atribución original y el preprint inmutable.

La especialización a theta de la nueva biblioteca se utilizó en un paquete separado de Palomar para los dos enunciados que aseguran la preservación del orden y la igualdad bajo el Mycielskiano generalizado. La compilación dependiente y su auditoría de setenta y seis declaraciones fueron exitosas, al igual que la preverificación mecánica de Palomar en la revisión [f046486](https://github.com/jtraverso/generalized-mycielski-theta/commit/f0464861030c54f1021b1955b4e84526e2f72be9) ([verificación](https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942)). Esta es una verificación distinta del paquete dependiente, no una aceptación por núcleos independientes de todas las extensiones de esta nota.

No se afirma que la dualidad fuerte ni la positividad de matrices de intervalo sean nuevas. El objetivo es exponer una interfaz pequeña y reutilizable para el argumento exacto y demostrar su uso en otro resultado formalizado. El empleo explícito de todos los pares ordenados de aristas evita asimismo elegir una orientación o un cociente en las definiciones formales.

## Apéndice A. Guía de la demostración formal

Todas las declaraciones de la tabla pertenecen al espacio de nombres \(\texttt{ThetaSDP}\). El enunciado matemático (1.2) se representa por \(\texttt{matrixOpt\_isLeast\_dual}\), junto con \(\texttt{exists\_matrixOpt\_maximizer}\). Este último representa el máximo incluso cuando la función objetivo toma valores negativos.

| Enunciado o ingrediente | Declaraciones de Lean |
|---|---|
| Sección factible compacta | entry_mem_Icc, feasible_isCompact |
| Máximo primal | exists_matrixOpt_maximizer |
| Perturbación matricial | psd_diagonal_add_of_entry_bound |
| Soporte no degenerado | support_positive_objective, exists_weighted_edge_support |
| Dualidad débil y alcanzada | matrixOpt_le_of_dual_certificate, exists_matrix_dual_certificate, matrixOpt_isLeast_dual |
| Especialización a theta | matrixOpt_allOnes, exists_dual_certificate |
| Criterios de intervalo y caja de aristas | robust_diagonal_psd_iff, edge_box_psd_iff |

La revisión exacta del código es [b59078552224526c06b5d43229495ab8034ca3c4](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4); su [ejecución de CI](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286) compiló la biblioteca con Lean 4.36.0 y la revisión de mathlib fijada en [6]. Las veintiuna declaraciones distintas seleccionadas en Audit.lean tienen salida de axiomas [propext, Classical.choice, Quot.sound]. El suplemento formal da la lista completa de declaraciones y los comandos de reproducción. La formalización anterior de la capacidad de Shannon [9] se conserva por separado; no es una dependencia lógica de estos resultados.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) asistió en el desarrollo y la comprobación de los argumentos, la preparación de la formalización en Lean, la resolución de problemas de módulos y compilación, y la redacción del manuscrito. Lean y mathlib se utilizaron para la verificación por el núcleo; GitHub Actions ejecutó la compilación fijada y las consultas de axiomas. La preverificación mecánica de Palomar verificó el paquete dependiente descrito por separado. Las demostraciones de esta nota no utilizan un solucionador numérico de SDP ni certificados numéricos. El autor sigue siendo responsable de los argumentos matemáticos, referencias, código y presentación, y debe revisar este borrador antes de su publicación. Ningún sistema de IA figura como autor.

## Referencias

1. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985).
2. S. Boyd and L. Vandenberghe. *Convex Optimization*. Cambridge University Press, 2004, Sections 5.2–5.3. [Sitio del libro](https://web.stanford.edu/~boyd/cvxbook/).
3. F. Rendl. Semidefinite relaxations for integer programming. In M. Jünger et al. (eds.), *50 Years of Integer Programming 1958–2008*. Springer, 2010, Chapter 18. [DOI](https://doi.org/10.1007/978-3-540-68279-0_18).
4. J. Rohn. Positive definiteness and stability of interval matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 175–184. [DOI](https://doi.org/10.1137/S0895479891219216).
5. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).
6. The mathlib community. *mathlib*, Lean library, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Código fuente](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
7. J. Mu. *LovaszTheta*. Lean library, revision `37019ecfa2c34ce22c8a9fe9f54e97efb01c71df`. [Código fuente](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df).
8. J. P. Traverso Gianini. *The Lovász theta number of generalized Mycielski graphs*. Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.24749843).
9. J. P. Traverso Gianini. *Lovász's bound on the Shannon capacity*. Palomar Registry, entry PALOMAR-2026-10-21-000003, version 1. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1).
10. J. P. Traverso Gianini. *ThetaSDP*, Lean library. Certified revision [`b590785`](https://github.com/jtraverso/lovasz-theta/tree/b59078552224526c06b5d43229495ab8034ca3c4), 2026. [Compilación y auditoría de axiomas](https://github.com/jtraverso/lovasz-theta/actions/runs/48048401286).
