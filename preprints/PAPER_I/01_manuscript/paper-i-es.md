# Completación semidefinida positiva robusta: reservas compatibles y dualidad con óptimo alcanzado en Lean

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo de investigación · Preprint 1.0.1 · 8 de diciembre de 2026**  
**DOI:** [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117)  
**Repositorio:** https://github.com/jtraverso/lovasz-theta

## Resumen

Dado un grafo finito con entradas arbitrarias en $[-1,1]$ sobre sus aristas, ¿qué traza basta para obtener una completación semidefinida positiva? Hay dos presupuestos posibles según si la diagonal puede depender de las entradas solicitadas o debe servir para todas las solicitudes. La dualidad caracteriza ambos. El presupuesto adaptativo es el máximo de la norma $\ell_1$, entrada a entrada, de una corrección dispersa normalizada. Las completaciones compatibles sobre estrellas proporcionan una diagonal común y mejoran las cotas por cubiertas fraccionales de vértices para los certificados del número theta de Lovász. Los presupuestos coinciden en grafos cordales, donde las coordenadas recíprocas dan un programa convexo y una fórmula cerrada para los grafos split completos. En $K_{2,m}$ con $m\ge2$, reservar la diagonal cuesta estrictamente más si y solo si $m$ es impar. En los grafos bipartitos completos, el presupuesto reservado es un múltiplo del número real de inclusión de conos de Nævdal y Woerdeman. Para $p\ge2$ y $q\ge2^{\lceil\log_2p\rceil}$, los presupuestos de $K_{p,q}$ coinciden si y solo si existe una matriz de signos de $p$ filas y $q$ columnas con filas ortogonales. En los ciclos de longitud $n\ge4$, el presupuesto adaptativo alcanza el valor reservado $n/\cos(\pi/n)$ que se deduce del teorema de dichos autores.

**Clasificación Matemática 2020.** Primarias 15A83, 90C22. Secundarias 68V20, 90C25, 05C50, 15B48, 65G40.

**Palabras clave.** Completación semidefinida positiva, presupuestos robustos de traza, conos semidefinidos positivos dispersos, dualidad cónica, número theta de Lovász, cubiertas fraccionales, Lean.

## 1. Introducción

Sea $G$ un grafo simple finito. En cada arista se prescribe simétricamente un número real de $[-1,1]$. Las restantes entradas de la matriz pueden elegirse libremente para obtener una completación semidefinida positiva (PSD). ¿Qué traza basta para toda solicitud de este tipo? En el problema adaptativo se puede elegir la diagonal una vez conocidas las entradas. En el problema reservado hay que elegir de antemano una diagonal que sirva para todas las solicitudes. Los presupuestos óptimos respectivos se denotan por $B_{\mathrm{ad}}(G)$ y $B_{\mathrm{res}}(G)$.

El primer resultado principal da la siguiente expresión dual exacta del presupuesto adaptativo (Teorema 10.1):

$$
B_{\mathrm{ad}}(G)=\max\{\|Y\|_1:I+Y\succeq0,\ 
Y_{ij}=0\text{ si }ij\notin E_G\},
$$

donde $\|Y\|_1=\sum_{i,j}|Y_{ij}|$ cuenta ambas orientaciones. La condición de diagonal común del Teorema 10.2 utiliza matrices PSD con el soporte prescrito y diagonales arbitrarias. El orden de las elecciones aparece así en las restricciones duales.

El segundo resultado principal construye diagonales comunes sumando completaciones PSD locales compatibles (Teorema 9.1). En un grafo libre de triángulos, una distribución de cada arista entre sus extremos, con $\alpha_{ij}+\alpha_{ji}=1$ y $\alpha_{ij}\ge0$, da la cota

$$
B_{\mathrm{res}}(G)\le
2\sum_i\left(\sum_{j\in N(i)}\alpha_{ij}^2\right)^{1/2}.
$$

Minimizar el miembro derecho es un programa de cono de segundo orden. Las mismas distribuciones acotan las correcciones PSD dispersas y mejoran las estimaciones por cubiertas fraccionales de vértices de la Sección 8.

Los dos presupuestos coinciden en los grafos cordales (Corolario 11.2). En $K_{2,m}$, para $m\ge2$, el Teorema 11.5 da

$$
\begin{aligned}
B_{\mathrm{ad}}(K_{2,m})&=2\sqrt{2\lfloor m/2\rfloor}
+2\sqrt{2\lceil m/2\rceil},\\
B_{\mathrm{res}}(K_{2,m})&=4\sqrt m.
\end{aligned}
$$

La desigualdad es estricta si y solo si $m$ es impar. La Sección 11.3 relaciona el presupuesto reservado en los grafos bipartitos completos con los números de inclusión de conos de Nævdal y Woerdeman [17, Sección 4] y con la norma max del bloque entre ambas partes. El presupuesto adaptativo se expresa mediante la norma nuclear. Para $q\ge 2^{\lceil\log_2 p\rceil}$ y $p\ge2$, los presupuestos de $K_{p,q}$ coinciden si y solo si existen $p$ filas de signos ortogonales de longitud $q$.

Los conos clásicos de matrices completables y de matrices PSD dispersas [13, 14, 17], junto con las factorizaciones de las normas nuclear y max [16], proporcionan dos descripciones de estos presupuestos. Cuando todas las entradas diagonales son uno, los vectores de arista realizables forman la proyección del elíptopo sobre las coordenadas de arista. Laurent y Varvitsiotis emplean esta proyección al estudiar las constantes de Grothendieck de grafos [18, Sección 2]. Aquí la diagonal es variable y el costo es su traza.

Lovász [1, Teorema 4] expresa el número theta de un grafo como el máximo de la suma de las entradas de una matriz PSD con traza uno y ceros en las aristas. En el dual, las restricciones sobre aristas dan lugar a coeficientes libres, y el mínimo se alcanza por [1, Teorema 3]. La prueba del Teorema 4 de Lovász utiliza separación en un espacio cuyas coordenadas son productos sobre aristas y un valor objetivo, todos obtenidos de matrices de rango uno. El mismo programa semidefinido aparece en [3, Sección 18.3.3 (Sección 3.3 en la versión del autor)].

Para los grafos de Mycielski generalizados, un certificado theta que alcanza el óptimo proporciona una coloración vectorial estricta óptima [7]. La prueba de este artículo separa en el óptimo y utiliza un entorno de perturbaciones factibles para asegurar que el coeficiente del objetivo es positivo.

Este paso vale también fuera del contexto de grafos. El programa de traza uno admite la matriz estrictamente factible $I/n$ y la relajación de Max-Cut admite $I$. En ambos casos pueden realizarse perturbaciones pequeñas de las igualdades manteniendo una cota inferior del objetivo. Este es el argumento geométrico habitual de la condición de Slater [2, Secciones 5.2.3, 5.3.2 y 5.9.1; 9, Sección 2.4]. Primero se formula en términos de conos y luego se deduce el teorema matricial utilizado en ambas aplicaciones.

Todas las matrices son reales. Para un conjunto finito no vacío $V$ de cardinal $n$, sea $\mathbb S^V$ el espacio de matrices simétricas indexadas por $V$. El emparejamiento $\langle C,X\rangle=\sum_{i,j\in V}C_{ij}X_{ij}$ coincide con $\operatorname{tr}(CX)$ para matrices simétricas. La notación $X\succeq0$ significa que $X$ es simétrica y $v^TXv\ge0$ para todo $v$. La notación $X\succ0$ exige desigualdad estricta para todo $v$ no nulo.

Sea $I_0$ un conjunto finito que indexa las igualdades. Sean $D_i\in\mathbb S^V$ para $i\in I_0$, y sea $C\in\mathbb S^V$. Se definen

$$
\mathcal A(X)_i=\langle D_i,X\rangle,\qquad
\mathcal A^*(y)=\sum_{i\in I_0}y_iD_i.
\tag{1.1}
$$

**Teorema 1.1 (dualidad semidefinida con mínimo alcanzado).** Supóngase que $\mathcal F=\{X\in\mathbb S^V:X\succeq0,\ \mathcal A(X)=b\}$ contiene una matriz $X_0\succ0$ y que el supremo del objetivo en $\mathcal F$ es finito. Entonces

$$
\sup_{X\in\mathcal F}\langle C,X\rangle
=
\min_{\substack{y\in\mathbb R^{I_0}\\
                    \mathcal A^*(y)-C\succeq0}}
\sum_{i\in I_0}y_i b_i.
\tag{1.2}
$$

El mínimo dual se alcanza. Si $\mathcal F$ es compacto, el supremo primal también es un máximo. Las matrices $D_i$ pueden ser linealmente dependientes.

Esta es una consecuencia clásica de la dualidad cónica bajo la condición de Slater. El teorema cónico que sigue permite un espacio primal normado real y un espacio de coordenadas de igualdad de dimensión finita con filas redundantes. Las aplicaciones lineales pueden ser discontinuas en el espacio primal completo. En las dos aplicaciones a grafos, la compacidad de las secciones factibles también garantiza que se alcance el máximo primal. El programa theta conserva ambas orientaciones de cada arista.

Las Secciones 2–5 demuestran que el óptimo dual se alcanza y aplican ese resultado a theta y a Max-Cut. La conexión con la completación aparece en la Sección 6. Una caja de perturbaciones realizables de radio $\delta$ acota la norma $\ell_1$ de un multiplicador óptimo por $(p-L)/\delta$, donde $p$ es el valor óptimo y $L$ una cota inferior de los objetivos de las matrices que realizan las perturbaciones. Para perturbaciones sobre aristas, construir tales matrices es un problema de completación PSD. Las Secciones 7–9 estudian cuánta masa diagonal basta para realizar la caja. La Sección 10 caracteriza los presupuestos exactos y la Sección 11 los calcula para varias familias de grafos. Las definiciones de la Sección 10.1 pueden servir de punto de entrada al problema de completación.

El [documento complementario](../05_formalization/companion-es.md) detalla el desarrollo en Lean 4 y mathlib [5, 6, 8]. Sus 153 declaraciones auditadas cubren la existencia del óptimo dual, los dos criterios de presupuesto, la completación con diagonal común bajo eliminación simplicial y las cotas exactas para grafos split completos y grafos con dos centros. Las identidades generales de normas para grafos bipartitos, el criterio de Hadamard parcial y la fórmula para ciclos se demuestran en las Secciones 11.3–11.4.

## 2. Separación en el supremo primal

Sean $M$ y $F$ espacios vectoriales reales, con $F$ normado, y sea $K\subseteq M$ convexo y cerrado bajo multiplicación por escalares no negativos. Sean $T:M\to F$ y $c:M\to\mathbb R$ lineales. Para un segundo miembro $b\in F$, supóngase que la sección factible es no vacía y que

$$
p=\sup\{c(X):X\in K,\ T(X)=b\}
\tag{2.1}
$$

es finito. Así, para todo $\eta>0$ existe un $X$ factible con $c(X)>p-\eta$, y todo valor objetivo factible es a lo sumo $p$. El cono contiene al cero por ser no vacío y cerrado bajo multiplicación por el escalar cero.

### 2.1. Un funcional de soporte con coeficiente objetivo positivo

**Lema 2.1 (soporte no degenerado).** Sea $\mathcal S\subseteq F\times\mathbb R$ convexo con interior no vacío. Supóngase que $(0,q)\notin\operatorname{int}\mathcal S$, que $(0,q-1)\in\mathcal S$ y que para cada $u\in F$ existe $a>0$ con $(au,0)\in\mathcal S$. Existe un funcional lineal continuo

$$
f(u,z)=\ell(u)+\beta z,\qquad \beta>0,
\quad
\ell(u)+\beta z\le\beta q\quad ((u,z)\in\mathcal S).
\tag{2.2}
$$

**Demostración.** El teorema geométrico de separación de Hahn–Banach en un espacio normado real proporciona un funcional lineal continuo no nulo $f$ que separa estrictamente el abierto convexo $\operatorname{int}\mathcal S$ del punto $(0,q)$. Todo punto de $\mathcal S$ pertenece a la clausura de su interior. En efecto, dados $s\in\mathcal S$ y un punto interior $v$, elíjase una bola de radio $r>0$ centrada en $v$ y contenida en $\mathcal S$. Para $0<a\le1$, la convexidad implica que la bola de radio $ar$ centrada en $(1-a)s+av$ está contenida en $\mathcal S$, y sus centros tienden a $s$ cuando $a$ tiende a cero. Por continuidad, $f(u,z)\le f(0,q)$ en $\mathcal S$.

Sean $\ell(u)=f(u,0)$ y $\beta=f(0,1)$. Por linealidad, $f(u,z)=\ell(u)+\beta z$. Al evaluar en $(0,q-1)$ se obtiene $\beta(q-1)\le\beta q$ y, por tanto, $\beta\ge0$. Si $\beta=0$, entonces $\ell(u)\le0$ siempre que $(u,z)\in\mathcal S$ para cierto $z$. Aplíquese la hipótesis a $u$ y a $-u$ para obtener números positivos $a$ y $a'$ tales que $(au,0),(-a'u,0)\in\mathcal S$. Se sigue que $a\ell(u)\le0$ y $-a'\ell(u)\le0$, luego $\ell(u)=0$. Esto vale para todo $u$, en contradicción con $f\ne0$. Así, $\beta>0$. $\square$

### 2.2. Un levantamiento local y el funcional dual

Supóngase que existen $\varepsilon>0$ y $L\in\mathbb R$ tales que

$$
\|u\|<\varepsilon
\ \Longrightarrow\
\exists X\in K:\quad T(X)=b+u,\quad c(X)\ge L .
\tag{2.3}
$$

La hipótesis se refiere a un entorno del segundo miembro. Las secciones perturbadas pueden carecer de compacidad y sus valores óptimos pueden no estar acotados.

**Teorema 2.2 (dualidad a partir de un levantamiento local).** Bajo (2.1) y (2.3), existe un funcional lineal $y:F\to\mathbb R$ tal que

$$
y(b)=p,\qquad c(X)\le y(T(X))\quad(X\in K).
\tag{2.4}
$$

En particular, se alcanza el mínimo dual.

**Demostración.** Considérese el hipógrafo trasladado

$$
\mathcal H=\{(u,z):\exists X\in K,\ 
 T(X)=b+u,\ z\le c(X)-L\}.
\tag{2.5}
$$

Si $X$ y $X'$ realizan dos puntos de $\mathcal H$, su combinación convexa realiza la combinación correspondiente de dichos puntos por la linealidad de $T$ y $c$. Por tanto, $\mathcal H$ es convexo. Por (2.3) contiene el abierto $B(0,\varepsilon)\times(-\infty,0)$. Si $(0,z)\in\mathcal H$, el elemento $X$ que lo realiza es factible para (2.1) y $z\le c(X)-L\le p-L$. Elíjase un $X$ factible con objetivo mayor que $p-1$. Este realiza $(0,p-L-1)\in\mathcal H$. El punto $(0,p-L)$ no es interior, pertenezca o no a $\mathcal H$, pues hay puntos arbitrariamente próximos justo encima de él con segunda coordenada mayor que $p-L$.

Para cada $u\in F$ elíjase $a>0$ suficientemente pequeño para que $\|au\|<\varepsilon$. El levantamiento local implica $(au,0)\in\mathcal H$. El Lema 2.1 proporciona ahora un funcional de soporte con $\beta>0$ en $(0,p-L)$. Para todo $X\in K$, el punto $(T(X)-b,c(X)-L)$ pertenece a $\mathcal H$, de modo que

$$
\ell(T(X)-b)+\beta(c(X)-L)\le\beta(p-L).
$$

Al cancelar el término común $-\beta L$, dividir por $\beta$ y definir $y=-\ell/\beta$ se obtiene

$$
c(X)-y(T(X))\le p-y(b)\qquad(X\in K).
\tag{2.6}
$$

Para todo $r\ge0$ se tiene $rX\in K$. Por linealidad, (2.6) implica $r(c(X)-y(T(X)))\le p-y(b)$. Si la expresión entre paréntesis fuera positiva, el miembro izquierdo superaría al derecho para $r$ suficientemente grande. Por tanto, $c(X)\le y(T(X))$ en $K$.

Tomando $X=0$ en (2.6) se obtiene $y(b)\le p$. Para todo $X$ factible, la desigualdad recién probada da $c(X)\le y(b)$. El supremo da la desigualdad recíproca $p\le y(b)$ y demuestra (2.4). Para cualquier otro $y'$ dual factible, el mismo argumento da $y'(b)\ge p$. Por tanto, $y$ minimiza el objetivo dual. El argumento vale incluso cuando no existe máximo primal. $\square$

### 2.3. La condición de Slater y las igualdades redundantes

**Teorema 2.3 (dualidad cónica de Slater).** Sean $M$ y $F$ espacios normados reales, con $F$ de dimensión finita. Sean $K$, $T$ y $c$ como antes. Si existe un punto $X_0\in\operatorname{int}K$ con $T(X_0)=b$ y el supremo (2.1) es finito, existe un funcional lineal $y:F\to\mathbb R$ tal que

$$
y(b)=p,\qquad c(X)\le y(T(X))\quad(X\in K).
\tag{2.7}
$$

Si $M$ tiene dimensión finita y la sección factible es compacta, existe además un maximizador primal $X_*$ con $c(X_*)=y(b)$.

**Demostración.** Supóngase primero que $T$ es sobreyectiva. Elíjase una base $(e_i)$ de $F$ y elementos $v_i\in M$ tales que $T(v_i)=e_i$. La aplicación lineal $P:F\to M$ determinada por $P(e_i)=v_i$ satisface $T\circ P=\operatorname{id}_F$. Es continua porque su dominio tiene dimensión finita. La composición $c\circ P$ es continua por la misma razón, aunque no se suponga que $c$ sea continua en $M$.

Sea $L=c(X_0)-1$. El conjunto

$$
\{u:X_0+P(u)\in\operatorname{int}K,\quad c(X_0)+(c\circ P)(u)>L\}
$$

es abierto y contiene al cero. Por tanto contiene alguna bola $B(0,\varepsilon)$. Para $u$ en esa bola, $X=X_0+P(u)$ pertenece a $K$, satisface $T(X)=b+u$ y cumple $c(X)>L$. Esto es precisamente (2.3), de modo que el Teorema 2.2 proporciona el funcional dual.

Si $T$ no es sobreyectiva, sea $R=\operatorname{range}T\subseteq F$. Como $b=T(X_0)$, puede considerarse $T$ como una aplicación sobreyectiva al espacio normado de dimensión finita $R$, con la misma sección factible y el mismo supremo del objetivo. La primera parte proporciona un funcional lineal $y_R$ sobre $R$. Extiéndase una base de $R$ a una base de $F$ y prolónguese $y_R$ por cero en los vectores añadidos. Para el funcional resultante $y$, tanto $y(b)$ como $y(T(X))$ coinciden con los correspondientes valores de $y_R$. Esto demuestra (2.7).

Cuando el espacio primal tiene dimensión finita, $c$ es continua. Sobre una sección factible compacta alcanza el máximo por el teorema del valor extremo. $\square$

Para el argumento de levantamiento local el cono puede no ser cerrado y las secciones perturbadas pueden no ser compactas. La dimensión finita del espacio de coordenadas de igualdad permite elegir una sección continua de $T$ en la que el objetivo también es continuo. Restringirse a la imagen es esencial, pues una caja de perturbaciones de dimensión completa puede ser irrealizable en las coordenadas originales si existen igualdades redundantes.

## 3. Paso a los programas semidefinidos

### 3.1. Un entorno de una matriz definida positiva

El cono semidefinido positivo tiene interior en el espacio de matrices simétricas. En el espacio de todas las matrices reales debe considerarse el interior relativo a dicho subespacio. Se utiliza la norma máxima entrada a entrada en $\mathbb S^V$. Si la perturbación simétrica $Z$ satisface $|Z_{ij}|\le\delta$ y $\delta\ge0$, entonces

$$
\begin{aligned}
|v^TZv|
&\le\delta\sum_{i,j}|v_iv_j|\\
&\le\frac{\delta}{2}\sum_{i,j}(v_i^2+v_j^2)
=\delta n\sum_i v_i^2 .
\end{aligned}
\tag{3.1}
$$

La segunda desigualdad se deduce de $(|v_i|-|v_j|)^2\ge0$.

Si $X_0\succ0$, sea $\eta>0$ su menor autovalor. Por el teorema espectral, $X_0-\eta I\succeq0$. Siempre que $Z$ sea simétrica y $\|Z\|_\infty<\eta/n$, (3.1) da

$$
v^T(\eta I+Z)v\ge
(\eta-n\|Z\|_\infty)\sum_i v_i^2\ge0.
$$

Se sigue que $X_0+Z=(X_0-\eta I)+(\eta I+Z)$ es semidefinida positiva. Así, $X_0$ es interior al cono relativamente a $\mathbb S^V$.

### 3.2. El certificado dual matricial

**Demostración del Teorema 1.1.** El cono $K=\{X\in\mathbb S^V:X\succeq0\}$ es convexo, contiene al cero y es cerrado bajo multiplicación por escalares no negativos. Por la Sección 3.1, la hipótesis $X_0\succ0$ sitúa el punto factible en el interior del cono. El Teorema 2.3 con $T=\mathcal A$ y $c(X)=\langle C,X\rangle$ proporciona un funcional lineal sobre $\mathbb R^{I_0}$ de valor $p$ en $b$, donde $p$ es el supremo primal. Al evaluar el funcional en la base canónica se identifica con un vector $y$. Su valor en $u$ es $\sum_i y_i u_i$, por lo que (2.7) se escribe

$$
\begin{aligned}
\sum_i y_i b_i&=p,\\
\langle\mathcal A^*(y)-C,X\rangle&\ge0
\qquad (X\succeq0).
\end{aligned}
\tag{3.2}
$$

Sea $S=\mathcal A^*(y)-C$. Esta matriz es simétrica por la simetría de cada $D_i$ y de $C$. Al probar (3.2) sobre $vv^T$ se obtiene $v^TSv\ge0$ y, por tanto, $S\succeq0$. Equivalentemente, basta usar las matrices normalizadas de rango uno $vv^T/(v^Tv)$ con $v\ne0$, cada una de traza uno.

Para la dualidad débil, supóngase que $\widetilde X\in\mathcal F$ y que $\widetilde y$ satisface $\widetilde S=\mathcal A^*(\widetilde y)-C\succeq0$. El teorema del producto de Schur da $\widetilde S\odot\widetilde X\succeq0$. Al evaluar su forma cuadrática en el vector de unos se obtiene

$$
\begin{aligned}
0&\le\boldsymbol 1^T(\widetilde S\odot\widetilde X)\boldsymbol 1\\
 &=\langle\widetilde S,\widetilde X\rangle\\
 &=\sum_i\widetilde y_i b_i-\langle C,\widetilde X\rangle.
\end{aligned}
\tag{3.3}
$$

Así, todo valor primal factible es a lo sumo cualquier valor dual factible. La igualdad y la factibilidad de (3.2) prueban que el mínimo dual se alcanza en el supremo primal. Si la sección es compacta, el máximo primal se alcanza como en el Teorema 2.3. $\square$

Por ejemplo, considérese el supremo de $-X_{11}$ sobre las matrices semidefinidas positivas reales simétricas de tamaño $2\times2$ con $X_{12}=1$. La matriz con entradas diagonales dos y entradas fuera de la diagonal uno es estrictamente factible. Para todo $a>0$, la matriz con entradas diagonales $a$ y $1/a$ y entradas fuera de la diagonal uno es factible. El supremo es cero, pero $X_{11}=0$ implicaría $X_{12}=0$ por semidefinitud positiva. El multiplicador dual cero da una holgura factible de diagonal $(1,0)$ y objetivo cero. El ejemplo ilustra la diferencia entre la finitud del supremo y la existencia de un máximo primal.

Los dos programas sobre grafos comparten un argumento de compacidad. Si $X\succeq0$ y $X=R^TR$ es una factorización de Gram real, entonces

$$
|X_{ij}|
\le\sum_k|R_{ki}R_{kj}|
\le\frac12\sum_k(R_{ki}^2+R_{kj}^2)
=\frac{X_{ii}+X_{jj}}2 .
\tag{3.4}
$$

La desigualdad de Cauchy–Schwarz aplicada a la misma factorización da también

$$
|X_{ij}|^2\le X_{ii}X_{jj},\qquad
|X_{ij}|\le\sqrt{X_{ii}X_{jj}}\le\frac{X_{ii}+X_{jj}}2.
\tag{3.5}
$$

Para la última desigualdad basta elevar al cuadrado ambos miembros y usar $(X_{ii}-X_{jj})^2\ge0$. Todas las entradas diagonales son no negativas. En particular, la sección PSD de traza uno es cerrada y tiene sus entradas en $[-1,1]$, luego es compacta. El cono es cerrado porque la simetría y las desigualdades $v^TXv\ge0$ son condiciones cerradas.

## 4. El programa theta de Lovász

### 4.1. Todos los pares ordenados como filas de igualdad

Sea $G=(V,E_G)$ un grafo simple finito con al menos un vértice. Se escribe $ij\in E_G$ cuando $i$ y $j$ son adyacentes. Para $C$ simétrica, sea

$$
\begin{aligned}
\mathcal F(G)&=\{X\succeq0:\operatorname{tr}X=1,\ 
                      X_{ij}=0\text{ para }ij\in E_G\},\\
p_C(G)&=\max_{X\in\mathcal F(G)}\langle C,X\rangle.
\end{aligned}
\tag{4.1}
$$

El máximo existe por (3.4), por ser cerradas las restricciones sobre aristas y por la factibilidad de $I/n$. Para $C=J$, la matriz de unos, se obtiene el número usual $\vartheta(G)$.

**Corolario 4.1 (dualidad en grafos).** Para todo objetivo real simétrico $C$,

$$
p_C(G)=
\min\{t\in\mathbb R:\exists Y,\ tI-C+Y\succeq0,\ 
                  Y_{ij}=0\text{ si }ij\notin E_G\}.
\tag{4.2}
$$

El mínimo se alcanza.

**Demostración.** Indéxense las filas de igualdad por $\{*\}\sqcup(V\times V)$. Sea $E^{ij}$ la matriz cuya única entrada no nula vale uno y está en $(i,j)$. Defínase

$$
D_*=I,\quad b_*=1,\qquad
D_{ij}=
\begin{cases}
(E^{ij}+E^{ji})/2,&ij\in E_G,\\
0,&ij\notin E_G,
\end{cases}
\quad b_{ij}=0.
\tag{4.3}
$$

Para $X$ simétrica, $\langle D_{ij},X\rangle=X_{ij}$ en una arista y vale cero en otro caso. Así, $\mathcal A(X)=b$ expresa exactamente las condiciones de traza y de arista de (4.1). El sistema conserva ambas orientaciones de cada arista y tiene filas nulas para las no aristas. El Teorema 1.1 se aplica al sistema completo, pues $\mathcal F(G)$ es compacto y $I/n\succ0$ es factible.

Para el multiplicador óptimo $y$, sean $t=y_*$ y $Y=\sum_{i,j}y_{ij}D_{ij}$. Cada sumando de $Y$ tiene soporte en las aristas. La holgura dual es $tI-C+Y$ y el objetivo dual $\sum_r y_r b_r$ vale $t$. Por tanto, (1.2) da $t=p_C(G)$ con el certificado requerido. Recíprocamente, si $X\in\mathcal F(G)$ y $tI-C+Y\succeq0$ con $Y$ soportada en las aristas, entonces $\langle Y,X\rangle=0$. El argumento del producto de Schur de (3.3) da $\langle C,X\rangle\le t$. Esto demuestra (4.2). $\square$

Para $C=J$, (4.2) es el dual con mínimo alcanzado de Lovász [1, Teorema 3]. En su formulación, $\vartheta(G)$ es el mínimo del mayor autovalor de una matriz simétrica $A$ con $A_{ij}=1$ fuera de las aristas, incluida la diagonal. La elección $Y=J-A$ da el certificado de (4.2) en el óptimo.

### 4.2. El certificado óptimo para grafos de Mycielski

Karger, Motwani y Sudan [11] identifican el número cromático vectorial estricto con el número theta de Lovász del grafo complementario. Supóngase que $G$ tiene una arista y sea $t=\vartheta(\overline G)$. Por [1, Lema 3], $t\ge\alpha(\overline G)=\omega(G)\ge2$. Al aplicar el Corolario 4.1 a $\overline G$ con objetivo $J$ se obtiene

$$
Z=tI-J+Y\succeq0,\qquad Y_{ij}=0\ \text{si }ij\notin E_{\overline G}.
\tag{4.4}
$$

La diagonal de $Z$ vale $t-1$ porque el grafo carece de lazos. En una arista de $G$, que es una no arista del complementario, se tiene $Z_{ij}=-1$. Una factorización de Gram de $Z/(t-1)$ proporciona entonces vectores unitarios cuyos productos internos sobre las aristas de $G$ son todos iguales a $-1/(t-1)$.

Recíprocamente, sea $Q$ la matriz de Gram de una coloración vectorial estricta de parámetro $k$ con $k>1$. Entonces $Q\succeq0$, $Q_{ii}=1$ y $Q_{ij}=-1/(k-1)$ en las aristas de $G$. Sea $Y=(k-1)Q-kI+J$. Su diagonal y sus entradas en las aristas de $G$ son nulas, por lo que tiene soporte en $E_{\overline G}$. Como $kI-J+Y=(k-1)Q\succeq0$, la dualidad débil para $\overline G$ da $t\le k$. Así, el parámetro mínimo de la coloración se alcanza en $t$. Esta es la coloración vectorial estricta que interviene en el argumento de compresión para grafos de Mycielski generalizados en [7].

## 5. La relajación de Max-Cut

Para un conjunto finito no vacío $V$, el elíptopo es el conjunto de matrices PSD con diagonal uno. Dado un objetivo real simétrico $C$, considérese

$$
q_C=\max\{\langle C,X\rangle:X\succeq0,\ X_{ii}=1\ (i\in V)\}.
\tag{5.1}
$$

**Corolario 5.1 (dualidad con diagonal prescrita).** Para toda matriz real simétrica $C$,

$$
q_C=\min\left\{\sum_{i\in V}y_i:
                    \operatorname{diag}(y)-C\succeq0\right\},
\tag{5.2}
$$

y ambos óptimos se alcanzan.

**Demostración.** El elíptopo es cerrado. Por (3.4), todas sus entradas pertenecen a $[-1,1]$, luego es compacto. Equivalentemente, se puede multiplicar cada matriz factible por $1/n$ para emplear la cota de traza uno. La identidad es estrictamente factible. Tómense las filas de igualdad $D_i=E^{ii}$ y $b_i=1$. Su emparejamiento con $X$ da $X_{ii}$ y su suma adjunta es $\operatorname{diag}(y)$. El Teorema 1.1 da un maximizador primal y un vector dual tales que $\operatorname{diag}(y)-C\succeq0$ y $\sum_i y_i=q_C$. $\square$

En particular, sea $W=(w_{ij})$ una matriz simétrica de pesos de arista no negativos con ceros en las no aristas. Su laplaciana ponderada es $\mathcal L_W=\operatorname{diag}(\sum_j w_{ij})-W$. Para un vector de signos $s\in\{-1,1\}^V$,

$$
\left\langle\frac14\mathcal L_W,ss^T\right\rangle
=\frac14\sum_{i,j}w_{ij}(1-s_i s_j)
=\sum_{\substack{\{i,j\}\subseteq V\\s_i\ne s_j}}w_{ij}.
\tag{5.3}
$$

La última suma recorre pares no ordenados. Cada arista del corte contribuye dos veces a la suma precedente, con $1-s_i s_j=2$ en cada término. Los pesos diagonales no contribuyen. Al relajar la condición de vector de signos y conservar $X\succeq0$ y $X_{ii}=1$ se obtiene la relajación de Goemans–Williamson [12]. El Corolario 5.1 prueba que

$$
\max_{\substack{X\succeq0\\X_{ii}=1}}
\left\langle\frac14 \mathcal L_W,X\right\rangle
=
\min_{\operatorname{diag}(y)-\mathcal L_W/4\succeq0}\sum_i y_i,
\tag{5.4}
$$

y ambos óptimos se alcanzan. La identidad dual vale para cualquier matriz real simétrica $W$. Los pesos de arista no negativos dan la interpretación habitual de Max-Cut.

Por ejemplo, considérese el triángulo con pesos unitarios. En este caso $\mathcal L_W=3I-J$, y

$$
X=\frac32 I-\frac12J,\qquad y_i=\frac34\quad(i\in V)
$$

forman un par primal-dual factible. Los autovalores de $X$ son $0,3/2,3/2$, su diagonal es uno y la holgura dual es $J/4\succeq0$. Como $\langle J,X\rangle=0$, el valor primal es $(3/4)\operatorname{tr}X=9/4=\sum_i y_i$. La relajación vale $9/4$ y el corte máximo tiene peso dos. El par de certificados permite comprobar la optimalidad directamente.

Los dos programas sobre grafos tienen aplicaciones de igualdad distintas y comparten el mismo teorema matricial de Slater. La Tabla 1 reúne las hipótesis y la forma de la holgura dual.

| Programa | Matriz estrictamente factible | Filas de igualdad | Holgura dual |
|---|---|---|---|
| Theta, objetivo simétrico arbitrario $C$ | $I/n$ | Traza y todas las coordenadas ordenadas de arista | $tI-C+Y$ |
| Elíptopo, objetivo simétrico arbitrario $C$ | $I$ | Coordenadas diagonales | $\operatorname{diag}(y)-C$ |
| Relajación ponderada de Max-Cut | $I$ | Coordenadas diagonales | $\operatorname{diag}(y)-\mathcal L_W/4$ |

*Tabla 1. El mismo teorema de dualidad matricial con óptimo alcanzado se aplica a las secciones de traza uno y de diagonal uno.*

## 6. Cotas cuantitativas de perturbación

El entorno que permite alcanzar el óptimo dual también da información sobre el tamaño de las variables duales. Este es un uso habitual de los multiplicadores en el análisis de perturbaciones y sensibilidad [2, Sección 5.6]. Primero se obtiene una cota a partir de una caja de coordenadas. Luego se calcula el mayor radio admisible para la perturbación sobre grafos considerada aquí.

### 6.1. Una caja acota los multiplicadores

**Teorema 6.1 (cota de los multiplicadores).** Sean $T:M\to\mathbb R^{I_0}$ y $c:M\to\mathbb R$ lineales, con $I_0$ finito, y sea $K\subseteq M$. Supóngase que $\delta>0$ y que para cada $u$ con $|u_i|\le\delta$ existe $X\in K$ tal que

$$
T(X)=b+u,\qquad c(X)\ge L.
\tag{6.1}
$$

Si un vector $y$ satisface $c(X)\le\sum_i y_i T(X)_i$ para todo $X\in K$ y se cumple $\sum_i y_i b_i=p$, entonces

$$
\|y\|_1=\sum_i|y_i|\le\frac{p-L}{\delta}.
\tag{6.2}
$$

**Demostración.** Tómese $u_i=-\delta$ si $y_i\ge0$ y $u_i=\delta$ en otro caso. Entonces $y_i u_i=-\delta|y_i|$. Un elemento $X$ de (6.1) satisface

$$
L\le c(X)\le\sum_i y_i(b_i+u_i)
=p-\delta\sum_i|y_i|.
$$

Reordenando y usando $\delta>0$ se obtiene (6.2). $\square$

En particular, si $p$ es el óptimo primal, la cota vale para todo multiplicador óptimo. Cuando hay igualdades redundantes, en general no es posible realizar en las coordenadas originales una caja de dimensión completa como la de (6.1). Sí se pueden emplear coordenadas en la imagen. Las extensiones de un multiplicador fuera de esa imagen pueden carecer de cota común.

El mismo cálculo acota el coeficiente normalizado del funcional de soporte del Lema 2.1. Supóngase que la caja de radio $\delta$ a altura cero está contenida en $\mathcal S$ y que en ella se cumple $f(u,0)=\ell(u)\le f(0,q)=\beta q$. Escríbase $\ell(u)=\sum_i a_i u_i$ y elíjase $u_i=\delta$ si $a_i\ge0$ y $u_i=-\delta$ en otro caso. Entonces $\delta\sum_i|a_i|\le\beta q$ y, por tanto, $\sum_i|a_i/\beta|\le q/\delta$. Así se puede acotar tanto el funcional construido por separación como un certificado dual dado.

### 6.2. Una sola prueba para un intervalo de matrices

Rohn [4] caracteriza la semidefinitud positiva de todas las matrices simétricas de un intervalo con centro simétrico $M_0$ y radio simétrico $W$ de entradas no negativas. Su criterio es $v^TM_0v-|v|^TW|v|\ge0$ para todo vector real $v$. Véase también el Teorema 1 de la versión del autor de [10]. Para un centro diagonal $D$ basta probar una matriz.

**Teorema 6.2 (criterio de intervalo con centro diagonal).** Sea $D$ una matriz diagonal real y sea $W=W^T$ con entradas no negativas. Entonces

$$
\begin{aligned}
&D+Z\succeq0\quad\text{para todo }Z=Z^T,\ |Z_{ij}|\le W_{ij}\\
&\hspace{20mm}\Longleftrightarrow\quad D-W\succeq0.
\end{aligned}
\tag{6.3}
$$

**Demostración.** Para la necesidad basta tomar $Z=-W$. Para la suficiencia, sea $a_i=|v_i|$ para un vector real $v$. Se tiene $Z_{ij}v_iv_j\ge-W_{ij}a_i a_j$ y $v^TDv=a^TDa$ porque $D$ es diagonal. Luego

$$
v^T(D+Z)v\ge a^TDa-\sum_{i,j}W_{ij}a_i a_j
=a^T(D-W)a\ge0.
$$

Por simetría, $D+Z\succeq0$. $\square$

El centro escalar $D=c_0 I$ es un caso particular.

Para una matriz simétrica no negativa $A_0$, denótese por $\rho(A_0)=\max_i|\lambda_i(A_0)|$ su radio espectral. Para $d\ge0$, el teorema espectral da $c_0 I-dA_0\succeq0$ si y solo si $d\lambda_i(A_0)\le c_0$ para cada $i$. Si la matriz es PSD, el Teorema 6.2 con $D=c_0I$ y $W=dA_0$ permite también la perturbación $Z=dA_0$. Así $c_0I+dA_0\succeq0$, lo que implica $-d\lambda_i(A_0)\le c_0$. Ambas desigualdades, tomadas sobre todos los autovalores, dan $d\rho(A_0)\le c_0$. Recíprocamente, esta cota implica $d\lambda_i(A_0)\le c_0$ para todo $i$, de donde

$$
c_0I-dA_0\succeq0
\quad\Longleftrightarrow\quad
d\rho(A_0)\le c_0 .
\tag{6.4}
$$

El criterio espectral se obtiene directamente del resultado sobre intervalos, sin recurrir a un autovector de Perron.

### 6.3. Radio de la perturbación sobre un grafo

Denótese por $A_G$ la matriz de adyacencia de $G$. Para una familia $u=(u_{ij})$ indexada por todos los pares ordenados, defínase

$$
(S_G(u))_{ij}=
\begin{cases}
(u_{ij}+u_{ji})/2,&ij\in E_G,\\
0,&ij\notin E_G.
\end{cases}
\tag{6.5}
$$

La matriz así definida es simétrica y tiene diagonal cero. La matriz $I/n+S_G(u)$ siempre tiene traza uno. El uso de todos los pares ordenados permite prescindir de una orientación de las aristas. Si $|u_{ij}|\le\delta$ para todo $i,j$, entonces $|S_G(u)_{ij}|\le\delta(A_G)_{ij}$. La familia constante $u_{ij}=-\delta$ da $S_G(u)=-\delta A_G$.

**Corolario 6.3 (radio exacto de perturbación del grafo).** Para $\delta\ge0$,

$$
\begin{split}
&\frac1nI+S_G(u)\succeq0\quad
 \text{para todo }u\text{ con }|u_{ij}|\le\delta\\
&\hspace{10mm}\Longleftrightarrow\quad
\frac1nI-\delta A_G\succeq0
\quad\Longleftrightarrow\quad
\delta\rho(A_G)\le\frac1n .
\end{split}
\tag{6.6}
$$

Si $G$ tiene alguna arista, el mayor radio admisible es

$$
\delta_G=\frac{1}{n\rho(A_G)}.
\tag{6.7}
$$

**Demostración.** La necesidad en la primera equivalencia se obtiene de la familia constante anterior. La suficiencia es el Teorema 6.2. La segunda equivalencia es (6.4). Si $G$ tiene una arista, $A_G\ne0$. Una matriz real simétrica es diagonalizable, luego en este caso no pueden anularse todos sus autovalores. Por tanto $\rho(A_G)>0$, y al dividir se obtiene (6.7), incluida la igualdad. Si $G$ carece de aristas, $S_G(u)=0$ para todo $u$ y cualquier radio no negativo es admisible. $\square$

El radio de (6.7) es óptimo para el levantamiento específico $u\mapsto I/n+S_G(u)$. Permitir completaciones PSD arbitrarias de traza uno da otro problema. Para comparar, elíjase un autovalor de $A_G$ de valor absoluto $\rho(A_G)$ y un autovector no nulo $v$ asociado. Si $|v_i|$ es una coordenada de valor absoluto máximo, la ecuación del autovector da $\rho(A_G)|v_i|\le\sum_{j:ij\in E_G}|v_j|\le\Delta(G)|v_i|$. Por tanto, $\rho(A_G)\le\Delta(G)\le n-1$. En un grafo con alguna arista se obtiene

$$
\delta_G\ge\frac1{n(n-1)}>\frac1{n^2}.
$$

Por (3.1), el radio menor $1/n^2$ basta para demostrar directamente la dualidad en grafos sin utilizar teoría espectral.

### 6.4. Cotas locales y globales para correcciones en las aristas

Sea $C$ simétrica y supóngase $S=tI-C+Y\succeq0$ con $Y$ soportada en $E_G$. Dado que $S$ y $C$ son simétricas, también lo es $Y$. Sea $m=|E_G|$ el número de aristas no ordenadas. La notación $\|Y\|_1=\sum_{i,j}|Y_{ij}|$ designa la suma entrada a entrada sobre pares ordenados y se distingue de la norma matricial inducida.

**Teorema 6.4 (cota local por una caja).** Supóngase que $\delta>0$ y $\delta\rho(A_G)\le1/n$. Para cada familia $u$ con $|u_{ij}|\le\delta$, sea $X(u)=I/n+S_G(u)$. Si $\langle C,X(u)\rangle\ge L$ en toda esta caja, cualquier corrección con el soporte prescrito que dé el valor dual factible $t$ satisface

$$
\|Y\|_1\le\frac{t-L}{\delta}.
\tag{6.8}
$$

**Demostración.** Elíjase $u_{ij}=-\delta$ si $Y_{ij}\ge0$ y $u_{ij}=\delta$ en otro caso. La familia es simétrica y cumple las restricciones de la caja. Por (6.6), $X=X(u)\succeq0$ y tiene traza uno. Sobre una arista $ij$ se cumple $X_{ij}=u_{ij}$, de modo que $Y_{ij}X_{ij}=-\delta|Y_{ij}|$. Fuera de las aristas se cumple la misma identidad porque $Y_{ij}=0$. Por tanto, $\langle Y,X\rangle=-\delta\|Y\|_1$.

El argumento del producto de Schur da

$$
0\le\langle S,X\rangle
=t-\langle C,X\rangle-\delta\|Y\|_1
\le t-L-\delta\|Y\|_1.
$$

Dividir por $\delta$ da (6.8). $\square$

La cota inferior del Teorema 6.4 solo se requiere sobre la familia explícita de perturbaciones. Al desarrollar el emparejamiento y utilizar $|S_G(u)_{ij}|\le\delta$ en las aristas, se obtiene la siguiente elección:

$$
L=\frac{\operatorname{tr}C}{n}
-\delta\sum_{(i,j):\,ij\in E_G}|C_{ij}|.
$$

Una cota inferior válida en toda la sección PSD de traza uno permite también una demostración elemental.

**Proposición 6.5 (cotas entrada a entrada).** En toda arista $ij$ se tiene

$$
|Y_{ij}|\le |C_{ij}|+t-\frac{C_{ii}+C_{jj}}2 .
\tag{6.9}
$$

Si además $L$ es una cota inferior global, es decir, $\langle C,X\rangle\ge L$ para todo $X\succeq0$ con $\operatorname{tr}X=1$, entonces

$$
|Y_{ij}|\le t-L\quad(ij\in E_G),\qquad
\|Y\|_1\le2m(t-L).
\tag{6.10}
$$

**Demostración.** La ausencia de lazos implica $S_{ii}=t-C_{ii}$, y sobre una arista se tiene $S_{ij}=Y_{ij}-C_{ij}$. Al aplicar (3.4) a $S$ se obtiene

$$
|Y_{ij}-C_{ij}|\le
t-\frac{C_{ii}+C_{jj}}2,
$$

y la desigualdad triangular demuestra (6.9). La estimación por la media geométrica de (3.5) da incluso la cota puntual más fuerte

$$
|Y_{ij}|\le |C_{ij}|+\sqrt{(t-C_{ii})(t-C_{jj})}.
\tag{6.11}
$$

Ambas entradas diagonales de la holgura son no negativas, de modo que la desigualdad entre las medias aritmética y geométrica compara esta cota directamente con (6.9).

Para la cota global, pruébese la hipótesis en $X=vv^T/(v^Tv)$ para cada $v$ no nulo. Se obtiene $v^T(C-LI)v\ge0$, luego $C-LI\succeq0$. Al sumar esta matriz a la holgura dual se obtiene

$$
S+(C-LI)=(t-L)I+Y\succeq0.
$$

Esta matriz tiene diagonal constante $t-L$ y sus entradas sobre aristas coinciden con las de $Y$. En particular, $t-L\ge0$. Al aplicar de nuevo (3.4) resulta $|Y_{ij}|\le t-L$ en cada arista. Fuera de ellas las entradas son nulas, y cada una de las $m$ aristas contribuye con dos entradas ordenadas. Esto demuestra (6.10). $\square$

**Proposición 6.6 (comparación con la estimación espectral).** Todo grafo finito no vacío satisface

$$
2m\le n\rho(A_G),
\tag{6.12}
$$

con igualdad si y solo si el grafo es regular. En consecuencia, si $L$ es una cota inferior global, la estimación (6.10) es al menos tan fuerte como (6.8) con el radio máximo (6.7).

**Demostración.** Por (6.4), $P=\rho(A_G)I-A_G\succeq0$. Al evaluar su forma cuadrática en el vector de unos se obtiene

$$
0\le\boldsymbol 1^TP\boldsymbol 1
=n\rho(A_G)-\sum_{i,j}(A_G)_{ij}
=n\rho(A_G)-2m.
$$

Si hay igualdad, una factorización de Gram $P=R^TR$ da $R\boldsymbol 1=0$ y, por tanto, $P\boldsymbol 1=0$. En consecuencia, $A_G\boldsymbol 1=\rho(A_G)\boldsymbol 1$, es decir, todos los vértices tienen el mismo grado. Recíprocamente, si el grado común es $d$, entonces $2m=nd$ y la cota por el grado máximo de la Sección 6.3 da $\rho(A_G)\le d$. La ecuación (6.12) da la desigualdad recíproca y completa la caracterización.

Para un grafo con alguna arista, sustituyendo $\delta=\delta_G$ en (6.8) se obtiene $n\rho(A_G)(t-L)$. Como $t-L\ge0$, (6.12) da la comparación. Si el grafo carece de aristas, $Y=0$. $\square$

**Corolario 6.7 (cota para los certificados theta).** Todo grafo finito no vacío posee un certificado dual óptimo y cada uno de esos certificados satisface

$$
\vartheta(G)I-J+Y\succeq0,\qquad
Y_{ij}=0\quad(ij\notin E_G),\qquad
\|Y\|_1\le2m\vartheta(G).
\tag{6.13}
$$

**Demostración.** El Corolario 4.1 proporciona un certificado óptimo para $C=J$ en $t=\vartheta(G)$. Para todo $X\succeq0$ se cumple $\langle J,X\rangle=\boldsymbol 1^TX\boldsymbol 1\ge0$, de modo que (6.10) se aplica con $L=0$. También puede usarse (6.9), que da $|Y_{ij}|\le1+\vartheta(G)-1=\vartheta(G)$ en las aristas. Sumando se obtiene el mismo resultado para cada corrección óptima. $\square$

Para el objetivo theta usual, la estimación elemental es por tanto al menos tan fuerte como $n\rho(A_G)\vartheta(G)$, y es estrictamente más fuerte en los grafos no regulares, puesto que $\vartheta(G)\ge1$ por la matriz diagonal factible concentrada en un vértice. Por ejemplo, la estrella $K_{1,3}$ da los factores $6$ y $4\sqrt3$, respectivamente. La optimalidad de (6.7) se refiere al levantamiento específico de las perturbaciones.

Para otros objetivos importa distinguir las cotas inferiores locales de las globales. Por ejemplo, en el grafo completo con $n\ge2$ y $C=\operatorname{diag}(1,0,\ldots,0)$, el valor primal es uno y la mejor cota inferior global es cero. En toda la caja de perturbaciones la diagonal es $1/n$, de modo que la cota inferior local es $1/n$. Con $\delta_G=1/[n(n-1)]$ la estimación local es $(n-1)^2$, frente a la cota global uniforme $n(n-1)$.

## 7. Reserva de la diagonal antes de la perturbación

El centro escalar $I/n$ trata por igual a todos los vértices, incluso si sus grados difieren mucho. La traza puede distribuirse de acuerdo con las entradas que se deban modificar. Hay dos problemas distintos según se fijen también las entradas fuera del soporte de la perturbación o se dejen libres para completar la matriz.

### 7.1. Un presupuesto ponderado exacto de traza

Sea $W$ una matriz simétrica de entradas no negativas y sea $s(W)=\sum_{i,j}W_{ij}$. Una reserva es una matriz diagonal no negativa $\operatorname{diag}(r)$ que debe ser una cota inferior de todas las matrices perturbadas en el orden semidefinido positivo.

**Teorema 7.1 (presupuesto para una reserva diagonal).** Sea $V$ no vacío y sea $B\in\mathbb R$. Existe una matriz diagonal $D$ con $\operatorname{tr}D=B$ tal que

$$
D+Z-\operatorname{diag}(r)\succeq0
\quad\text{para toda matriz simétrica }Z\text{ con }|Z_{ij}|\le W_{ij}
\tag{7.1}
$$

si y solo si

$$
s(W)+\sum_i r_i\le B.
\tag{7.2}
$$

En el caso de igualdad la diagonal queda determinada de manera única por $D_{ii}=r_i+\sum_jW_{ij}$. El enunciado algebraico vale para cualquier vector real $r$. Si $r$ es no negativo, la reserva proporciona un margen semidefinido positivo.

**Demostración.** Por el Teorema 6.2, (7.1) equivale a $P=D-\operatorname{diag}(r)-W\succeq0$. Evaluar $P$ en el vector de unos da $0\le B-\sum_i r_i-s(W)$ y prueba la necesidad.

Para la suficiencia, sea $b_0=B-\sum_i r_i-s(W)\ge0$ y tómese

$$
D_{ii}=r_i+\sum_jW_{ij}+\frac{b_0}{n}.
\tag{7.3}
$$

Su traza es $B$. Por simetría de $W$, para cada vector $v$ se tiene

$$
v^T\left(\operatorname{diag}\left(\sum_jW_{ij}\right)-W\right)v
=\frac12\sum_{i,j}W_{ij}(v_i-v_j)^2\ge0.
\tag{7.4}
$$

Al sumar $(b_0/n)I$ se conserva la semidefinitud positiva. En el caso de igualdad, $\boldsymbol 1^TP\boldsymbol 1=0$. Una factorización de Gram de $P$ da entonces $P\boldsymbol 1=0$. La coordenada de índice $i$ da la diagonal anunciada. $\square$

Por tanto, el costo de la reserva se suma al de la envolvente de perturbaciones. Una reserva positiva en cada vértice da una cota inferior definida positiva para todas las matrices de la caja.

**Corolario 7.2 (radio con diagonal optimizada).** Sea $G$ un grafo con $m>0$ aristas no ordenadas. Para $\delta\ge0$ existe una diagonal $D$ de traza uno tal que $D+S_G(u)\succeq0$ para cada familia con $|u_{ij}|\le\delta$ si y solo si $2m\delta\le1$. En particular, el mayor radio en esta familia es

$$
\delta_{\mathrm{diag}}=\frac1{2m},
\qquad D_{ii}=\frac{d_G(i)}{2m}
\quad\text{en el caso de igualdad}.
\tag{7.5}
$$

**Demostración.** La familia constante negativa da $S_G(u)=-\delta A_G$, y cada $S_G(u)$ admisible tiene entradas de valor absoluto a lo sumo $\delta A_G$. La condición es entonces la del Teorema 7.1 con $W=\delta A_G$, $B=1$ y $r=0$. La suma de la envolvente es $2m\delta$. La fórmula en el caso de igualdad se obtiene de (7.3). $\square$

Por (6.12), el radio optimizado es al menos el radio de centro escalar (6.7). Una reserva uniforme $r_i=\varepsilon/n$, con $0\le\varepsilon<1$, cambia el radio óptimo de esta familia a $(1-\varepsilon)/(2m)$. En un grafo sin aristas la caja no tiene efecto y se admite cualquier radio no negativo.

### 7.2. Completación libre de una estrella

Si $G$ es una estrella, el presupuesto diagonal del Corolario 7.2 fija en cero las entradas entre hojas. El problema de perturbación de theta prescribe solo las aristas y deja libres las demás entradas. La diferencia ya es significativa en una sola estrella. La siguiente construcción directa es un caso particular de la teoría clásica de completación PSD con soporte cordal [13], en el que se optimiza el presupuesto de traza.

Fíjense un centro $i\in V$ y números no negativos $w_j$ para $j\ne i$. Una solicitud prescribe las entradas fuera de la diagonal de una fila $r$, con $|r_j|\le w_j$. Las entradas entre los restantes vértices quedan libres. Escríbase

$$
Q=\sum_{j\ne i}w_j^2.
$$

**Teorema 7.3 (completación de una estrella con diagonal fija).** Supóngase que $B>0$. Existe una diagonal $d$ de suma $B$ tal que toda solicitud admite una completación simétrica semidefinida positiva $X$ con $X_{jj}=d_j$ y $X_{ij}=r_j$ para $j\ne i$, si y solo si

$$
Q\le\frac{B^2}{4}.
\tag{7.6}
$$

El mismo criterio vale cuando se permite que la diagonal dependa de la solicitud. Por tanto, fijarla de antemano conserva el costo óptimo de este problema.

**Demostración.** Para toda matriz semidefinida positiva $X$ de traza $B$, aplíquese (3.5) a los cuadrados de todas las entradas fuera de la diagonal de la fila $i$:

$$
\sum_{j\ne i}X_{ij}^2\le
X_{ii}\sum_{j\ne i}X_{jj}
=X_{ii}(B-X_{ii})\le\frac{B^2}{4}.
\tag{7.7}
$$

La última desigualdad se obtiene al desarrollar $(B-2X_{ii})^2\ge0$. Elegir la solicitud $r_j=w_j$ prueba la necesidad, incluso si la diagonal depende de ella.

Recíprocamente, supóngase (7.6), sea $a=B/2$ y resérvese la diagonal

$$
d_i=B-\frac{Q}{a},\qquad d_j=\frac{w_j^2}{a}\quad(j\ne i).
\tag{7.8}
$$

Estas entradas suman $B$ y satisfacen $d_i\ge a>0$. Para cada solicitud admisible $r$, defínase un vector $v$ por $v_i=1$ y $v_j=r_j/d_i$ para $j\ne i$. La matriz PSD de rango uno $R=d_i vv^T$ tiene las entradas prescritas fuera de la diagonal en la fila $i$. Su diagonal satisface $R_{ii}=d_i$ y, para $j\ne i$,

$$
R_{jj}=\frac{r_j^2}{d_i}\le\frac{w_j^2}{a}=d_j .
$$

Puede entonces sumarse la diagonal no negativa $\operatorname{diag}(d_j-R_{jj})$ a $R$. La matriz resultante $X$ tiene la diagonal prescrita, traza $B$ y la fila solicitada. La construcción vale para toda $r$ con el mismo vector $d$. $\square$

Más generalmente, si $d_i>0$ y $r_j^2\le d_i d_j$ para todo $j\ne i$, la misma matriz de rango uno y el mismo ajuste diagonal dan una completación. Para una fila prescrita concreta, (7.7) y la construcción con $w_j=|r_j|$ dan el criterio exacto de traza.

**Corolario 7.4 (radio uniforme de una estrella).** Sea $G=K_{1,m}$ con $m>0$ hojas. Con traza uno y todas las entradas en no aristas libres, el radio uniforme máximo es

$$
\delta_{\mathrm{star}}=\frac1{2\sqrt m}.
\tag{7.9}
$$

Para todas las solicitudes de este radio sirve la diagonal $d_i=1/2$ en el centro y $d_j=1/(2m)$ en cada hoja.

**Demostración.** Tómense $B=1$ y $w_j=\delta$ en el Teorema 7.3. La condición exacta es $m\delta^2\le1/4$. En el extremo, (7.8) da la diagonal indicada. $\square$

Para comparar, la matriz de adyacencia de una estrella tiene autovalores no nulos $\sqrt m$ y $-\sqrt m$. En los vectores constantes sobre las hojas actúa mediante la aplicación bidimensional $(x,y)\mapsto(my,x)$, y se anula en los vectores soportados en las hojas cuyas coordenadas suman cero. Así, $\rho(A_G)=\sqrt m$. El radio con centro escalar es $1/[(m+1)\sqrt m]$ y el radio con diagonal optimizada y ceros en las no aristas es $1/(2m)$. La Tabla 2 muestra los valores exactos.

| Número de vértices $n=m+1$ | Centro escalar | Diagonal optimizada, ceros en las no aristas | Diagonal reservada, completación libre | Mejora respecto del centro escalar |
|---:|---:|---:|---:|---:|
| 4 | $1/(4\sqrt3)$ | $1/6$ | $1/(2\sqrt3)$ | $2$ |
| 10 | $1/30$ | $1/18$ | $1/6$ | $5$ |
| 100 | $1/(100\sqrt{99})$ | $1/198$ | $1/(2\sqrt{99})$ | $50$ |
| 1000 | $1/(1000\sqrt{999})$ | $1/1998$ | $1/(2\sqrt{999})$ | $500$ |

*Tabla 2. Tres modelos de perturbación sobre una estrella. Los dos primeros fijan en cero las entradas en no aristas. El tercero las deja libres.*

La Figura 1 ilustra (7.9) para dos hojas. Fijemos la diagonal $(1/2,1/4,1/4)$ y escribamos $(x,y)=2\sqrt{2}(r_1,r_2)$ para las solicitudes normalizadas en ambas aristas. Si la entrada entre hojas se fija en cero, el complemento de Schur respecto de las hojas da $x^2+y^2\le1$. Si se permite elegirla, el valor $X_{23}=2r_1r_2$ hace diagonal el complemento de Schur respecto del centro. Así, todo el cuadrado $[-1,1]^2$ es factible. Con la misma diagonal, el radio de la mayor caja centrada de solicitudes aumenta en un factor $\sqrt{2}$.

![Solicitudes normalizadas factibles en una estrella de dos hojas](figures/star-box.png)

*Figura 1. Estrella de dos hojas con diagonal fija y traza uno. El sombreado indica las solicitudes factibles. El cuadrado de línea discontinua es la mayor caja centrada contenida en el disco. El vértice $(1,1)$ pasa a ser factible al liberar la entrada entre hojas.*

### 7.3. El orden de los cuantificadores

En el Teorema 7.3 la envolvente $w$ determina una diagonal $d$. A continuación, cada fila solicitada $r$ determina una completación $X(r)$ con esa diagonal.

$$
w\ \longrightarrow\ d\ \longrightarrow\
\text{toda fila admisible }r\ \longrightarrow\ X(r).
\tag{7.10}
$$

Por tanto, una estrella proporciona una diagonal que sirve para cualquier solicitud local. La Sección 9 exige este mismo orden de elección para cada completación local.

Fijar en cero las entradas en no aristas da un costo aditivo en las cotas de las aristas. Si se dejan libres, la estrella comparte una coordenada central entre sus hojas y el costo es proporcional a la norma euclídea de la envolvente. Para sumar tales completaciones en un grafo mayor, cada una debe preservar las entradas de arista asignadas a las otras. La Sección 9 da la construcción y la Sección 10 caracteriza el óptimo.

## 8. Cotas a partir de la estructura del soporte

La estimación uniforme (6.10) cuenta cada arista por separado. Cuando los vecinos de un vértice forman un conjunto independiente, las entradas de la fila correspondiente satisfacen una restricción adicional de ortogonalidad. Podemos aprovecharla antes de sumar las cotas sobre el grafo.

### 8.1. Vecindades independientes

**Lema 8.1 (cota por fila).** Sea $S=aI+Y\succeq0$, donde $Y$ tiene soporte en las aristas de un grafo simple $G$. Si la vecindad de $i$ es independiente, entonces

$$
\sum_jY_{ij}^2\le a^2,\qquad
\sum_j|Y_{ij}|\le a\sqrt{d_G(i)}.
\tag{8.1}
$$

**Demostración.** Las entradas diagonales de $S$ son iguales a $a$, de modo que $a\ge0$. Cuando $a=0$, (3.5) obliga a que todas las entradas sean cero. Supongamos que $a>0$. La matriz $Y$ es simétrica. Escribamos $q_j=Y_{ij}$, de modo que $q_i=0$ y el soporte de $q$ está contenido en la vecindad de $i$. Sea $v=ae_i-q$, donde $e_i$ es el vector coordenado de índice $i$. La independencia de la vecindad da $q^TYq=0$ y la simetría da $e_i^TYq=\sum_jY_{ij}^2$. Al desarrollar la forma cuadrática se obtiene

$$
\begin{aligned}
0\le v^TSv
&=a(a^2+\|q\|_2^2)-2a\|q\|_2^2\\
&=a\left(a^2-\sum_jY_{ij}^2\right).
\end{aligned}
$$

Al dividir por $a$ se obtiene la primera desigualdad de (8.1). Para la segunda, se aplica Cauchy–Schwarz a las $d_G(i)$ entradas que podrían ser distintas de cero:

$$
\left(\sum_j|Y_{ij}|\right)^2
\le d_G(i)\sum_jY_{ij}^2
\le d_G(i)a^2 .
$$

Tomar raíces cuadradas no negativas da el resultado. $\square$

En un grafo sin triángulos, toda vecindad es independiente. Al sumar (8.1) se obtiene

$$
\|Y\|_1\le a\sum_i\sqrt{d_G(i)}.
\tag{8.2}
$$

Para un certificado óptimo de theta, sumar $J\succeq0$ a la holgura dual da $\vartheta(G)I+Y\succeq0$. Así, (8.2) se cumple con $a=\vartheta(G)$. Para objetivos arbitrarios se llega a la misma conclusión usando la matriz semidefinida positiva $(t-L)I+Y$ de la Proposición 6.5 cuando $L$ es una cota inferior global. La cota (8.2) mejora o iguala la que se obtiene al contar aristas, pues $\sqrt d\le d$ para todo entero no negativo $d$.

### 8.2. Combinación de las cotas por fila mediante una cubierta fraccional

Una cubierta fraccional permite elegir cuánto aporta cada fila a la cobertura de las aristas. La siguiente observación convierte esta elección en un programa lineal.

**Lema 8.2 (cota por cubierta fraccional).** Sea $Y$ una matriz simétrica con soporte en las aristas y supongamos que $\sum_j|Y_{ij}|\le R_i$ para todo vértice. Si $u_i\ge0$ y $u_i+u_j\ge1$ en cada arista, entonces

$$
\|Y\|_1\le2\sum_i u_iR_i.
\tag{8.3}
$$

**Demostración.** Para cada par ordenado $ij$, la restricción de arista o el hecho de que $Y_{ij}$ sea cero dan $|Y_{ij}|\le(u_i+u_j)|Y_{ij}|$. Sumamos sobre ambos índices. Por simetría, los dos términos de la suma son iguales, de modo que

$$
\sum_{i,j}|Y_{ij}|
\le 2\sum_i u_i\sum_j|Y_{ij}|
\le2\sum_i u_iR_i .
$$

La última desigualdad usa $u_i\ge0$. $\square$

**Corolario 8.3 (certificados de theta en grafos sin triángulos).** Para toda corrección óptima $Y$ del programa theta con soporte en las aristas de un grafo sin triángulos y toda cubierta fraccional de vértices $u$, se cumple

$$
\|Y\|_1\le
2\vartheta(G)\sum_i u_i\sqrt{d_G(i)}.
\tag{8.4}
$$

**Demostración.** Basta aplicar el Lema 8.2 con las cotas por fila de (8.1) y $a=\vartheta(G)$, como antes. $\square$

Se puede elegir $u$ minimizando $\sum_i u_i\sqrt{d_G(i)}$ bajo las restricciones $u_i\ge0$ y $u_i+u_j\ge1$ en cada arista. Cualquier cubierta factible da una cota, lo que permite usarla incluso sin certificar la optimalidad de la solución del programa lineal. La elección $u_i=1/2$ recupera (8.2). La función indicadora de cualquier cubierta de vértices también es factible.

En una estrella con $m$ hojas, se asigna $u_i=1$ al centro y cero al resto. En (8.4), el factor que multiplica a $\vartheta(G)$ es $2\sqrt m$, mientras que el recuento de aristas da $2m$. El cociente entre la cota del recuento y la así obtenida es $\sqrt m$. En un grafo regular sin triángulos, la elección $u_i=1/2$ da el factor $n\sqrt d$.

## 9. Composición de reservas compatibles

### 9.1. Una construcción local con diagonal común

Sea $G=(V,E_G)$ un grafo simple con $V$ finito y no vacío. Sea $\mathcal P$ un conjunto finito de índices para las matrices locales, y sea $c_p\in V$ el centro de la matriz de índice $p$. Su envolvente dirigida es una familia $w_{pj}\ge0$ con $w_{p,c_p}=0$. Supongamos que las hojas activas $\{j:w_{pj}>0\}$ forman un conjunto independiente en $G$. Varias matrices locales pueden tener el mismo centro o compartir vértices. Para el problema de reparto de aristas, cada hoja activa se toma adyacente a su centro.

Definimos

$$
a_p=\left(\sum_j w_{pj}^2\right)^{1/2},
\qquad d_j^{(p)}=
\begin{cases}
a_p,&j=c_p,\\
w_{pj}^2/a_p,&j\ne c_p.
\end{cases}
\tag{9.1}
$$

Si $a_p=0$, la matriz local y toda su reserva son cero.

**Teorema 9.1 (composición de reservas compatibles).** Fíjese $d=\sum_{p\in\mathcal P}d^{(p)}$ antes de conocer las solicitudes. Para toda familia de solicitudes locales $r_{pj}$ que cumpla $|r_{pj}|\le w_{pj}$, existe una matriz semidefinida positiva $X$ con diagonal $d$ tal que, en cada arista $ij$,

$$
X_{ij}=\sum_{p:c_p=i}r_{pj}+\sum_{p:c_p=j}r_{pi}.
\tag{9.2}
$$

El presupuesto de traza es

$$
B=2\sum_{p\in\mathcal P}\left(\sum_j w_{pj}^2\right)^{1/2}.
\tag{9.3}
$$

**Demostración.** Para una envolvente local no nula, defínanse $v_{c_p}=1$ y $v_j=r_{pj}/a_p$ para $j\ne c_p$. La matriz $R_p=a_pvv^T$ es semidefinida positiva y realiza las entradas prescritas en las aristas incidentes. Su diagonal está acotada superiormente por $d^{(p)}$, pues $r_{pj}^2\le w_{pj}^2$. Al añadir la diagonal no negativa $d^{(p)}-\operatorname{diag}(R_p)$ se obtiene una matriz semidefinida positiva con la diagonal reservada. En una arista no incidente en $c_p$, al menos una de las coordenadas de sus extremos es cero por la independencia de las hojas activas. Así, la matriz local aporta cero a las demás aristas prescritas. Para una envolvente local nula se toma la matriz cero.

La suma de estas matrices es semidefinida positiva. Su diagonal es la suma de las diagonales reservadas, y las contribuciones incidentes dan (9.2). Para cada envolvente local no nula, la traza es $a_p+\sum_j w_{pj}^2/a_p=2a_p$. La suma, incluidas las contribuciones nulas, da (9.3). $\square$

El orden de las elecciones es el de la Sección 7.3, ahora con recursos compartidos entre varias matrices locales. Basta que el conjunto de hojas activas de cada matriz sea independiente. En particular, una matriz local con una sola hoja siempre cumple este requisito.

### 9.2. Reparto óptimo en grafos sin triángulos

Si $G$ carece de triángulos, se puede tomar una matriz local por vértice, con sus vecinos como posibles hojas. Para repartir cada arista no orientada entre sus extremos, escribimos

$$
\alpha_{ij}\ge0,\qquad
\alpha_{ij}+\alpha_{ji}=1\quad(ij\in E_G),
\qquad
\alpha_{ij}=0\quad(ij\notin E_G).
\tag{9.4}
$$

Para una solicitud simétrica $T$ con $|T_{ij}|\le1$ en las aristas, se prescribe $r_{ij}=\alpha_{ij}T_{ij}$ en la matriz local centrada en $i$. Los dos extremos aportan en conjunto $T_{ij}$. Definimos

$$
\kappa(G)=\min_{\alpha\text{ que satisface (9.4)}}
\sum_i\left(\sum_j\alpha_{ij}^2\right)^{1/2}.
\tag{9.5}
$$

La continuidad y la compacidad del conjunto de repartos aseguran que el mínimo se alcanza. El Teorema 9.1 da una diagonal común de traza $2\kappa(G)$ para toda la caja unitaria. Cuando hay aristas, un cambio de escala proporciona, para la traza uno, un radio al menos igual a $1/(2\kappa(G))$. El problema (9.5) se expresa como un programa de conos de segundo orden introduciendo una cota para la norma euclídea de cada fila y minimizando la suma de esas cotas. Es un caso particular de la norma latente con grupos superpuestos de Obozinski, Jacob y Vert [15]. Aquí cada grupo reúne las aristas incidentes en un vértice y las reservas semidefinidas positivas realizan el costo euclídeo de las filas.

Esta construcción mejora o iguala la cota por cubiertas fraccionales (8.4). Dada una cubierta fraccional de vértices $u$, tómese $\alpha_{ij}=u_i/(u_i+u_j)$ en cada arista. Como el denominador es al menos uno, $\alpha_{ij}\le u_i$ y la norma de la fila es a lo sumo $u_i\sqrt{d_G(i)}$. En consecuencia,

$$
2\kappa(G)\le 2\sum_i u_i\sqrt{d_G(i)}.
\tag{9.6}
$$

En el camino $P_4$, se asignan las dos aristas extremas por completo a los dos vértices interiores y se reparte la arista central en partes iguales. Esto da $2\kappa(P_4)\le2\sqrt5$. Para ver que se alcanza la igualdad, asígnense a las tres aristas los pesos $(2,1,2)/\sqrt5$. En cada vértice, la suma de los cuadrados de los pesos incidentes es a lo sumo uno. Tomar el producto interno de estos pesos con un reparto cualquiera y aplicar Cauchy–Schwarz en cada fila da $\kappa(P_4)\ge\sqrt5$. El mejor factor de cubierta fraccional es $2+2\sqrt2$. En efecto, para pesos interiores $u_2,u_3\in[0,1]$, los pesos extremos pueden elegirse iguales a $1-u_2,1-u_3$. El costo ponderado es $2+(\sqrt2-1)(u_2+u_3)$ y se minimiza cuando $u_2+u_3=1$.

| Grafo | Factor del recuento de aristas | Mejor factor de cubierta fraccional | Factor de reparto compatible |
|---|---:|---:|---:|
| $K_{1,m}$ | $2m$ | $2\sqrt m$ | $2\sqrt m$ |
| $P_4$ | $6$ | $2+2\sqrt2$ | $2\sqrt5$ |
| $K_{2,8}$ | $32$ | $8\sqrt2$ | $8\sqrt2$ |

*Tabla 3. Cotas superiores para el presupuesto de traza y para la norma de la corrección dispersa normalizada. Los factores de reparto de la tabla se alcanzan con asignaciones factibles.*

La última fila se obtiene asignando las aristas a la parte de tamaño dos. Los repartos de los tres ejemplos se comprueban de forma exacta. El costo de una construcción por reparto puede exceder la traza mínima entre todas las completaciones semidefinidas positivas. El ejemplo del camino en la Sección 11 exhibe una desigualdad estricta.

## 10. Presupuestos adaptativo y reservado exactos

### 10.1. Dos órdenes de elección

Una solicitud unitaria prescribe simétricamente entradas $t_{ij}\in[-1,1]$ en las aristas. Las demás entradas son libres, incluida la diagonal salvo que se fije expresamente. Sea $B_{\mathrm{ad}}(G)$ el menor presupuesto de traza con el que toda solicitud admite una completación PSD, y sea $B_{\mathrm{res}}(G)$ el menor presupuesto que permite elegir una misma diagonal para todas las solicitudes. En el primer problema la diagonal puede depender de la solicitud. En el segundo se elige de antemano. Para un grafo con aristas,

$$
0<B_{\mathrm{ad}}(G)\le B_{\mathrm{res}}(G),
\qquad
\mathcal R(G)=\frac{B_{\mathrm{res}}(G)}{B_{\mathrm{ad}}(G)}.
\tag{10.1}
$$

En un grafo sin aristas ambos presupuestos valen cero y el cociente queda indefinido. Ambos óptimos se alcanzan. En efecto, la caja de aristas es la envolvente convexa de un conjunto finito de vértices de signos. Las combinaciones convexas de completaciones de esos vértices con una diagonal común completan cualquier solicitud. El mismo argumento se aplica a las completaciones adaptativas con una cota común de traza. Una traza acotada y las estimaciones (3.5) acotan todas las entradas, de modo que la minimización conjunta sobre las completaciones de los vértices de la caja es un problema compacto. El Corolario 7.2 garantiza la factibilidad. Si hay al menos una arista, la cota sobre sus entradas obtenida en dimensión dos garantiza la positividad. Se puede aumentar cualquier traza menor hasta el presupuesto exacto añadiendo masa diagonal no negativa. Si la diagonal es común, la misma adición sirve para todas las solicitudes.

### 10.2. Completación adaptativa y correcciones dispersas normalizadas

**Teorema 10.1 (presupuesto adaptativo).** Para todo grafo finito no vacío,

$$
B_{\mathrm{ad}}(G)=
\max\left\{
\|Y\|_1:\ I+Y\succeq0,\ 
Y_{ij}=0\text{ si }ij\notin E_G
\right\}.
\tag{10.2}
$$

**Demostración.** Supongamos que toda solicitud unitaria admite una completación PSD $X$ de traza $B$. Elijamos la solicitud $t_{ij}=-\operatorname{sgn}(Y_{ij})$ sobre las aristas, con cualquiera de los dos signos en las entradas nulas. El argumento del producto de Schur da $0\le\langle I+Y,X\rangle=B-\|Y\|_1$. Por tanto, el máximo del enunciado es a lo sumo $B$. Este máximo existe porque el conjunto admisible es cerrado y todas sus entradas tienen valor absoluto a lo sumo uno, por (3.5) y la diagonal de $I+Y$.

Recíprocamente, supongamos que $B>0$ acota la norma de toda $Y$ admisible. Sea $\pi_E$ la proyección que conserva las coordenadas ordenadas de aristas y anula las restantes. La imagen por $\pi_E$ de las matrices PSD de traza uno es compacta y convexa. Si una solicitud unitaria $T$ careciera de completación PSD de traza $B$, su proyección $\pi_E(T/B)$ quedaría fuera de ese conjunto. Por separación existe un funcional lineal cuya cota superior $u$ sobre el conjunto es estrictamente menor que su valor en el punto exterior. Desarrollemos el funcional en coordenadas, descartemos los coeficientes ajenos a las aristas y promediemos la matriz de coeficientes con su traspuesta. Resulta una matriz simétrica $D$ soportada en las aristas. Para toda matriz PSD $X$ de traza uno se tiene $\langle D,X\rangle<u$, mientras que $\langle D,T/B\rangle>u$. Una matriz diagonal de traza uno tiene proyección nula sobre las aristas, de donde $u>0$.

La prueba normalizada de rango uno de la Sección 3 da $uI-D\succeq0$. Así, $Y=-D/u$ satisface $I+Y\succeq0$ y está soportada en las aristas. Como en ellas $|T_{ij}|\le1$,

$$
\langle D,T/B\rangle
\le \frac{u}{B}\|Y\|_1\le u,
$$

lo que contradice la separación. Queda probada la cota recíproca para presupuestos positivos. En un grafo sin aristas ambos miembros de (10.2) valen cero. En cualquier otro grafo basta prescribir una entrada unitaria en una arista para obtener positividad. $\square$

Al combinar los Teoremas 9.1 y 10.1 se obtiene, para todo grafo sin triángulos,

$$
B_{\mathrm{ad}}(G)\le B_{\mathrm{res}}(G)\le 2\kappa(G).
\tag{10.3}
$$

Para una corrección $aI+Y\succeq0$ soportada en las aristas y tal que $a>0$, basta reescalar por $1/a$ en (10.2). El caso $a=0$ se deduce de (3.5). En particular, un certificado óptimo de theta cumple $\vartheta(G)I+Y\succeq0$, como en la Sección 8. Por tanto,

$$
\|Y\|_1\le \vartheta(G) B_{\mathrm{ad}}(G)
\le 2\vartheta(G)\kappa(G).
\tag{10.4}
$$

Cada asignación factible en (9.5) proporciona los correspondientes certificados de traza y de norma.

### 10.3. Una diagonal común y el cono PSD disperso

Sea $S$ una matriz soportada en la diagonal y las aristas, es decir, $S_{ij}=0$ para vértices distintos no adyacentes. La polaridad entre el cono de matrices parciales con completación PSD y el cono PSD disperso es clásica [13, 14]. Una versión del argumento en una sección compacta proporciona un criterio para toda la caja de aristas.

**Teorema 10.2 (diagonal reservada).** Sea $d$ de suma positiva $B$. La diagonal $d$ permite completar en forma PSD toda solicitud unitaria en las aristas si y solo si

$$
\sum_i d_i S_{ii}\ge \sum_{(i,j):\,ij\in E_G}|S_{ij}|
\quad\text{para toda matriz de soporte prescrito }S\succeq0.
\tag{10.5}
$$

La suma del miembro derecho cuenta ambas orientaciones.

**Demostración.** Para la necesidad, se completa la solicitud de signos opuestos a los de $S$ con la diagonal $d$. La no negatividad de $\langle S,X\rangle$ da (10.5).

Para la suficiencia, observemos primero que una matriz parcial simétrica $T$ cuya diagonal suma $B$, con suma positiva, admite completación PSD si su emparejamiento con toda matriz PSD $S$ soportada en la diagonal y las aristas es no negativo. Sea $\pi$ la proyección que conserva la diagonal y las entradas ordenadas de aristas. Si $\pi(T/B)$ queda fuera del conjunto compacto y convexo de proyecciones de matrices PSD de traza uno, la separación y el desarrollo en coordenadas del argumento anterior dan una matriz simétrica $D$ con ese soporte y un escalar $u$ tales que

$$
\langle D,X\rangle<u<\langle D,T/B\rangle
\quad(X\succeq0,\ \operatorname{tr}X=1).
$$

La prueba de rango uno da $S=uI-D\succeq0$. Esta matriz tiene el soporte requerido, pero $\langle S,T\rangle=uB-\langle D,T\rangle<0$, lo que es imposible. Recíprocamente, si existe una completación, el teorema del producto de Schur garantiza que el emparejamiento es no negativo, pues la matriz de prueba solo utiliza las entradas prescritas.

Tomemos ahora $T$ con diagonal $d$ y una solicitud arbitraria en las aristas. Para toda $S\succeq0$ con el soporte indicado, su emparejamiento con $T$ es al menos $\sum_i d_i S_{ii}-\sum_{ij\in E_G}|S_{ij}|$, cantidad no negativa por (10.5). La observación anterior da la completación buscada. $\square$

Por tanto, el presupuesto reservado es el mínimo de $\sum_i d_i$ sujeto a (10.5). Al grafo sin aristas le corresponde el presupuesto cero. En la caracterización adaptativa las matrices de prueba tienen diagonal constante. En la caracterización reservada su diagonal es arbitraria. De ahí que los presupuestos puedan diferir.

## 11. Familias con presupuestos exactos

### 11.1. Bosques y grafos cordales

**Teorema 11.1 (bosques ponderados).** Sea $G$ un bosque y sea $W$ una envolvente simétrica con entradas no negativas en las aristas. Si la solicitud de signo positivo $W$ admite una completación PSD $A$, toda solicitud $T$ que satisfaga $|T_{ij}|\le W_{ij}$ en las aristas admite una completación PSD de diagonal $\operatorname{diag}(A)$. En particular,

$$
B_{\mathrm{res}}(G)=B_{\mathrm{ad}}(G).
\tag{11.1}
$$

**Demostración.** Toda arista $e=uv$ de un bosque es un puente. Eliminémosla y sea $\sigma_e(i)$ igual a uno en la componente de $u$ y a menos uno en el resto de los vértices. El producto $\sigma_e(i)\sigma_e(j)$ vale menos uno en $e$ y uno en todas las demás aristas. Para cualquier $t_e\in[-1,1]$, la matriz PSD

$$
C_e=\frac{1+t_e}{2}J+
    \frac{1-t_e}{2}\sigma_e\sigma_e^T
\tag{11.2}
$$

tiene diagonal unitaria, entrada $t_e$ en $e$ y entrada uno en las demás aristas. El producto de Schur de estas matrices es PSD, tiene diagonal unitaria y realiza todas las correlaciones elegidas $t_e$. El producto vacío es $J$. Tomemos $t_{ij}=T_{ij}/W_{ij}$ cuando $W_{ij}>0$ y cero cuando $W_{ij}=0$, caso en que $T_{ij}=0$. El producto de Schur de $A$ con esta matriz de correlación conserva la diagonal original y tiene exactamente las entradas solicitadas. Apliquemos esto a una completación de traza mínima de la solicitud de signo positivo, cuyo costo es a lo sumo $B_{\mathrm{ad}}(G)$. La desigualdad recíproca se sigue de las definiciones. $\square$

En un bosque también se puede minimizar $\sum_i d_i$ sujeto a $d_i\ge0$ y a $d_i d_j\ge W_{ij}^2$ sobre sus aristas. La suficiencia de las condiciones de orden dos se deduce del teorema de completación cordal [13]. También puede verse construyendo los vectores de Gram recursivamente desde cada raíz. En $P_4$ las dos aristas extremas disjuntas exigen traza al menos cuatro. La diagonal de unos es factible por el Teorema 11.1 aplicado a $J$. Ambos presupuestos valen cuatro, estrictamente menos que el presupuesto $2\sqrt5$ del reparto compatible.

El Teorema 11.1 da una demostración elemental del caso de bosques del Corolario 11.2. Los enunciados usan signos opuestos para la solicitud extrema. En un bosque, multiplicar por $-1$ los vectores de Gram de una clase de la bipartición intercambia $W$ y $-W$ y conserva la diagonal. El argumento cordal emplea el teorema de completación sobre las cliques maximales.

**Corolario 11.2 (grafos cordales ponderados).** Sea $G$ cordal y sea $W$ una envolvente simétrica no negativa en sus aristas. Si la solicitud $-W$ admite una completación PSD $A$ de diagonal $d$, toda solicitud $T$ con $|T_{ij}|\le W_{ij}$ en las aristas admite una completación PSD con esa misma diagonal. En particular,

$$
B_{\mathrm{ad}}(G)=B_{\mathrm{res}}(G).
\tag{11.3}
$$

La igualdad también se cumple para los presupuestos ponderados, en que cada arista tiene su propia cota $W_{ij}$.

**Demostración.** Extendamos $W$ por cero sobre la diagonal y fuera de las aristas. Para cada clique maximal $C$ de $G$, la submatriz principal de $A$ sobre $C$ es $\operatorname{diag}(d_C)-W_C$ y es PSD. Por el Teorema 6.2, para toda solicitud simétrica $T$ contenida en la envolvente, la matriz completamente especificada sobre esa clique con diagonal $d_C$ y entradas fuera de la diagonal $T_{ij}$ es PSD. La versión semidefinida del teorema de completación cordal [13] da una completación PSD global con diagonal $d$ y las entradas solicitadas. Esta versión se deduce de la definida positiva sumando $\varepsilon I$ a la diagonal especificada, eligiendo completaciones definidas positivas y pasando a una subsucesión convergente cuando $\varepsilon\downarrow0$. La cota diagonal controla todas las entradas por (3.5).

En el problema adaptativo, elijamos una completación de traza mínima de la solicitud $-W$. Existe por la compacidad de la Sección 10.1 y su traza no supera el presupuesto adaptativo. El argumento anterior muestra que su diagonal sirve para toda la caja. El presupuesto reservado es, por tanto, a lo sumo el adaptativo. La desigualdad inversa vale por definición. $\square$

De manera equivalente, el presupuesto ponderado común de un grafo cordal está dado por el programa semidefinido finito

$$
\min_d\left\{\sum_i d_i:
\operatorname{diag}(d_C)-W_C\succeq0
\text{ para toda clique maximal }C\right\}.
\tag{11.4}
$$

Cada vértice aislado cuenta como clique maximal de un solo vértice. La solicitud de signo negativo impone las restricciones de clique y la prueba del corolario da su suficiencia para toda solicitud. Así, en bosques, grafos completos, $k$-árboles y grafos split, reservar la diagonal de antemano no tiene costo adicional. En el grafo completo de $n$ vértices con cotas unitarias, el presupuesto común es $n(n-1)$. El vector de unos aplicado a la solicitud de signo negativo da la cota inferior, y la diagonal constante $n-1$ realiza toda la caja por el Teorema 6.2.

**Proposición 11.3 (programa en coordenadas recíprocas sobre las cliques).** Para un grafo cordal con cotas unitarias en sus aristas, escribamos $B(G)=B_{\mathrm{ad}}(G)=B_{\mathrm{res}}(G)$. Entonces

$$
B(G)=\min_{\substack{x_i>0\\
             \sum_{i\in C}x_i\le1\ \text{para toda clique maximal }C}}
             \sum_{i\in V}\left(\frac1{x_i}-1\right).
\tag{11.5}
$$

**Demostración.** Para la envolvente unitaria en una clique $C$, la matriz en (11.4) es $\operatorname{diag}(d_i+1:i\in C)-J_C$. Sus entradas diagonales exigen $d_i\ge0$. Para todo vector positivo $a$, la desigualdad ponderada de Cauchy–Schwarz da

$$
\left(\sum_{i\in C}z_i\right)^2
\le \left(\sum_{i\in C}a_i z_i^2\right)
   \left(\sum_{i\in C}a_i^{-1}\right).
$$

Por tanto, $\operatorname{diag}(a)-J_C\succeq0$ si $\sum_i a_i^{-1}\le1$. Recíprocamente, al evaluar la forma cuadrática en $z_i=a_i^{-1}$ se obtiene $s-s^2\ge0$, donde $s=\sum_i a_i^{-1}$, y por tanto $s\le1$. Con $x_i=(d_i+1)^{-1}$ se deduce la equivalencia entre las restricciones de clique en (11.4) y (11.5). Cada vértice pertenece a una clique maximal, de modo que las restricciones implican $x_i\le1$ y la transformación inversa $d_i=x_i^{-1}-1$ da una diagonal no negativa. El valor objetivo se conserva. El mínimo se alcanza porque el problema original de traza tiene mínimo. La función objetivo es convexa en el ortante positivo y las restricciones son lineales. $\square$

En un grafo split con clique $K$ y conjunto independiente $I$, escribamos $N_K(j)=N_G(j)\cap K$ y pongamos $s_j(x)=\sum_{i\in N_K(j)}x_i$. Cada clique está contenida en $K$ o en $N_K(j)\cup\{j\}$ para algún $j\in I$. Por tanto, el programa completo en coordenadas recíprocas equivale a

$$
\sum_{i\in K}x_i\le1,\qquad
x_j+s_j(x)\le1\quad(j\in I),\qquad x_v>0\quad(v\in V).
$$

Como la función objetivo es decreciente en cada coordenada positiva, fijadas las coordenadas de la clique, la mejor elección para el vértice independiente es $x_j=1-s_j(x)$. En particular, un vértice aislado toma $x_j=1$. Se obtiene el programa reducido exacto

$$
B(G)=\min_{\substack{x_i>0\ (i\in K),\ \sum_{i\in K}x_i\le1\\
                   s_j(x)<1\ (j\in I)}}
\left[
 \sum_{i\in K}\left(\frac1{x_i}-1\right)
 +\sum_{j\in I}\frac{s_j(x)}{1-s_j(x)}
\right].
\tag{11.6}
$$

El programa es convexo porque $s/(1-s)=1/(1-s)-1$ es convexa para $s<1$. Los vértices de $I$ con el mismo vecindario aportan la misma función de las coordenadas de la clique y pueden agruparse por vecindario.

**Proposición 11.4 (presupuesto del grafo split completo).** Para enteros $k,m\ge0$ con $k+m>0$,

$$
B(K_k\vee\overline K_m)=k(k-1)+2k\sqrt m.
\tag{11.7}
$$

**Demostración.** Si $k=0$ el grafo carece de aristas y el resultado es inmediato. Si $m=0$ se aplica el cálculo anterior para grafos completos. Supongamos $k,m>0$ y sea $t=\sum_{i\in K}x_i$. Todos los vértices independientes tienen la misma masa $s_j(x)=t$. Por Cauchy–Schwarz se tiene $\sum_{i\in K}x_i^{-1}\ge k^2/t$, con igualdad cuando las coordenadas de la clique son uniformes. Así, el objetivo reducido es

$$
\frac{k^2}{t}-k+\frac{mt}{1-t}
=k(k-1)+k^2\frac{1-t}{t}+m\frac{t}{1-t},
\qquad 0<t<1.
$$

El producto de los dos últimos términos vale $k^2m$. Por la desigualdad entre las medias aritmética y geométrica, su suma es al menos $2k\sqrt m$. La igualdad se alcanza en $t=k/(k+\sqrt m)$, lo que da $x_i=t/k$ en $K$ y $x_j=1-t$ en $I$. La diagonal reservada vale $k-1+\sqrt m$ en cada centro y $k/\sqrt m$ en cada hoja.

También hay un par de certificados directos. En una completación PSD de la solicitud de signo negativo, sean $H$ y $L$ las sumas de las normas cuadradas de los vectores de Gram de centros y hojas, respectivamente. La suma de los $k$ vectores centrales tiene norma cuadrada $A=H-k(k-1)\ge0$. Su producto interno con cada vector de hoja es $-k$. Se deduce $AL\ge mk^2$ y, por tanto, $H+L\ge k(k-1)+2k\sqrt m$. Para la cota superior, reservemos en la clique una diagonal $k-1$ para su caja unitaria mediante el criterio laplaciano ponderado. Para el bloque cruzado usemos, por separado, una estrella compatible por centro. Cada estrella cuesta $2\sqrt m$ y vale cero en las demás aristas prescritas, incluidas las aristas entre centros. La suma de las completaciones PSD da la diagonal común y la traza deseada. $\square$

### 11.2. Dos centros y un número arbitrario de hojas

El grafo bipartito completo $K_{2,m}$ tiene dos centros y $m$ hojas. Las entradas entre centros y entre hojas son libres. En esta familia se distinguen los dos órdenes de elección.

**Teorema 11.5 (presupuestos exactos para dos centros).** Para $m\ge2$,

$$
\begin{aligned}
B_{\mathrm{ad}}(K_{2,m})&=
2\sqrt{2\lfloor m/2\rfloor}+2\sqrt{2\lceil m/2\rceil},\\
B_{\mathrm{res}}(K_{2,m})&=4\sqrt m.
\end{aligned}
\tag{11.8}
$$

El cociente es estrictamente mayor que uno si y solo si $m$ es impar.

**Demostración de la fórmula adaptativa.** Basta completar cada vértice de signos de la caja. Al cambiar el signo de cada hoja según su entrada en el primer centro, la primera fila queda formada por unos y la traza se conserva. La segunda fila tiene entonces $k$ entradas positivas y $l=m-k$ negativas.

Representemos una completación PSD mediante una matriz de Gram, con vectores $h_0,h_1$ en los centros y $v_j$ en las hojas. Sean $A=\|h_0+h_1\|^2$ y $D=\|h_0-h_1\|^2$, y sean $L_+$ y $L_-$ las sumas de las normas cuadradas de los vectores de hojas de ambos tipos. Por Cauchy–Schwarz se tiene $4\le A\|v_j\|^2$ para las hojas positivas y $4\le D\|v_j\|^2$ para las negativas. Al sumar se obtiene $4k\le AL_+$ y $4l\le DL_-$. Además, $A+D=2(\|h_0\|^2+\|h_1\|^2)$. Por la desigualdad entre las medias aritmética y geométrica,

$$
\operatorname{tr}X=A/2+D/2+L_++L_-
\ge 2\sqrt{2k}+2\sqrt{2l}.
\tag{11.9}
$$

Se puede alcanzar la igualdad. Para el tipo positivo, si $k>0$, elijamos una matriz local de rango uno a escala $a=\sqrt{k/2}$, con coordenadas uno en ambos centros, $1/a$ en las hojas positivas y cero en las demás. Su traza es $2a+k/a=2\sqrt{2k}$, y las dos entradas que unen cada una de esas hojas a los centros valen uno. Para el tipo negativo se usa la escala $\sqrt{l/2}$, con coordenadas uno y menos uno en los centros y las coordenadas análogas en las hojas. A un tipo vacío se asigna la matriz cero. La suma realiza la solicitud de signos y alcanza (11.9). Finalmente se invierten los cambios de signo y, si hace falta, se añade masa diagonal no negativa hasta alcanzar la cota común de traza.

Como $k+l=m$, el cuadrado de la suma $(\sqrt k+\sqrt l)^2=m+2\sqrt{kl}$ es máximo cuando $k,l$ difieren a lo sumo en uno. Por convexidad, la cota para el peor vértice de signos vale para toda solicitud unitaria. Esto prueba la primera fórmula. $\square$

**Demostración de la fórmula reservada.** Fijemos una diagonal común arbitraria con suma $H$ en los centros y entradas $d_j$ en las hojas. Tomemos dos hojas distintas $j,k$ y una solicitud de signos en que $j$ sea de tipo positivo y $k$ de tipo negativo. Su completación PSD da, con $A,D$ como antes, $4\le A d_j$ y $4\le D d_k$. Multiplicando cada entrada diagonal de hoja por $m/2$ y aplicando otra vez la desigualdad entre las medias aritmética y geométrica, resulta

$$
4\sqrt m\le H+\frac m2(d_j+d_k).
\tag{11.10}
$$

Promediemos (11.10) sobre los $m(m-1)$ pares ordenados de hojas distintas. Cada hoja aparece $m-1$ veces en cada posición, de modo que el promedio del miembro derecho es $H+\sum_j d_j$. Esta cota inferior de traza vale para cualquier diagonal común.

Para la suficiencia, reservemos $\sqrt m$ en cada centro y $2/\sqrt m$ en cada hoja. Para toda solicitud elijamos vectores centrales ortogonales de norma cuadrada $\sqrt m$. Los dos productos internos solicitados determinan la proyección de cada hoja sobre el subespacio generado por los centros. Su norma cuadrada es a lo sumo $2/\sqrt m$. Añadamos una componente perpendicular para que la norma cuadrada total coincida con la diagonal reservada. La matriz de Gram es PSD, realiza la solicitud y tiene traza $4\sqrt m$. También sirven las dos estrellas compatibles del Teorema 9.1. Queda probada la segunda fórmula. $\square$

Finalmente, si $k+l=m$, la desigualdad $(\sqrt k+\sqrt l)^2\le2m$ es estricta exactamente cuando $k\ne l$. Para los enteros equilibrados de la fórmula adaptativa esto ocurre precisamente si $m$ es impar. Cuando $m=1$ el grafo es una estrella y ambos presupuestos valen $2\sqrt2$ por el Corolario 7.4.

Por ejemplo, $B_{\mathrm{ad}}(K_{2,3})=4+2\sqrt2$ y $B_{\mathrm{res}}(K_{2,3})=4\sqrt3$. Su cociente es aproximadamente $1.0146$.

### 11.3. Grafos bipartitos completos y normas matriciales

Consideremos la relación con las normas nuclear y máx [16]. Sea $M$ un bloque cruzado real solicitado de tamaño $p$ por $q$ en $K_{p,q}$. Una completación PSD de la matriz simétrica completa por bloques equivale a una factorización de Gram $M=UV^T$. La mínima traza es $\inf_{UV^T=M}(\|U\|_F^2+\|V\|_F^2)=2\|M\|_*$, donde $\|\cdot\|_*$ denota la norma nuclear. La cota superior se obtiene tomando los dos factores de una descomposición en valores singulares con las raíces cuadradas de dichos valores. La cota inferior se deduce de la desigualdad de factorización de la norma nuclear y de $2ab\le a^2+b^2$. Así,

$$
B_{\mathrm{ad}}(K_{p,q})=
2\max_{M\in\{-1,1\}^{p\times q}}\|M\|_*.
\tag{11.11}
$$

Para el problema reservado, promediemos una diagonal común sobre las permutaciones de cada parte. Se conserva la factibilidad, pues para cada diagonal permutada y cada solicitud basta permutar una completación de la solicitud transformada por la permutación inversa y luego promediar las matrices resultantes. Los valores diagonales constantes por parte, $s,t$, permiten realizar un bloque cruzado exactamente cuando admite una factorización de Gram con normas de fila acotadas por $\sqrt s,\sqrt t$ en los lados respectivos. Toda norma cuadrada que falte puede añadirse en coordenadas perpendiculares. El mínimo del producto de las normas máximas de fila sobre todas las factorizaciones es la norma máx $\gamma_2(M)$. Equilibrando las escalas de los factores resulta la condición $\gamma_2(M)\le\sqrt{st}$. Al minimizar $ps+qt$ sujeto a esta desigualdad para todos los vértices de signos se obtiene

$$
B_{\mathrm{res}}(K_{p,q})=
2\sqrt{pq}\max_{M\in\{-1,1\}^{p\times q}}\gamma_2(M).
\tag{11.12}
$$

En ambas fórmulas bastan los vértices de signos por convexidad de los conjuntos de completaciones correspondientes.

**Relación con los números de inclusión de conos.** El número real de inclusión de conos $q_{\mathbb R}(P)$ de Nævdal y Woerdeman [17, Sección 4, p. 623, (15)–(17)] mide el menor incremento diagonal uniforme que permite completar en forma PSD toda matriz de correlación parcial con patrón $P$. Una matriz de correlación parcial tiene diagonal unitaria y es PSD en todas sus submatrices principales completamente especificadas. En $K_{p,q}$, para $p,q\ge1$, las condiciones de clique son exactamente $|M_{ij}|\le1$. Por tanto, $1+q_{\mathbb R}(K_{p,q})$ es el menor valor diagonal escalar que admite todo bloque cruzado unitario. Una factorización de $M$ en la que las normas cuadradas de fila de ambos factores estén acotadas por $\mu$ existe exactamente cuando $\gamma_2(M)\le\mu$. Basta equilibrar los factores por reescalamiento recíproco positivo y, cuando haga falta, completar la diagonal con coordenadas perpendiculares. De (11.12) se deduce

$$
B_{\mathrm{res}}(K_{p,q})
=2\sqrt{pq}\bigl(1+q_{\mathbb R}(K_{p,q})\bigr).
\tag{11.13}
$$

Equivalentemente, las diagonales reservadas $s,t$ constantes por parte son factibles si $\sqrt{st}\ge1+q_{\mathbb R}(K_{p,q})$. El par minimizador satisface $ps=qt$. Para $p\le q$, Nævdal y Woerdeman [17, Corolario 4.2, p. 625] obtienen $q_{\mathbb C}(K_{p,q})=\sqrt p-1$ sobre el cuerpo complejo. Sobre los reales, su corolario da $q_{\mathbb R}(K_{p,p})=\sqrt p-1$ cuando $p$ es una potencia de dos. La fórmula (11.13) expresa la traza reservada en su normalización real. Compararla con el óptimo adaptativo (11.11) da el siguiente criterio.

**Proposición 11.6 (criterio de Hadamard parcial).** Sean $p\ge2$ y $h=2^{\lceil\log_2p\rceil}$. Si $q\ge h$, entonces $B_{\mathrm{res}}(K_{p,q})=2p\sqrt q$ y ambos presupuestos coinciden exactamente cuando existe una matriz de signos $H$ tal que

$$
HH^T=qI_p.
\tag{11.14}
$$

**Demostración.** Para la cota inferior reservada basta encontrar $h$ columnas de signos cuyos productos exteriores tengan promedio $I_p$. Una matriz de Hadamard de Sylvester de orden $h$ se obtiene a partir de $H_1=(1)$ mediante la recurrencia

$$
H_{2r}=\begin{pmatrix}H_r&H_r\\H_r&-H_r\end{pmatrix}.
$$

La multiplicación por bloques da $H_hH_h^T=hI_h$. Tomemos sus primeras $p$ filas y llamemos $z_1,\ldots,z_h\in\{-1,1\}^p$ a las columnas resultantes. Entonces

$$
\frac1h\sum_{\ell=1}^h z_\ell z_\ell^T=I_p.
\tag{11.15}
$$

Como $q\ge h$, una solicitud unitaria en $K_{p,q}$ puede contener todas esas columnas y completarse con columnas de signos arbitrarias. Esto vale incluso cuando $q$ no es múltiplo de $h$.

Promediemos la diagonal común en cada parte como antes. Sean $s$ y $t$ las masas constantes resultantes en los centros y en las hojas. En la completación de la solicitud elegida, sea $A$ la matriz de Gram de los vectores centrales $h_i$. Para la hoja de columna $z_\ell$, el producto interno de su vector con $\sum_i (z_\ell)_i h_i$ es $p$. Por Cauchy–Schwarz, $p^2\le t z_\ell^TAz_\ell$. Al promediar estas desigualdades sobre las primeras $h$ columnas y usar (11.15), se obtiene $p^2\le t\operatorname{tr}A=pst$. Así, $ps+qt\ge2\sqrt{pqst}\ge2p\sqrt q$.

Para la cota inversa, elijamos vectores centrales ortogonales de norma cuadrada $\sqrt q$. Para todo bloque cruzado unitario, cada hoja tiene una proyección prescrita sobre el subespacio que generan, de norma cuadrada a lo sumo $p/\sqrt q$. Completando la norma con una componente perpendicular se reserva masa $p/\sqrt q$ en cada hoja para todas las solicitudes. La traza resultante es $2p\sqrt q$.

Para toda matriz de signos, $\|M\|_*\le\sqrt p\,\|M\|_F=p\sqrt q$. Hay igualdad exactamente cuando sus $p$ valores singulares son iguales, es decir, cuando $MM^T=qI_p$. El conjunto de matrices de signos es finito. Por (11.11), el presupuesto adaptativo alcanza el reservado exactamente cuando existe al menos una matriz de ese tipo. $\square$

El argumento funciona con cualquier colección de a lo sumo $q$ columnas de signos que satisfaga la identidad de promedios (11.15). La construcción de Sylvester siempre proporciona una colección de tamaño $h$. El umbral suficiente es, por tanto, a lo sumo la menor potencia de dos mayor o igual que $p$. El recuento de clases de signos daría $2^{p-1}$. El nuevo umbral es lineal en $p$, pues $p\le h<2p$.

**Corolario 11.7 (obstrucción aritmética).** Para $p\ge3$ y $q\ge2^{\lceil\log_2p\rceil}$,

$$
q\not\equiv0\pmod4
\quad\Longrightarrow\quad
B_{\mathrm{ad}}(K_{p,q})<B_{\mathrm{res}}(K_{p,q}).
\tag{11.16}
$$

**Demostración.** Si tres filas de signos son ortogonales dos a dos, cambiemos los signos de las columnas para que la primera fila sea de unos. Cada una de las otras dos tiene $q/2$ entradas positivas y $q/2$ negativas. Sean $a,b,c,d$ las multiplicidades de los cuatro pares de signos en esas dos filas. La ortogonalidad con la primera fila da $a+b=a+c=q/2$, y la ortogonalidad entre las dos últimas da $a+d=q/2$. Junto con $a+b+c+d=q$ se obtiene $a=b=c=d=q/4$. Por tanto, $4$ divide a $q$. Por la Proposición 11.6 la desigualdad es estricta cuando falla esta condición necesaria. Para $p=2$ la obstrucción correspondiente es que $q$ sea impar, como en el Teorema 11.5. $\square$

La divisibilidad por sí sola deja abierta la existencia de una matriz de Hadamard parcial. El umbral de la Proposición 11.6 es suficiente y, dentro de ese intervalo, el criterio de igualdad es exacto. Por ejemplo, para $p=4,8,16$ la conclusión se aplica ya desde $q=p$, y para $p=20$ desde $q=32$.

### 11.4. Ciclos e igualdad más allá de los grafos cordales

**Proposición 11.8 (presupuestos de los ciclos).** Para todo $n\ge3$,

$$
B_{\mathrm{ad}}(C_n)=B_{\mathrm{res}}(C_n)
=\frac{n}{\cos(\pi/n)}.
\tag{11.17}
$$

Para $n\ge4$, Nævdal y Woerdeman [17, Teorema 4.4, p. 626] obtienen $p_{\mathbb R}(C_n)=1-\cos(\pi/n)$ para su número normalizado de inclusión de conos. Su relación $p_{\mathbb R}=q_{\mathbb R}/(1+q_{\mathbb R})$ [17, p. 623, (16)] da entonces $1+q_{\mathbb R}(C_n)=\sec(\pi/n)$. En estos ciclos las cliques maximales son aristas. Por ello, sus matrices de correlación parciales corresponden exactamente a la caja unitaria de aristas considerada aquí. El umbral para la diagonal escalar es $\sec(\pi/n)$. El promedio de una diagonal reservada factible sobre las rotaciones cíclicas conserva la factibilidad y la traza. La traza reservada óptima es por tanto $n\sec(\pi/n)$. El argumento siguiente prueba directamente la igualdad adaptativa e incluye $n=3$, que queda fuera del enunciado citado.

**Demostración.** Numeremos los vértices $0,\ldots,n-1$ en orden cíclico y sea $c=\cos(\pi/n)>0$. Mediante cambios de signo en los vértices, cualquier vértice de signos de la caja se transforma en uno cuyas primeras $n-1$ aristas son positivas y cuya última arista tiene uno u otro signo. Si es positiva, la matriz de unos realiza la solicitud y al sumarle $(1/c-1)I$ se obtiene diagonal $1/c$. Si es negativa, tomemos los vectores del plano

$$
v_j=c^{-1/2}\bigl(\cos(j\pi/n),\sin(j\pi/n)\bigr).
$$

Sus productos internos consecutivos valen uno y el de cierre vale menos uno. Su matriz de Gram tiene diagonal $1/c$. Al invertir los cambios de signo por congruencia diagonal se completa cada vértice de la caja con la misma diagonal $1/c$. Las combinaciones convexas realizan la caja entera y dan la cota superior reservada $n/c$.

Para la cota inferior, sea $A_-$ la matriz simétrica de adyacencia con signos del ciclo, con signo negativo solo en la arista de cierre. Sus autovalores son $2\cos((2\ell+1)\pi/n)$, $0\le\ell<n$. En efecto, los vectores de componentes $\exp((2\ell+1)\pi\mathrm{i}j/n)$ forman una base ortogonal compleja de autovectores y satisfacen la condición de contorno antiperiódica en la arista de cierre. El mayor autovalor es $2c$. Así, $S=I-A_-/(2c)\succeq0$. Para toda completación PSD $X$ de la solicitud cuyas entradas en aristas coinciden con $A_-$ se tiene

$$
0\le\langle S,X\rangle
=\operatorname{tr}X-\frac{2n}{2c}.
$$

El presupuesto adaptativo es, por tanto, al menos $n/c$. La combinación de las dos cotas prueba (11.17). $\square$

Para $n\ge4$ el ciclo es un grafo no cordal. La igualdad de presupuestos también se da, pues, fuera de la clase cordal.

## 12. Alcance y preguntas abiertas

En el programa theta, una perturbación de las restricciones sobre aristas tiene dos interpretaciones. En el argumento dual acota el tamaño de un multiplicador óptimo. En el problema primal prescribe entradas de una matriz PSD de traza limitada. La identidad adaptativa (10.2) hace exacta esta conexión para las correcciones dispersas normalizadas. El criterio de diagonal común (10.5) determina el costo de elegir la diagonal antes de conocer la perturbación.

Los presupuestos coinciden en los grafos cordales y en los ciclos. El valor reservado para ciclos con $n\ge4$ se deduce de Nævdal y Woerdeman [17]. La Proposición 11.8 muestra que una sola solicitud de signos ya lo alcanza. En los grafos bipartitos completos, (11.13) identifica el valor reservado con el número de inclusión de conos y (11.11) expresa el valor adaptativo como un máximo de normas nucleares. El Teorema 11.5 da una separación estricta en $K_{2,m}$ para $m\ge3$ impar. ¿Qué otros grafos tienen cociente uno? ¿Cuánto puede crecer el cociente al aumentar el número de vértices?

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó a desarrollar y comprobar los argumentos, a elaborar la formalización en Lean y a preparar el manuscrito. Claude Opus 5.5 (Anthropic) colaboró en la auditoría matemática de las demostraciones y en la revisión editorial del manuscrito. El autor sigue siendo responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

1. L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985).

2. S. Boyd and L. Vandenberghe. *Convex Optimization*. Cambridge University Press, 2004. [DOI](https://doi.org/10.1017/CBO9780511804441) · [Libro](https://web.stanford.edu/~boyd/cvxbook/).

3. F. Rendl. Semidefinite relaxations for integer programming. In M. Jünger et al. (eds.), *50 Years of Integer Programming 1958–2008*. Springer, 2010, 687–726. [DOI](https://doi.org/10.1007/978-3-540-68279-0_18) · [Versión del autor](https://homepages.cwi.nl/~monique/ow-seminar-sdp/files/rendl_chapter.pdf).

4. J. Rohn. Positive definiteness and stability of interval matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 175–184. [DOI](https://doi.org/10.1137/S0895479891219216).

5. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, LNCS 12699, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

6. The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

7. J. P. Traverso Gianini. *The Lovász theta number of generalized Mycielski graphs*. Preprint 1.0, 2026. [Preprint y archivo de fuentes](https://github.com/jtraverso/generalized-mycielski-theta/releases/tag/v1.0).

8. J. P. Traverso Gianini. *ThetaSDP*. Biblioteca Lean, 2026. [Revisión de la fuente 33586aeee4a7133917566e8211d2c3f6302a6051](https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051).

9. A. Ben-Tal and A. Nemirovski. *Lectures on Modern Convex Optimization: Analysis, Algorithms, and Engineering Applications*. MPS-SIAM Series on Optimization, SIAM, 2001. [DOI](https://doi.org/10.1137/1.9780898718829).

10. M. Hladík. Positive semidefiniteness and positive definiteness of a linear parametric interval matrix. In M. Ceberio and V. Kreinovich (eds.), *Constraint Programming and Decision Making: Theory and Applications*, Studies in Systems, Decision and Control, vol. 100, Springer, Cham, 2018, 77–88. [DOI](https://doi.org/10.1007/978-3-319-61753-4_11) · [Versión del autor](https://arxiv.org/abs/1704.05782).

11. D. R. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45**(2) (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Versión del autor](https://arxiv.org/abs/cs/9812008).

12. M. X. Goemans and D. P. Williamson. Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming. *Journal of the ACM* **42**(6) (1995), 1115–1145. [DOI](https://doi.org/10.1145/227683.227684) · [Versión del autor](https://www-math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf).

13. R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz. Positive definite completions of partial Hermitian matrices. *Linear Algebra and its Applications* **58** (1984), 109–124. [DOI](https://doi.org/10.1016/0024-3795(84)90207-6).

14. Y. Zheng, G. Fantuzzi, A. Papachristodoulou, P. Goulart, and A. Wynn. Chordal decomposition in operator-splitting methods for sparse semidefinite programs. *Mathematical Programming* **180** (2020), 489–532. [DOI](https://doi.org/10.1007/s10107-019-01366-3).

15. G. Obozinski, L. Jacob, and J.-P. Vert. Group Lasso with Overlaps: the Latent Group Lasso approach. 2011. [arXiv:1110.0413](https://arxiv.org/abs/1110.0413).

16. N. Srebro and A. Shraibman. Rank, trace-norm and max-norm. In *Learning Theory*, COLT 2005, LNAI 3559, Springer, 2005, 545–560. [DOI](https://doi.org/10.1007/11503415_37).

17. G. Nævdal and H. J. Woerdeman. Cone inclusion numbers. *SIAM Journal on Matrix Analysis and Applications* **19**(3) (1998), 613–639. [DOI](https://doi.org/10.1137/S0895479896296908).

18. M. Laurent and A. Varvitsiotis. Computing the Grothendieck constant of some graph classes. *Operations Research Letters* **39**(6) (2011), 452–456. [DOI](https://doi.org/10.1016/j.orl.2011.09.003).
