# Conos semidefinidos positivos dispersos y politopos de emparejamientos: optimización cuadrática exacta

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo II · Preprint 1.0 · 8 de diciembre de 2026**  
**DOI:** [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172)  
**Repositorio:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## Resumen

Sea $G$ un grafo simple finito. Considérense las matrices reales simétricas $Y$ con soporte en sus aristas y tales que $I+Y$ sea semidefinida positiva (PSD). La envolvente convexa de los vectores de cuadrados de las entradas en las aristas es el politopo de emparejamientos de $G$ si y solo si $G$ carece de triángulos. Una desigualdad de momentos espectrales explica las restricciones de conjunto impar. Para números reales $\lambda_i\ge-1$ con momentos primero y tercero nulos, la suma de sus cuadrados es a lo sumo el doble de la menor de las multiplicidades positiva y negativa. Hay igualdad si y solo si cada $\lambda_i$ pertenece a $\{-1,0,1\}$. Al aplicarla a las submatrices principales se obtienen todas las restricciones de conjunto impar de la descripción de Edmonds y se caracteriza el espectro de las realizaciones que las saturan. Las restricciones de grado se deducen de la desigualdad de Bessel para los vectores de Gram correspondientes a los vecinos de cada vértice. Las matrices de adyacencia de emparejamientos alcanzan el óptimo de cualquier objetivo lineal en los cuadrados de las entradas de arista. En los grafos libres de triángulos, la identidad de envolventes se extiende a las potencias de los valores absolutos con exponente $r\ge2$. Para $0<r<2$ la identidad se cumple exactamente en los grafos de grado máximo a lo sumo uno. La propia imagen por cuadrados coincide con el politopo de emparejamientos exactamente en las uniones disjuntas de estrellas.

**Clasificación Matemática 2020.** Primarias 05C70, 90C22. Secundarias 05C50, 15A42, 15B48, 52B12, 68V20.

**Palabras clave.** Politopo de emparejamientos, matrices semidefinidas positivas dispersas, momentos espectrales, inercia, desigualdades de conjunto impar, bosques de estrellas, Lean.

## 1. Introducción y teorema principal

Sea $G=(V,E)$ un grafo simple finito de orden $n=|V|$. Denótese por $\mathbb S^V$ el espacio de matrices reales simétricas indexadas por $V$. La notación $X\succeq0$ significa que $X$ es semidefinida positiva (PSD). Considérese el conjunto de correcciones dispersas normalizadas

$$
\mathcal C(G)=\{Y\in\mathbb S^V:I+Y\succeq0,\ 
Y_{ij}=0\text{ cuando }\{i,j\}\notin E\}.
\tag{1.1}
$$

La condición de soporte abarca la diagonal. Se admiten entradas nulas en las aristas. Para una arista no orientada $e=\{i,j\}$ se escribe $Y_e=Y_{ij}$, cantidad bien definida por simetría. Para $r>0$, sea

$$
\mathcal Q_r(G)=\{(|Y_e|^r)_{e\in E}:Y\in\mathcal C(G)\}.
\tag{1.2}
$$

Para un emparejamiento $M$ de $G$, sea $\chi^M$ su vector de incidencia. Por el teorema de Edmonds [1] (véase también Schrijver [2]), el politopo de emparejamientos $P_M(G)=\operatorname{conv}\{\chi^M:M\text{ emparejamiento de }G\}$ está formado por los vectores no negativos que satisfacen

$$
\sum_{e\ni v}x_e\le1\quad(v\in V),\qquad
\sum_{e\in E(S)}x_e\le\frac{|S|-1}{2}
\quad(S\subseteq V,\ |S|\text{ impar}),
\tag{1.3}
$$

donde $E(S)$ es el conjunto de aristas cuyos dos extremos pertenecen a $S$.

**Teorema 1.1 (cuadrados de correcciones PSD y emparejamientos).** Para todo grafo simple finito $G$,

$$
\operatorname{conv}\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ es libre de triángulos}.
\tag{1.4}
$$

Las matrices $I+Y$ de (1.1) son exactamente las matrices de Gram de familias de vectores unitarios reales $(u_i)_{i\in V}$ con $u_i\perp u_j$ siempre que $i$ y $j$ sean distintos y no adyacentes. Son representaciones ortonormales en la convención de Lovász [9, capítulo 10, p. 151]. Por tanto, $\mathcal Q_2(G)$ recoge los cuadrados de los productos internos $|\langle u_i,u_j\rangle|^2$ en las aristas. En un grafo sin triángulos, todo funcional lineal en estos cuadrados alcanza su máximo en el vector de incidencia de un emparejamiento (Corolario 5.1).

Stephen y Tunçel [8, Teorema 5.1 y su demostración, pp. 6–7] parten de las restricciones de no negatividad y de grado para el grafo completo $K_{2k+1}$, con $k\ge1$. Tras $k-1$ rondas del operador $N_+$ de Lovász–Schrijver, todavía hay un punto factible que viola la desigualdad de conjunto impar para los $2k+1$ vértices. En la ronda $k$ se obtiene el politopo de emparejamientos, por lo que el rango $N_+$ de esa desigualdad es $k$. En el presente artículo, la desigualdad de conjunto impar se deduce de una sola cota de momentos espectrales aplicada al bloque principal de Gram correspondiente después de restarle la identidad. La aplicación de coordenadas de $Y$ a $(Y_e^2)_{e\in E}$ es no lineal, por lo que no es un levantamiento $N_+$ de la relajación de emparejamientos.

Las matrices de Gram dispersas de grafos sin triángulos también se han estudiado a través del rango semidefinido mínimo. Deaett [5] demuestra que dicho rango es al menos la mitad del orden del grafo cuando no hay vértices aislados y estudia la igualdad. Balla, Letzter y Sudakov [6] sitúan las representaciones ortonormales en un contexto extremal más general. Para todo grafo $G$ sin triángulos, incluso con vértices aislados, Lu, Wu y Zhou [7, Corolario 5.1, p. 16] obtienen $\min_{Y\in\mathcal C(G)}\operatorname{rank}(I+Y)=n-\nu(G)$, donde $\nu(G)$ denota el número de emparejamiento. Su convención permite ceros en las aristas. La fórmula del rango combina la cota de Rosenfeld–Deaett con la fórmula de Tutte–Berge.

El segundo resultado principal es la desigualdad de momentos del Lema 2.1. Su prueba vale sin hipótesis sobre grafos, y el caso de igualdad permite describir el espectro cuando se satura una desigualdad de conjunto impar. La Sección 5 da las clasificaciones por exponente y por convexidad de la imagen cuadrática. La Sección 6 relaciona la optimización cuadrática con el presupuesto adaptativo de completación de [3]. Los resultados incluyen el grafo vacío y los grafos sin aristas. Se adopta el valor cero para el grado máximo del grafo vacío.

La formalización en Lean reutiliza el teorema de Edmonds [4] y demuestra los Teoremas 1.1 y 5.2, el Teorema 5.3 en la forma equivalente de que cada arista tenga un extremo de grado a lo sumo uno, el Lema 2.1 con su caso de igualdad, la Proposición 3.1 y la cota sobre las entradas que se usa en (6.1). El [documento complementario](../05_formalization/companion-es.md) presenta las [72 declaraciones auditadas](../04_integrity/axiom-audit-72.txt) y sus dependencias axiomáticas. La observación posterior a la Proposición 3.1, el criterio de igualdad (6.2) y los cálculos del presupuesto para grafos bipartitos completos, bosques y $P_4$ se desarrollan en el texto.

## 2. Una desigualdad de momentos espectrales en función de la inercia

**Lema 2.1 (cota de momentos y caso de igualdad).** Sea $(\lambda_i)_{i=1}^n$ una lista finita de números reales tales que $\lambda_i\ge-1$, $\sum_i\lambda_i=0$ y $\sum_i\lambda_i^3=0$. Sean $n_+$ y $n_-$ las cantidades de términos estrictamente positivos y estrictamente negativos, respectivamente. Entonces

$$
\sum_i\lambda_i^2\le2\min(n_+,n_-)
\le2\lfloor n/2\rfloor.
\tag{2.1}
$$

En la primera desigualdad hay igualdad si y solo si $\lambda_i\in\{-1,0,1\}$ para todo $i$.

**Demostración.** Para $x\ge-1$ se tiene

$$
2x^2\le4\mathbf1_{\{x>0\}}+3x^3-5x,
\tag{2.2}
$$

$$
2x^2\le4\mathbf1_{\{x<0\}}+x^3+x.
\tag{2.3}
$$

La tabla da la diferencia entre los miembros derecho e izquierdo en cada intervalo de signos.

| Desigualdad | Dominio | Diferencia |
|---|---|---|
| (2.2) | $x>0$ | $(x-1)^2(3x+4)$ |
| (2.2) | $-1\le x\le0$ | $(-x)(1+x)(5-3x)$ |
| (2.3) | $x\ge0$ | $x(x-1)^2$ |
| (2.3) | $-1\le x<0$ | $(1+x)(x^2-3x+4)$ |

Cada expresión es no negativa en su dominio. En la última fila, $x^2-3x+4$ es estrictamente positivo. Al sumar (2.2) y (2.3) por separado y usar la anulación de los dos momentos se obtiene

$$
2\sum_i\lambda_i^2\le4n_+,\qquad
2\sum_i\lambda_i^2\le4n_-.
$$

Como $n_++n_-\le n$, queda demostrada (2.1).

Supóngase que hay igualdad en la primera desigualdad de (2.1). Elíjase la suma correspondiente a la menor multiplicidad. Cada sumando de la holgura es no negativo, luego todos se anulan. Las factorizaciones de la tabla muestran que los únicos valores posibles son $-1$, $0$ y $1$. Recíprocamente, para una lista con esos valores, el primer momento da $n_+=n_-$ y la suma de los cuadrados es $n_++n_-$. Esto demuestra la equivalencia. $\square$

Las dos desigualdades polinómicas son válidas en todo el intervalo $[-1,\infty)$, de modo que el lema no requiere una cota superior para los $\lambda_i$. La cota de paridad es óptima para todo $n$. Basta tomar $\lfloor n/2\rfloor$ copias de cada uno de los valores $-1$ y $1$, con un cero adicional si $n$ es impar.

**Corolario 2.2 (forma matricial).** Si $A=A^T$, $I+A\succeq0$ y $\operatorname{tr}A=\operatorname{tr}(A^3)=0$, entonces

$$
\sum_{i,j} A_{ij}^2=\operatorname{tr}(A^2)
\le2\min(n_+(A),n_-(A))\le2\lfloor n/2\rfloor.
\tag{2.4}
$$

Se alcanza la cota de inercia si y solo si $A^3=A$.

**Demostración.** Aplíquese el Lema 2.1 a los autovalores de $A$. La identidad $\operatorname{tr}(A^2)=\sum_{i,j} A_{ij}^2$ se debe a la simetría. Por diagonalización ortogonal, $A^3=A$ equivale a que todo autovalor pertenezca a $\{-1,0,1\}$. $\square$

## 3. Desigualdades de grado y de conjunto impar

Supóngase que $G$ es libre de triángulos y que $Y\in\mathcal C(G)$. Defínase $x_e=Y_e^2$ para cada arista. Estas coordenadas son no negativas.

### 3.1. Desigualdades de grado

Fíjese $i\in V$, denótese por $e_i$ el vector de la base canónica de índice $i$ y sea $u=Ye_i$. La ausencia de triángulos y la condición de soporte dan

$$
Y_{ij}Y_{jk}Y_{ki}=0\qquad(i,j,k\in V).
\tag{3.1}
$$

En particular, $u^TYu=0$ y $e_i^Tu=0$. Evaluar $I+Y$ en $e_i-u$ da

$$
0\le(e_i-u)^T(I+Y)(e_i-u)
=1-\sum_jY_{ij}^2.
\tag{3.2}
$$

En la representación de Gram, los vectores correspondientes a los vecinos de $i$ forman una familia ortonormal, pues ningún par de vecinos es adyacente. La desigualdad de Bessel para $u_i$ da $\sum_{j\sim i}|\langle u_i,u_j\rangle|^2\le1$, que es precisamente (3.2). Esta es también la cota normalizada por filas de [3, Lema 8.1].

### 3.2. Desigualdades de conjunto impar y casos de igualdad

Para $S\subseteq V$, la submatriz principal $Y[S]$ tiene diagonal nula y satisface $I_S+Y[S]\succeq0$. Por (3.1),

$$
\operatorname{tr}(Y[S]^3)=\sum_{i,j,k\in S}Y_{ij}Y_{jk}Y_{ki}=0.
$$

Por el Corolario 2.2 se obtiene

$$
2\sum_{e\in E(S)}x_e
=\operatorname{tr}(Y[S]^2)\le2\lfloor |S|/2\rfloor.
\tag{3.3}
$$

Para $|S|$ impar, esta es la desigualdad de conjunto impar de (1.3). Para $|S|$ par, se deduce también al sumar las desigualdades de grado. El teorema de Edmonds implica entonces $\mathcal Q_2(G)\subseteq P_M(G)$ y, por tanto, $\operatorname{conv}\mathcal Q_2(G)\subseteq P_M(G)$.

**Proposición 3.1 (rigidez de un conjunto impar saturado).** Sea $S\subseteq V$ de cardinal impar. Para $Y\in\mathcal C(G)$ en un grafo libre de triángulos, se cumple

$$
\sum_{e\in E(S)}Y_e^2=\frac{|S|-1}{2}
$$

si y solo si el espectro de $Y[S]$ contiene $(|S|-1)/2$ copias de cada uno de los valores $-1$ y $1$, y un solo cero. En particular, toda realización que satura la desigualdad satisface

$$
Y[S]^3=Y[S],\qquad
\operatorname{rank}(I_S+Y[S])=\frac{|S|+1}{2}.
\tag{3.4}
$$

**Demostración.** Escríbase $|S|=2k+1$. La saturación obliga a alcanzar la igualdad en ambos pasos de (2.4). Por tanto, cada autovalor es $-1$, $0$ o $1$. Como la traza es nula, las multiplicidades de $-1$ y $1$ coinciden. La igualdad $\operatorname{tr}(Y[S]^2)=2k$ fija ambas multiplicidades en $k$. El autovalor restante es cero. El rango se obtiene al sumar uno a cada autovalor. Recíprocamente, estas multiplicidades dan $\operatorname{tr}(Y[S]^2)=2k$ y, por tanto, la saturación. $\square$

Supóngase que $S$ está saturado y que $|S|=2k+1$. El grafo inducido $G[S]$ carece de triángulos y $Y[S]$ es una corrección factible en él. Por la inclusión que se acaba de demostrar, el vector de los cuadrados de las entradas de $Y[S]$ en las aristas pertenece a $P_M(G[S])$. Por saturación, sus coordenadas suman $k$. En el vector de incidencia de un emparejamiento, la suma de las coordenadas es el tamaño del emparejamiento, de modo que $k\le\nu(G[S])$. Como todo emparejamiento en $2k+1$ vértices tiene a lo sumo $k$ aristas, $\nu(G[S])=k$. Por consiguiente, algún emparejamiento cubre todos los vértices de $S$ salvo uno.

El rango mínimo también se deduce directamente de la cota de momentos, siguiendo la idea de Rosenfeld [10] y Deaett [5]. Sea $h=|S|=2k+1$ y sea $X=I_S+Z$ para cualquier $Z\in\mathcal C(G[S])$. La ecuación (3.3) da $\operatorname{tr}(X)=h$ y $\operatorname{tr}(X^2)\le 2h-1$. Al aplicar Cauchy–Schwarz a los autovalores no nulos de $X$ se obtiene

$$
h^2=(\operatorname{tr}X)^2\le\operatorname{rank}(X)\operatorname{tr}(X^2)\le(2h-1)\operatorname{rank}(X).
$$

Como $h^2/(2h-1)>h/2$, el entero $\operatorname{rank}(X)$ es al menos $k+1$. La ecuación (3.4) muestra que $I_S+Y[S]$ alcanza este mínimo.

## 4. Inclusión recíproca y obstrucción del triángulo

Para un emparejamiento $M$, tómese $Y_e=1$ en $M$ y asígnese cero a las demás entradas de $Y$. Tras permutar los vértices, $I+Y$ es diagonal por bloques, con bloques $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ en los pares emparejados y bloques escalares $1$ en los vértices libres. Por tanto, $Y\in\mathcal C(G)$ y el vector de cuadrados de sus entradas de arista es $\chi^M$. Se deduce que $P_M(G)\subseteq\operatorname{conv}\mathcal Q_2(G)$ para todo grafo.

Recíprocamente, si $G$ contiene un triángulo, tómese $Y_e=1$ en sus tres aristas y cero en las demás entradas. El bloque correspondiente de $I+Y$ es la matriz de unos de orden tres. En los demás vértices quedan bloques identidad. El vector de cuadrados tiene masa incidente dos en cada vértice del triángulo, lo que viola (1.3). Esto prueba que la ausencia de triángulos es necesaria y completa la demostración del Teorema 1.1. $\square$

## 5. Optimización exacta, potencias y convexidad

### 5.1. Objetivos ponderados

**Corolario 5.1 (optimización cuadrática exacta).** Si $G$ es libre de triángulos y $w:E\to\mathbb R$ es arbitrario, entonces

$$
\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2
=\max_{M\text{ emparejamiento}}\sum_{e\in M}w_e.
\tag{5.1}
$$

Ambos máximos se alcanzan y cada emparejamiento maximizador proporciona una corrección PSD maximizadora.

**Demostración.** El supremo de una función lineal sobre un conjunto coincide con el supremo sobre su envolvente convexa. Por el Teorema 1.1, el máximo sobre la envolvente se alcanza en el vector de incidencia de un emparejamiento. La construcción por adyacencia de la Sección 4 realiza ese vector en $\mathcal Q_2(G)$. $\square$

Tomando todos los pesos iguales a uno se obtiene

$$
\max_{Y\in\mathcal C(G)}\operatorname{tr}(Y^2)=2\nu(G).
\tag{5.2}
$$

### 5.2. Clasificación para exponentes positivos

**Teorema 5.2 (potencias positivas).** Para todo grafo simple finito $G$ y todo número real $r>0$,

$$
\operatorname{conv}\mathcal Q_r(G)=P_M(G)
\quad\Longleftrightarrow\quad
\begin{cases}
G\text{ es libre de triángulos},&r\ge2,\\
\Delta(G)\le1,&0<r<2.
\end{cases}
\tag{5.3}
$$

**Demostración.** Toda submatriz principal de orden dos de $I+Y$ correspondiente a una arista es PSD, de modo que $|Y_e|\le1$. Para $r\ge2$ se tiene

$$
0\le |Y_e|^r\le Y_e^2.
$$

Las desigualdades (1.3) muestran que $P_M(G)$ es cerrado por disminución de coordenadas en el ortante no negativo. Por tanto, el Teorema 1.1 implica $\mathcal Q_r(G)\subseteq P_M(G)$ cuando $G$ es libre de triángulos. Las matrices de adyacencia de emparejamientos realizan sus vectores de incidencia para todo $r>0$. Esto da la inclusión recíproca de envolventes convexas. Si el grafo contiene un triángulo, la construcción de la Sección 4 tiene el mismo vector binario para todo exponente positivo, de modo que la igualdad falla.

Sea ahora $0<r<2$. Si un vértice tiene dos vecinos distintos, asígnese $1/\sqrt2$ a las dos entradas de arista correspondientes y cero a todas las demás, incluida la arista entre los dos vecinos si existe. El bloque no nulo de $Y$ es la corrección de adyacencia de una estrella de dos hojas con autovalores $-1,0,1$. La corrección es factible, pero la suma de las potencias en las aristas incidentes al centro es

$$
2(1/\sqrt2)^r=2^{1-r/2}>1.
$$

Se viola la desigualdad de grado. Por último, si $\Delta(G)\le1$, el grafo es una unión de aristas disjuntas y vértices aislados. En cada arista el bloque PSD admite cualquier valor absoluto de $[0,1]$ independientemente de las demás. Toda potencia positiva transforma este intervalo en sí mismo, luego $\mathcal Q_r(G)=[0,1]^E=P_M(G)$. $\square$

### 5.3. Cuándo se puede prescindir de la envolvente convexa

Un bosque de estrellas es un grafo cuyas componentes conexas son estrellas. Se incluyen como tales los vértices aislados.

**Teorema 5.3 (imagen cuadrática antes de tomar la envolvente).** Para todo grafo simple finito $G$,

$$
\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ es un bosque de estrellas}.
\tag{5.4}
$$

En particular, dentro de la clase de grafos libres de triángulos, $\mathcal Q_2(G)$ es convexa exactamente en los bosques de estrellas.

**Demostración.** Para una estrella de centro $v$ y $d$ hojas, escríbase la corrección por bloques,

$$
I+Y=\begin{pmatrix}1&u^T\\u&I_d\end{pmatrix}.
$$

Por el complemento de Schur, esta matriz es PSD si y solo si $\sum_{j=1}^d u_j^2\le1$. La imagen por cuadrados es el símplex de vectores de arista no negativos de masa total a lo sumo uno, que es precisamente el politopo de emparejamientos de la estrella. Tomar productos sobre las componentes conexas prueba la suficiencia.

Para la necesidad, si $\mathcal Q_2(G)=P_M(G)$, el Teorema 1.1 implica que $G$ es libre de triángulos. Supóngase que existe un camino de longitud tres con vértices distintos $v_1,v_2,v_3,v_4$. El camino puede tener cuerdas. Sea $x$ el vector de valor $1/2$ en sus tres aristas y cero en todas las demás. Es el promedio de los vectores de incidencia de dos emparejamientos, uno formado por las dos aristas exteriores y el otro por la arista central. Por tanto, $x\in P_M(G)$.

Si $x\in\mathcal Q_2(G)$, elíjase una realización $Y\in\mathcal C(G)$ y escríbase $e=e_{v_2}$. La desigualdad de grado (3.2) en $v_2$ está saturada, de modo que

$$
(e-Ye)^T(I+Y)(e-Ye)=0.
$$

Para una matriz PSD $X$, la condición $z^TXz=0$ implica $Xz=0$ por descomposición espectral. Al aplicar este hecho a $X=I+Y$ se obtiene $(I+Y)(e-Ye)=0$, es decir, $Y^2e=e$. Ahora bien, todas las entradas fuera del camino elegido son nulas, de donde

$$
|(Y^2)_{v_4v_2}|=|Y_{v_4v_3}Y_{v_3v_2}|=\frac12,
$$

en contradicción con $Y^2e=e$.

Queda por ver que todo grafo conexo libre de triángulos sin caminos de longitud tres es una estrella. Si algún vértice $v$ tiene al menos dos vecinos, cada uno de ellos debe tener grado uno. Un segundo vecino de cualquiera de ellos, junto con otro vecino de $v$, daría un camino de longitud tres, pues la ausencia de triángulos impide que los vértices coincidan. Por conexidad, todo vértice distinto de $v$ tiene que ser una de sus hojas. Si ningún vértice tiene grado al menos dos, el grafo conexo es una arista o un vértice aislado. Esto prueba la necesidad. La última afirmación se sigue del Teorema 1.1. $\square$

La diferencia del Teorema 5.3 ya se observa en una sección bidimensional del camino $P_4$. Sean $x_{12}=x_{34}=s$ y $x_{23}=t$. Al tomar el complemento de Schur respecto de las dos entradas diagonales de las hojas en $I+Y$, queda una matriz simétrica $2\times2$ con diagonal $1-s$ y entrada fuera de la diagonal $Y_{23}$, donde $Y_{23}^2=t$. Por tanto, en esta sección la imagen por cuadrados satisface exactamente $0\le s\le1$ y $0\le t\le(1-s)^2$. En la misma sección, las desigualdades de emparejamiento dan $0\le t\le1-s$. La Figura 1 señala el punto medio empleado en la demostración.

![Politopo de emparejamientos e imagen por cuadrados en una sección del camino de cuatro vértices](figures/path-slice.png)

*Figura 1. La curva continua delimita la imagen por cuadrados de $P_4$. El segmento recto delimita el politopo de emparejamientos. Su punto medio $(1/2,1/2)$ es el promedio de los dos vectores de emparejamiento de los extremos.*

## 6. El presupuesto adaptativo de completación PSD

En [3, Teorema 10.1] se identifica el presupuesto adaptativo de traza para la completación semidefinida positiva robusta con

$$
B_{\mathrm{ad}}(G)=\max_{Y\in\mathcal C(G)}\sum_{i,j}|Y_{ij}|.
$$

Al combinar el Corolario 5.1 con Cauchy–Schwarz se obtiene una cota en función del número de emparejamiento.

**Corolario 6.1.** Si $G$ es libre de triángulos y tiene $m=|E|$ aristas, entonces

$$
B_{\mathrm{ad}}(G)\le2\sqrt{m\nu(G)}.
\tag{6.1}
$$

Cuando $m>0$, hay igualdad si y solo si existe $Y\in\mathcal C(G)$ tal que
$$
|Y_e|=\sqrt{\nu(G)/m}\qquad(e\in E).
\tag{6.2}
$$

**Demostración.** Por (5.2), para toda corrección factible $Y$,

$$
\sum_{i,j}|Y_{ij}|=2\sum_{e\in E}|Y_e|
\le2\sqrt{m\sum_{e\in E}Y_e^2}
\le2\sqrt{m\nu(G)}.
$$

Para $m>0$, tómese un maximizador de la fórmula dual adaptativa. La igualdad en Cauchy–Schwarz exige que todos los $|Y_e|$ sean iguales, y la igualdad en el último paso exige $\sum_eY_e^2=\nu(G)$. Su valor absoluto común es entonces $\sqrt{\nu(G)/m}$. Recíprocamente, toda corrección factible que satisface (6.2) alcanza la cota. Para $m=0$, ambos miembros de (6.1) se anulan. $\square$

Para $K_{p,q}$ con $1\le p\le q$, la cota es $2p\sqrt q$. Por (6.2), la igualdad requiere un bloque cruzado factible $H/\sqrt q$ con $H\in\{-1,1\}^{p\times q}$. El complemento de Schur da $I_p-HH^T/q\succeq0$. Como su diagonal es nula, toda la matriz es nula. Recíprocamente, si $HH^T=qI_p$, el bloque es factible. Por tanto, hay igualdad exactamente cuando existe una matriz parcial de Hadamard de tamaño $p\times q$, es decir, una matriz de signos con filas ortogonales. Esto también se deduce de la fórmula en términos de la norma nuclear [3, (11.11)].

En particular, $B_{\mathrm{ad}}(K_{1,q})=2\sqrt q$ para todo $q\ge1$. Para $K_{2,q}$ con $q\ge2$, dos filas de signos pueden ser ortogonales si y solo si $q$ es par. Por ello, la cota $4\sqrt q$ se alcanza para $q$ par y es estricta para valores impares $q\ge3$ [3, Teorema 11.5].

Sea $F$ un bosque de $n$ vértices. Fíjese una raíz en cada componente y elíjanse los signos $s_i\in\{-1,1\}$ desde la raíz hacia las hojas de modo que $s_i s_jY_{ij}=-|Y_{ij}|$ en cada arista. Entonces $0\le s^T(I+Y)s=n-2\sum_e|Y_e|$, de donde $B_{\mathrm{ad}}(F)\le n$. En $P_4$, el emparejamiento formado por las dos aristas de los extremos alcanza cuatro. Por tanto, $B_{\mathrm{ad}}(P_4)=4<2\sqrt6$.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó a desarrollar y comprobar los argumentos, a formalizar los resultados en Lean y a preparar el manuscrito. Claude (Anthropic) colaboró en la auditoría de las demostraciones y en la revisión del texto. El autor sigue siendo responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

1. J. Edmonds. Maximum matching and a polyhedron with 0,1-vertices. *Journal of Research of the National Bureau of Standards, Section B* **69B** (1965), 125–130. [DOI](https://doi.org/10.6028/jres.069B.013).

2. A. Schrijver. Short proofs on the matching polyhedron. *Journal of Combinatorial Theory, Series B* **34** (1983), 104–108. [DOI](https://doi.org/10.1016/0095-8956(83)90011-4).

3. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Artículo I, Preprint 1.0.1, 2026. [DOI](https://doi.org/10.5281/zenodo.24973117) · [Manuscrito en español, versión 1.0.1](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/paper-i-es.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean).

4. J. P. Traverso Gianini. *Edmonds' matching polytopes in Lean 4*. Desarrollo formal, 2026. [Revisión de la fuente 6198b83](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab).

5. L. Deaett. The minimum semidefinite rank of a triangle-free graph. *Linear Algebra and its Applications* **434** (2011), 1945–1955. [DOI](https://doi.org/10.1016/j.laa.2010.11.052).

6. I. Balla, S. Letzter, and B. Sudakov. Orthonormal representations of $H$-free graphs. *Discrete & Computational Geometry* **64** (2020), 654–670. [DOI](https://doi.org/10.1007/s00454-020-00185-0).

7. Y. Lu, Q. Wu, and Q. Zhou. *Triangle-free Rank–Ramsey graphs from ordered incidence lifts*. Preprint, 2026. [arXiv:2610.22902v1](https://arxiv.org/abs/2610.22902v1) · [Corolario 5.1](https://arxiv.org/pdf/2610.22902v1#page=16).

8. T. Stephen and L. Tunçel. On a representation of the matching polytope via semidefinite liftings. *Mathematics of Operations Research* **24** (1999), 1–7. [DOI](https://doi.org/10.1287/moor.24.1.1) · [Teorema 5.1](https://www.sfu.ca/~tstephen/Papers/lsrank.pdf#page=6).

9. L. Lovász. *Graphs and Geometry*. American Mathematical Society Colloquium Publications, vol. 65. American Mathematical Society, Providence, RI, 2019. [DOI](https://doi.org/10.1090/coll/065).

10. M. Rosenfeld. Almost orthogonal lines in $E^d$. In *Applied Geometry and Discrete Mathematics: The Victor Klee Festschrift*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science **4**, American Mathematical Society, 1991, 489–492. [DOI](https://doi.org/10.1090/dimacs/004/38).
