# Imágenes por potencias de conos semidefinidos positivos dispersos: convexidad, descomposición en bloques y complejidad computacional

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo III · Preprint 1.0 · 8 de diciembre de 2026**  
**DOI:** 10.5281/zenodo.24989840 · [Edición en GitHub](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)  
**Repositorio:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## Resumen

Sea $G$ un grafo simple finito y sea $r>0$. Sea $\mathcal Q_r(G)$ el conjunto de vectores que se obtienen al elevar a la potencia $r$ los valores absolutos de las entradas de arista de una matriz de correlación real con ceros fuera de las aristas y de la diagonal. Su envolvente convexa es un politopo si y solo si coincide con el politopo de emparejamientos. La propia imagen es convexa exactamente en los bosques para $0<r<1$, los cactus para $r=1$, las uniones disjuntas de estrellas y triángulos para $1<r\le2$ y los grafos de grado máximo a lo sumo uno para $r>2$. Para $r\ge2$, una descomposición semidefinida positiva en los vértices de corte y una asignación independiente de los vértices permiten descomponer la envolvente en bloques. Se obtiene una formulación semidefinida de tamaño lineal en cactus y un algoritmo polinomial exacto para pesos racionales cuando cada bloque es libre de triángulos o es un triángulo. En grafos generales es NP-difícil distinguir entre alcanzar un valor dado y sufrir una pérdida relativa constante, incluso con pesos cero y uno.

**Clasificación Matemática 2020.** Primarias 05C50, 90C22. Secundarias 05C70, 15B48, 52A05, 68Q25, 68V20.  
**Palabras clave.** Matrices semidefinidas positivas dispersas, politopos de emparejamientos, eliptopo, grafos cactus, dimensión de ortogonalidad, convexidad.

## 1. Introducción

El Artículo I, *Robust positive semidefinite completion: compatible reserves and attained duality in Lean* [1, Teoremas 10.1 y 10.2], caracteriza los presupuestos de traza adaptativo y reservado para la completación semidefinida positiva. La fórmula del presupuesto adaptativo conduce a un problema de optimización sobre matrices semidefinidas positivas dispersas normalizadas. El Artículo II, *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization* [2, Teorema 1.1], identifica la envolvente convexa de los cuadrados de sus entradas de arista con el politopo de emparejamientos exactamente cuando el grafo es libre de triángulos. ¿Cómo cambia la convexidad con el exponente y cómo intervienen los vértices de corte en la optimización?

Sea $G=(V,E)$ un grafo simple finito. Se define

$$
\mathcal C(G)=\{Y=Y^T:I+Y\succeq0,\ Y_{ij}=0\text{ si }\{i,j\}\notin E\},
$$

donde la condición de soporte incluye la diagonal. Para cada arista no orientada $e=\{i,j\}$ se denota por $Y_e$ la entrada $Y_{ij}$. Para $r>0$, sean

$$
\mathcal Q_r(G)=\{(|Y_e|^r)_{e\in E}:Y\in\mathcal C(G)\},\qquad
\mathcal H_r(G)=\operatorname{conv}\mathcal Q_r(G).
\tag{1.1}
$$

Estos conjuntos son compactos. Una entrada sobre una arista prescrita puede ser cero. Para $r\ge2$, el Artículo II [2, Teorema 5.2] identifica $\mathcal H_r(G)$ con el politopo de emparejamientos $P_M(G)$ exactamente en los grafos libres de triángulos. Para $0<r<2$, los grafos correspondientes tienen grado máximo a lo sumo uno.

Las secciones 3 y 4 caracterizan la poliedralidad de la envolvente y la convexidad de la imagen. Para el exponente uno, tres caminos internamente disjuntos con los mismos dos extremos obstruyen la convexidad. Las secciones 5 y 6 obtienen la estructura por bloques de la envolvente para $r\ge2$ al descomponer las matrices semidefinidas positivas dispersas en los vértices de corte [3]. La sección 7 aplica esta descomposición a la optimización exacta y demuestra la dificultad del problema en grafos generales. La sección 8 retoma los presupuestos de completación del Artículo I.

El Artículo II [2] formaliza en Lean las clasificaciones relativas a los emparejamientos y a los exponentes. El [complemento de formalización de este artículo](https://github.com/jtraverso/lovasz-theta/blob/3574e999c33ea384a369e5a2f5d35ba01a1e25d1/preprints/PSD-QUADRATIC-III/05_formalization/companion-es.pdf) documenta los nueve lemas escalares de Lean usados en el oráculo del triángulo y dos lemas escalares para la cota de pérdida del Apéndice A. Las demostraciones de las clasificaciones de grafos, del algoritmo por bloques y de las reducciones de complejidad aparecen a continuación.

## 2. El triángulo y dos operaciones de restricción

**Lema 2.1 (restricciones).** Si $F$ es un subgrafo inducido de $G$, la proyección sobre las coordenadas de $E(F)$ lleva $\mathcal Q_r(G)$ sobre $\mathcal Q_r(F)$ y $\mathcal H_r(G)$ sobre $\mathcal H_r(F)$. Si $F$ tiene los mismos vértices que $G$ y un subconjunto arbitrario de sus aristas, entonces

$$
\mathcal H_r(G)\cap\{x:x_e=0\ (e\in E(G)\setminus E(F))\}
=\iota_F\mathcal H_r(F),
\tag{2.1}
$$

donde $\iota_F$ extiende por cero. Al suprimir al menos una arista, la intersección en (2.1) es una cara expuesta. La identidad también vale para $\mathcal Q_r$.

**Demostración.** Una submatriz principal de una matriz semidefinida positiva sigue siendo semidefinida positiva, y toda realización sobre un subgrafo inducido se extiende tomando la suma directa con la identidad. Para la supresión de aristas, todas las coordenadas son no negativas. Si una coordenada de una combinación convexa es cero, esa coordenada se anula en cada término de peso positivo. La entrada de la matriz se anula exactamente cuando se anula la potencia de su valor absoluto. Esto prueba ambas identidades. La suma de las coordenadas suprimidas expone la cara al alcanzar su mínimo cero. $\square$

**Proposición 2.2 (la imagen cuadrática del triángulo).** Sea $\mathcal E_3$ el conjunto de ternas de entradas fuera de la diagonal de las matrices de correlación reales de orden tres. Escribamos $\mathbf1=(1,1,1)$. Entonces

$$
\mathcal Q_2(K_3)=\operatorname{conv}\left(\{0\}\cup\frac{\mathbf1+\mathcal E_3}{2}\right).
\tag{2.2}
$$

Equivalentemente, $x=(x_{12},x_{13},x_{23})$ pertenece a este conjunto si y solo si existen $0\le\lambda\le1$ y una matriz real simétrica $W$ de orden tres tales que

$$
W\succeq0,\qquad W_{ii}=\lambda,\qquad
x_{ij}=\frac{\lambda+W_{ij}}2.
\tag{2.3}
$$

**Demostración.** La geometría y las caras del eliptopo de orden tres se estudian en [4, 5]. Pongamos $x=x_{12}$, $y=x_{13}$, $z=x_{23}$ y $s=x+y+z$. Los menores principales de orden dos de una matriz de correlación dan $0\le x,y,z\le1$. Entre las posibles elecciones de signos de las entradas con esos cuadrados, la elección no negativa maximiza el determinante. Este vale $1-s+2\sqrt{xyz}$. Por lo tanto,

$$
(x,y,z)\in\mathcal Q_2(K_3)
\iff 0\le x,y,z\le1,\quad s-1\le2\sqrt{xyz}.
\tag{2.4}
$$

Sean $a=2x-1$, $b=2y-1$ y $c=2z-1$. Al desarrollar por la primera fila el determinante de la matriz de correlación con entradas $a,b,c$ fuera de la diagonal, se obtiene

$$
1-a^2-b^2-c^2+2abc=4\bigl(4xyz-(s-1)^2\bigr).
\tag{2.5}
$$

Es semidefinida positiva exactamente cuando $0\le x,y,z\le1$ y $|s-1|\le2\sqrt{xyz}$. Por tanto, la copia afín $(\mathbf1+\mathcal E_3)/2$ del eliptopo está en la imagen cuadrática. Recíprocamente, todo punto de la imagen con $s\ge1$ pertenece a esa copia. Si $s\le1$, el punto pertenece al símplex generado por el origen y los tres vectores de la base canónica. Estos últimos pertenecen a la copia afín por (2.5).

Finalmente, si $I+Y\succeq0$ realiza $x$, la matriz $I+\sqrt tY\succeq0$ realiza $tx$ para $0\le t\le1$. Por convexidad del eliptopo afín, toda combinación convexa de sus puntos y del origen es una contracción radial de un punto del propio eliptopo afín. Así se obtiene (2.2). Si $\lambda>0$, al dividir $W$ por $\lambda$ en (2.3) se obtiene una matriz de correlación. Si $\lambda=0$, la positividad semidefinida implica $W=0$. Por tanto, (2.3) es la descripción homogénea de (2.2). $\square$

**Proposición 2.3 (una función de soporte con curvatura).** Para $c\ge1/2$,

$$
\max_{x\in\mathcal Q_2(K_3)}(x_{12}+x_{13}-cx_{23})
=1+\frac1{4c}.
\tag{2.6}
$$

**Demostración.** Sean $u,v,w$ vectores unitarios de Gram y sea $t=|\langle v,w\rangle|$. El mayor autovalor de $vv^T+ww^T$ es $1+t$, incluso para $t=1$. Por tanto,

$$
|\langle u,v\rangle|^2+|\langle u,w\rangle|^2\le1+t.
$$

Para cada $0\le t\le1$ se alcanza la igualdad tomando $\langle v,w\rangle=t$ y $u=(v+w)/\sqrt{2+2t}$. El máximo de (2.6) es, pues, el máximo de $1+t-ct^2$ en $[0,1]$, que se alcanza en $t=1/(2c)$. $\square$

**Proposición 2.4 (alcance de la descripción por el eliptopo afín).** Para $n\ge1$ sea $\mathcal E_n$ el eliptopo real en las coordenadas fuera de la diagonal y sea $A_n=\operatorname{conv}(\{0\}\cup(\mathbf1+\mathcal E_n)/2)$. Entonces

$$
\begin{aligned}
A_n&=\mathcal H_2(K_n) &&(1\le n\le3),\\
A_n&\subsetneq\mathcal H_2(K_n) &&(4\le n\le5),\\
A_n&\not\subseteq\mathcal H_2(K_n) &&(n\ge6),\\
\mathcal H_2(K_n)&\not\subseteq A_n &&(n\ge4).
\end{aligned}
\tag{2.7}
$$

En particular, para todo $n\ge6$ ninguno de los dos conjuntos convexos contiene al otro.

**Demostración.** Toda matriz de correlación de rango a lo sumo dos es la matriz de Gram de vectores unitarios del plano $(\cos\theta_i,\sin\theta_i)$. Al sumar uno a sus entradas y dividir por dos se obtienen los cuadrados de los productos internos de $(\cos(\theta_i/2),\sin(\theta_i/2))$. Su imagen afín pertenece, por tanto, a $\mathcal Q_2(K_n)$. Todo punto extremo del eliptopo real tiene rango $d$ con $d(d+1)/2\le n$ [6, Teorema 1(b) y Corolario 2]. En efecto, si sus vectores de Gram generan $\mathbb R^d$ y $d(d+1)/2>n$, existe una matriz simétrica no nula $D$ tal que $u_i^TDu_i=0$ para todo $i$. Para $\varepsilon>0$ suficientemente pequeño, las formas $I_d\pm\varepsilon D$ evaluadas sobre esos vectores dan dos matrices de correlación distintas cuyo promedio es la matriz inicial. Si $n\le5$, todo punto extremo tiene entonces rango a lo sumo dos. Por compacidad y convexidad se obtiene $A_n\subseteq\mathcal H_2(K_n)$.

Para $n=1$ los dos conjuntos constan del vector vacío y para $n=2$ ambos son el intervalo $[0,1]$. La igualdad para $n=3$ es la Proposición 2.2.

Para $n\ge4$, el vector de una sola arista $12$ pertenece a $\mathcal Q_2(K_n)$. Si perteneciera a $A_n$, la versión de (2.3) de orden $n$ daría un $\lambda>0$ y una matriz semidefinida positiva $W$ con diagonal $\lambda$ y entradas $W_{ij}=2x_{ij}-\lambda$. Las tres coordenadas de arista sobre los vértices $1,3,4$ son cero. La forma cuadrática de ese bloque principal evaluada en el vector de unos vale $-3\lambda$, una contradicción. La inclusión es, pues, estricta para $n=4,5$, y la no inclusión vale para todo orden mayor.

Para la otra no inclusión tomemos los siguientes seis vectores unitarios de $\mathbb R^3$,

$$
e_1,\ e_2,\ e_3,\ 
(e_1+e_2)/\sqrt2,\ (e_1+e_3)/\sqrt2,\ (e_2+e_3)/\sqrt2,
$$

y sea $R$ su matriz de Gram. Es una matriz de correlación extrema de rango tres, pues los seis productos exteriores generan el espacio de matrices simétricas de orden tres. En efecto, si $R$ es el promedio de dos matrices de correlación, el núcleo de cada una contiene $\ker R$. Ambas se representan, por tanto, sobre los mismos seis vectores con sendas formas simétricas $M_+$ y $M_-$. La diagonal unitaria impone $u_i^TM_\pm u_i=1$ en los seis vectores de la lista. Esto fija en uno todas las entradas diagonales de $M_\pm$ y en cero todas las demás. Las dos matrices de correlación coinciden con $R$.

Denotemos por $u_1,\ldots,u_6$ los vectores en el orden indicado. Se cumple

$$
u_1+\sqrt2\,u_6=u_2+\sqrt2\,u_5=u_3+\sqrt2\,u_4.
$$

Sea $X=(J+R)/2$, incluida la diagonal, donde $J$ es la matriz de unos. Es la matriz de Gram de los vectores $(1,u_i)/\sqrt2$. Las tres sumas ponderadas de estos vectores ampliados coinciden, pues sus coeficientes tienen la misma suma. Las diferencias entre los correspondientes vectores de coeficientes pertenecen, por tanto, a $\ker X$.

Supongamos que las entradas de $X$ fuera de la diagonal pertenecen a $\mathcal H_2(K_6)$. En cada término de una descomposición convexa tomemos vectores unitarios $z_i$ que lo realicen y pongamos $P_i=z_iz_i^T$. La matriz de correlaciones cuadráticas de ese término, con diagonal unitaria, es la matriz de Gram de los $P_i$ para el producto interno de Frobenius. Todo vector de $\ker X$ pertenece al núcleo de cada una de esas matrices de Gram de peso positivo, pues las formas cuadráticas correspondientes son no negativas y su promedio es cero. Por consiguiente,

$$
P_1+\sqrt2\,P_6=P_2+\sqrt2\,P_5=P_3+\sqrt2\,P_4
$$

en cada término de peso positivo. La imagen de una suma de dos proyectores de rango uno con pesos positivos es el subespacio generado por sus dos direcciones. Los tres pares generan, pues, un mismo subespacio de dimensión a lo sumo dos que contiene los seis vectores $z_i$.

En cada término elijamos ángulos planos para los seis vectores. Al duplicarlos se obtiene una matriz de Gram con entradas $2\langle z_i,z_j\rangle^2-1$. Al promediar estas matrices se expresaría $R$ como combinación convexa de matrices de correlación de rango a lo sumo dos, en contradicción con su extremalidad y su rango tres. Para $n>6$ añadimos copias de $u_1$ y proyectamos sobre los seis primeros vértices. Esto completa (2.7). $\square$

## 3. Poliedralidad para todo exponente positivo

**Teorema 3.1.** Para todo grafo simple finito $G$ y todo $r>0$,

$$
\mathcal H_r(G)\text{ es un politopo}
\iff
\begin{cases}
G\text{ es libre de triángulos},&r\ge2,\\
\Delta(G)\le1,&0<r<2.
\end{cases}
\tag{3.1}
$$

**Demostración.** En los dos casos del segundo miembro, el Teorema 5.2 del artículo II [2] da $\mathcal H_r(G)=P_M(G)$.

Supóngase que $0<r<2$ y que un vértice de $G$ tiene dos vecinos distintos. Al eliminar todas las aristas salvo las dos que lo unen a esos vecinos, quedan una estrella de dos hojas y vértices aislados. Su imagen por potencias es

$$
\{(x,y)\in\mathbb R_{\ge0}^2:x^{2/r}+y^{2/r}\le1\}.
$$

En efecto, la condición PSD para la estrella con entradas $a,b$ es $a^2+b^2\le1$. El conjunto descrito es convexo. Como $2/r>1$, el arco estrictamente convexo de su frontera contiene infinitos puntos extremos. Por el Lema 2.1, el conjunto es una cara expuesta de $\mathcal H_r(G)$. Toda cara de un politopo es un politopo, luego $\mathcal H_r(G)$ no puede serlo.

Supóngase ahora que $r\ge2$ y que $G$ contiene un triángulo. Por proyección sobre sus tres coordenadas, basta demostrar que $\mathcal H_r(K_3)$ no es un politopo. El siguiente argumento vale para todo $r\ge2$.

Sean $a=|\langle u,v\rangle|$, $b=|\langle u,w\rangle|$, $t=|\langle v,w\rangle|$ y $p=r/2\ge1$. Escríbase $d_a=1-a^2$, $d_b=1-b^2$, $d_t=1-t^2$ y sea $f(d)=1-(1-d)^p$ en $[0,1]$. La función $f$ es estrictamente creciente, cóncava y satisface $f(0)=0$. La desigualdad de la Proposición 2.3 da

$$
d_a+d_b\ge1-t.
$$

Para $t<1$, sea $m=\min(1,d_a+d_b)$. Entonces $m>d_t/2$. Por concavidad y por $f(0)=0$,

$$
f(d_a)+f(d_b)\ge f(m)>f(d_t/2)\ge \tfrac12 f(d_t).
$$

Para la primera desigualdad, si $m>0$, se aplica $f(d_i)\ge(d_i/m)f(m)$ a cada $d_i\le m$ y se suman las dos cotas. El caso $m=0$ es inmediato. La última desigualdad resulta de aplicar la concavidad en el punto medio de $0$ y $d_t$. Se obtiene $a^r+b^r-\tfrac12t^r<3/2$ cuando $t<1$. Cuando $t=1$, el mismo objetivo vale a lo sumo $3/2$, con igualdad solo si $a=b=1$. Por tanto, $(1,1,1)$ es el único maximizador de $x_{12}+x_{13}-\tfrac12x_{23}$ en $\mathcal H_r(K_3)$.

Para $c>1/2$, tómense vectores unitarios $v,w$ con $\langle v,w\rangle=t\in[0,1]$ y sea $u=(v+w)/\sqrt{2+2t}$. Entonces $|\langle u,v\rangle|^2=|\langle u,w\rangle|^2=(1+t)/2$, y el valor del objetivo es

$$
g_c(t)=2\left(\frac{1+t}{2}\right)^{r/2}-ct^r,\qquad 0\le t\le1.
$$

Como $g_c'(1)=r(1/2-c)<0$, para algún $t<1$ suficientemente próximo a uno se supera el valor en $(1,1,1)$. Así, ese punto deja de maximizar el objetivo para todo $c>1/2$, por próximo que esté $c$ a $1/2$. En un politopo, el maximizador único de un objetivo lineal es un vértice y sigue siendo el único maximizador para cualquier perturbación suficientemente pequeña del objetivo. En efecto, las diferencias de valor con los demás vértices son positivas y su mínimo también lo es, pues hay un número finito de vértices. La contradicción concluye la demostración. $\square$

**Corolario 3.2 (rigidez poliédrica).** Para todo grafo simple finito $G$ y todo $r>0$,

$$
\mathcal H_r(G)\text{ es un politopo}
\quad\Longleftrightarrow\quad
\mathcal H_r(G)=P_M(G).
\tag{3.2}
$$

**Demostración.** La implicación directa se sigue del Teorema 3.1 y de la clasificación por exponentes del artículo II. La recíproca es inmediata. $\square$

## 4. Convexidad antes de tomar la envolvente

La clasificación distingue lo que ocurre en los exponentes uno y dos. Un grafo cactus es un grafo cuyos bloques son vértices aislados, aristas o ciclos.

**Teorema 4.1 (todos los exponentes positivos).** Para todo grafo simple finito $G$ y todo $r>0$,

$$
\mathcal Q_r(G)\text{ es convexo}
\iff
\begin{cases}
G\text{ es un bosque},&0<r<1,\\
G\text{ es un cactus},&r=1,\\
G\text{ es una unión disjunta de estrellas y triángulos},&1<r\le2,\\
\Delta(G)\le1,&r>2.
\end{cases}
\tag{4.1}
$$

Se considera que un vértice aislado es una estrella y que el grado máximo del grafo vacío es cero. La Tabla 1 reúne ambas clasificaciones.

| Exponente | Convexidad de la imagen $\mathcal Q_r$ | Poliedralidad de la envolvente $\mathcal H_r$ |
|---|---|---|
| $0<r<1$ | Bosques | Grado máximo a lo sumo uno |
| $r=1$ | Grafos cactus | Grado máximo a lo sumo uno |
| $1<r<2$ | Uniones disjuntas de estrellas y triángulos | Grado máximo a lo sumo uno |
| $r=2$ | Uniones disjuntas de estrellas y triángulos | Grafos libres de triángulos |
| $r>2$ | Grado máximo a lo sumo uno | Grafos libres de triángulos |

*Tabla 1. Clases de grafos en las que la imagen por potencias es convexa y clases en las que su envolvente convexa es un politopo.*

### 4.1. El intervalo $1<r\le2$

En una estrella con $d$ hojas, el complemento de Schur respecto del bloque identidad de las hojas da la condición exacta

$$
\mathcal Q_r(K_{1,d})=
\{x\ge0:\ \sum_e x_e^{2/r}\le1\}.
\tag{4.2}
$$

Este conjunto es convexo para $0<r\le2$. Para $r=1$, una vez fijados los valores absolutos de las entradas de una matriz de correlación de orden tres, se maximiza su determinante tomando todas las entradas no negativas. Así, $\mathcal Q_1(K_3)$ es la parte no negativa del eliptopo. Para $r=2$, la convexidad se sigue de la Proposición 2.2. El siguiente lema cubre los exponentes intermedios.

**Lema 4.2 (potencias intermedias del triángulo).** El conjunto $\mathcal Q_r(K_3)$ es convexo para $1\le r\le2$.

**Demostración.** Sea $f_r(\alpha)=\cos^r\alpha$ en $[0,\pi/2]$. Fijadas dos coordenadas $x,y\in[0,1]$ de la imagen por potencias, sean $\alpha=f_r^{-1}(x)$ y $\beta=f_r^{-1}(y)$. El menor valor factible de la tercera coordenada es

$$
L_r(x,y)=\bigl(\max(0,\cos(\alpha+\beta))\bigr)^r.
\tag{4.3}
$$

En efecto, la condición sobre el determinante de tres correlaciones no negativas $a,b,c$ es $(c-ab)^2\le(1-a^2)(1-b^2)$. El extremo inferior del intervalo para $c$, restringido a $c\ge0$, da (4.3). De manera equivalente, los ángulos $\alpha,\beta,\gamma$ asociados a las tres correlaciones no negativas deben satisfacer las tres desigualdades triangulares. Así, $\mathcal Q_r(K_3)$ es la intersección del cubo unidad con el epígrafo $z\ge L_r(x,y)$ y los dos epígrafos que se obtienen por permutación cíclica.

Para $r=1,2$, la función $L_r$ es convexa porque la imagen correspondiente es convexa y el valor mínimo de la tercera coordenada se alcanza para cada $(x,y)$. Para $1<r<2$, considérese la región abierta definida por $\alpha,\beta>0$, $\alpha+\beta<\pi/2$, con $x,y$ estrictamente entre cero y uno. A lo largo de una recta en las coordenadas $(x,y)$, escríbase $u=\alpha'$ y $v=\beta'$. Al derivar dos veces $L_r=f_r(\alpha+\beta)$ y usar $x''=y''=0$ para eliminar $\alpha'',\beta''$, se obtiene

$$
L_r''=
-f_r'(\alpha+\beta)
\bigl[k_r(\alpha)u^2+k_r(\beta)v^2-
k_r(\alpha+\beta)(u+v)^2\bigr],
\quad
k_r(t)=\frac{f_r''(t)}{f_r'(t)}
=\cot t-(r-1)\tan t.
\tag{4.4}
$$

Aquí $-f_r'(\alpha+\beta)>0$. Fijados los ángulos, la expresión entre corchetes es afín en $r$. Es no negativa para todo $u,v$ cuando $r=1$ y cuando $r=2$, pues en ambos extremos ya se ha probado la convexidad y el cambio de coordenadas tangentes es invertible. Por tanto, es no negativa en todo $[1,2]$.

Se usará el siguiente hecho unidimensional. Una función continua no negativa en un intervalo es convexa si lo es en cada componente del conjunto donde es positiva. En efecto, una componente positiva no puede tener dos extremos de valor cero, por la desigualdad de la cuerda. Si un segmento corta el conjunto de ceros, en cada tramo positivo la función queda por debajo de la cuerda que llega al cero correspondiente. Estas cuerdas, a su vez, quedan por debajo de la cuerda que une los extremos del segmento original. Se aplica este hecho sobre cada recta del cuadrado abierto: $L_r$ es continua, se anula donde $\alpha+\beta\ge\pi/2$ y tiene segunda derivada no negativa en cada intervalo donde es positiva. La convexidad se extiende a la frontera por continuidad. Las tres restricciones de epígrafo convexo prueban el lema. $\square$

Todo grafo conexo sin caminos de tres aristas sobre cuatro vértices distintos es una estrella o un triángulo. Si contiene un triángulo y algún otro vértice, por conexidad hay una arista que entra en el triángulo desde fuera. Esa arista, seguida de dos del triángulo, forma el camino. Si el grafo es libre de triángulos y un vértice tiene dos vecinos, cada uno debe tener grado uno. De lo contrario, una arista adicional en ese vecino completaría un camino de tres aristas con las dos anteriores. Por conexidad, el grafo es entonces una estrella.

Para probar la necesidad cuando $1<r\le2$, basta, por el Lema 2.1, considerar el camino de tres aristas $P_4$, aunque no sea inducido en $G$. En la sección donde las dos coordenadas exteriores valen $s$ y la central vale $t$, la imagen por potencias está dada exactamente por

$$
0\le s\le1,\qquad 0\le t\le F_r(s)=(1-s^{2/r})^r.
\tag{4.5}
$$

En efecto, al eliminar las dos hojas de una matriz de correlación que realiza el punto, el complemento de Schur de orden dos tiene diagonal $1-s^{2/r}$ y entrada fuera de la diagonal de valor absoluto $t^{1/r}$. Sea $p=2/r$. Al derivar se obtiene, para $0<s<1$,

$$
F_r''(s)=-2s^{p-2}(1-s^p)^{r-2}\bigl[(p-1)-s^p\bigr].
\tag{4.6}
$$

Para todo $1<r\le2$, la expresión entre corchetes es negativa cuando $s$ está suficientemente cerca de uno. La frontera superior es estrictamente convexa en un intervalo de longitud positiva, de modo que su hipógrafo no es convexo. La curvatura detecta la obstrucción para cada exponente de este intervalo.

![Curvas de frontera de la sección simétrica del camino de cuatro vértices](figures/path-power-es.png)

*Figura 1. Frontera superior $F_r(s)$ de la sección simétrica de $\mathcal Q_r(P_4)$. La curva es cóncava para $r\le1$. Para cada $r>1$ representado, la curva es estrictamente convexa cerca de $s=1$. Así se distingue el umbral en uno.*

El cálculo para la estrella, el Lema 4.2 y el producto cartesiano sobre las componentes disjuntas prueban la suficiencia en la tercera línea de (4.1).

### 4.2. Exponentes menores que uno

Si $F$ es un bosque, para cualquier elección de signos de las entradas se pueden cambiar los signos en los vértices hasta que todas las entradas de arista sean no positivas. Dado un vector $x$ de potencias en las aristas, sea $A(x^{1/r})$ la matriz de adyacencia simétrica no negativa con pesos $x_e^{1/r}$. Entonces

$$
x\in\mathcal Q_r(F)\quad\Longleftrightarrow\quad
x\ge0,\quad\lambda_{\max}(A(x^{1/r}))\le1.
\tag{4.7}
$$

Para $0<r\le1$, la aplicación $x\mapsto x^{1/r}$ es convexa en el semieje no negativo. El mayor autovalor es una función convexa de las matrices simétricas. Además, en las matrices simétricas no negativas, el mayor autovalor crece en sentido débil cuando aumentan las entradas: en el cociente de Rayleigh se puede sustituir cualquier vector unitario maximizador por el vector de sus valores absolutos. Al combinar estas propiedades se obtiene la convexidad del conjunto en (4.7).

Para la recíproca cuando $0<r<1$, en todo grafo que contiene un ciclo se pueden eliminar aristas hasta dejar ese ciclo y vértices aislados. En un ciclo de longitud $\ell\ge3$, elimínese una arista para obtener un camino que pasa por todos sus vértices. Sean $A$ la matriz de adyacencia sin pesos del camino, $C$ la matriz de adyacencia de la arista que lo cierra y $\rho$ el mayor autovalor de $A$. Póngase $\gamma=1/\rho$. La matriz $X_0=I-\gamma A$ es PSD y su núcleo tiene dimensión uno, generado por un vector estrictamente positivo $z$. Esto se ve también en los vectores propios sinusoidales del camino. Elíjase $\eta>0$ tan pequeño que $z^T(C-\eta A)z>0$. Para $\varepsilon>0$ suficientemente pequeño, la matriz

$$
X_1=I-(\gamma+\varepsilon\eta)A+\varepsilon C
$$

es definida positiva. Para verlo, descompóngase el espacio en el núcleo de $X_0$ y su complemento ortogonal. El bloque del complemento sigue siendo definido positivo. El complemento de Schur sobre el núcleo es un término estrictamente positivo de orden $\varepsilon$ menos un término de orden $\varepsilon^2$.

Tómese la combinación convexa de los vectores de potencias de $X_0$ y $X_1$ con peso $t$ en el segundo. En cualquier realización del vector resultante, todas las entradas del camino tienen el mismo valor absoluto

$$
a(t)=\bigl((1-t)\gamma^r+t(\gamma+\varepsilon\eta)^r\bigr)^{1/r},
$$

y la entrada de la arista de cierre tiene valor absoluto $\varepsilon t^{1/r}$. Tras cambiar signos en los vértices del camino, todas sus entradas son negativas. La forma cuadrática evaluada en $z$ queda acotada superiormente por

$$
-(a(t)-\gamma)z^TAz+\varepsilon t^{1/r}z^TCz.
$$

Como $a'(0)>0$ y $t^{1/r}=o(t)$, esta expresión es negativa para todo $t>0$ suficientemente pequeño. En esos puntos de la interpolación ninguna elección de signos es factible. Por tanto, todo ciclo impide la convexidad para $r<1$, y el Lema 2.1 extiende la obstrucción a cualquier grafo que contenga un ciclo.

### 4.3. El exponente uno y los subgrafos theta

En un cactus, fíjese un signo en cada arista de modo que el producto de los signos en cada ciclo de longitud $\ell$ sea $(-1)^{\ell-1}$. La elección es posible porque los ciclos distintos tienen conjuntos de aristas disjuntos. Un vector de valores absolutos de las entradas de arista admite una realización PSD si y solo si la admite con estos signos fijos.

Para demostrarlo, se usa la descomposición PSD del Lema 5.1, válida para cualquier diagonal no negativa. Cada arista pertenece a un único bloque. En un bloque que es un ciclo, todo menor principal propio es independiente de los signos: el subgrafo inducido correspondiente es un bosque y cambiar signos en sus vértices conserva el determinante. En el determinante del bloque entero, los únicos términos que dependen de los signos son los de las dos permutaciones que recorren el ciclo en sentidos opuestos. Suman $2(-1)^{\ell-1}$ veces el producto de las entradas con sus signos. La elección fijada maximiza esa suma. Así, todos los menores principales siguen siendo no negativos y el bloque sigue siendo PSD. En los bloques formados por una arista o un solo vértice la afirmación es inmediata. Al volver a sumar los bloques se preservan sus diagonales y cada arista recibe una sola contribución. Esto prueba la equivalencia. Con los signos fijos, el conjunto factible de valores absolutos es un espectroedro y, por tanto, es convexo.

Para la recíproca se construye una obstrucción en un grafo theta. Este grafo consta de tres caminos entre dos vértices distintos $a,b$, con conjuntos de vértices internos disjuntos dos a dos. A lo sumo uno de los caminos tiene longitud uno. Considérese tal grafo, al que pueden añadirse vértices aislados. Para cada camino de longitud al menos dos, fíjese una matriz de correlación definida positiva $D_i$ sobre sus vértices internos cuyas entradas sean positivas entre vértices consecutivos y nulas en las demás posiciones fuera de la diagonal. Por ejemplo, basta dar valor $1/4$ a todas las entradas entre vértices internos consecutivos: la diagonal estrictamente dominante garantiza que la matriz sea definida positiva. Sean $k_i$ el número de vértices internos y

$$
h_i=(D_i^{-1})_{11}>0,\quad
j_i=(D_i^{-1})_{k_i k_i}>0,\quad
q_i=|(D_i^{-1})_{1 k_i}|>0.
$$

La última desigualdad se sigue de la fórmula de los cofactores para una matriz tridiagonal cuyas entradas entre índices consecutivos son distintas de cero. Si hay un único vértice interno, la desigualdad es inmediata. Sea $d$ el número de caminos de longitud al menos dos. En cada uno elíjase el valor absoluto $\alpha_i>0$ de la primera arista de modo que $\alpha_i^2h_i=1/d$. Fíjense estos valores y los de todas las aristas internas. Sea $\beta_i$ el valor absoluto en la última arista de uno de dichos caminos. Al eliminar los vértices internos mediante complementos de Schur, queda una matriz de orden dos sobre $a,b$. Su primera entrada diagonal es cero, la segunda es $1-\sum_i\beta_i^2 j_i$ y su entrada fuera de la diagonal es una suma con signos de tres términos de valores absolutos

$$
c_i=\alpha_i\beta_iq_i
\quad\text{(caminos indirectos)},\qquad
c_i=|Y_{ab}|\quad\text{(arista directa, si existe)}.
\tag{4.8}
$$

Las entradas diagonales y los valores absolutos de las entradas de esquina de las inversas son independientes de los signos internos, pues cambiar signos en los vértices de un camino interno transforma su inversa por la misma congruencia diagonal. Se puede dar cualquier signo a cada uno de los tres términos eligiendo el signo de la última arista del camino o el de la arista directa. El complemento de Schur es PSD si y solo si la segunda entrada diagonal es no negativa y la suma con signos vale cero.

Elíjase $\delta>0$ suficientemente pequeño y asígnense a los tres términos de (4.8) los valores absolutos $(2,1,1)\delta$ en una primera realización y $(1,2,1)\delta$ en una segunda. La segunda entrada diagonal es positiva en ambas, pues cada $\beta_i$ es proporcional a $\delta$. En cada realización hay una elección de signos que anula la suma. Para el exponente uno, el punto medio conserva los valores absolutos de las primeras aristas y de las aristas internas, y los tres términos pasan a tener valores absolutos $(3/2,3/2,1)\delta$. Ninguno es la suma de los otros dos, de modo que ninguna elección de signos los cancela. La primera entrada diagonal del complemento de Schur sigue siendo cero. Por tanto, el punto medio es infactible.

Un grafo es un cactus si y solo si no contiene un subgrafo theta. Para comprobar la dirección no inmediata, tómese un ciclo de un bloque biconexo que no sea él mismo un ciclo. O bien hay una cuerda, o bien hay una componente exterior con al menos dos vecinos distintos en el ciclo. De haber un único vecino, este sería un vértice de corte del bloque. La cuerda o un camino a través de la componente, junto con los dos arcos del ciclo, da un subgrafo theta. El Lema 2.1 permite trasladar la obstrucción a $G$ fijando en cero las demás coordenadas de arista. Queda probada la segunda línea de (4.1).

### 4.4. Exponentes mayores que dos

Si un vértice tiene dos vecinos distintos, elimínense todas las aristas salvo las dos que lo unen a ellos. En la estrella resultante, si el punto medio de los vectores de incidencia de las dos aristas fuese factible, (4.2) daría $2(1/2)^{2/r}\le1$, lo que es falso para $r>2$. En un grafo de grado máximo a lo sumo uno, la imagen es todo el cubo unidad para cualquier exponente positivo. Junto con los apartados anteriores, esto concluye la demostración del Teorema 4.1. $\square$

## 5. Descomposición exacta en los vértices de corte

Sea $\mathcal B$ la familia de bloques de $G$, formada por los subgrafos biconexos maximales, las aristas puente y los vértices aislados. La descomposición vale para bloques arbitrarios. Se identifica cada bloque con su conjunto de vértices. Toda arista pertenece a un único bloque, cada bloque es inducido y el grafo bipartito de incidencia entre vértices y bloques es un bosque. Estas propiedades también se obtienen al descomponer recursivamente un grafo conexo por sus vértices de corte y considerar cada vértice aislado como un bloque.

Una asignación a bloques consiste en conjuntos $S_B\subseteq B$, para $B\in\mathcal B$, disjuntos dos a dos. Todo vector sobre $G[S_B]$ se extiende por cero a las demás aristas de $G$. Sea

$$
\mathcal U_r(G)=
\bigcup_{\substack{S_B\subseteq B\\S_B\cap S_D=\varnothing\ (B\ne D)}}
\left\{\sum_{B\in\mathcal B}\iota_{S_B}x_B:
x_B\in\mathcal Q_r(G[S_B])\right\}.
\tag{5.1}
$$

Los conjuntos elegidos que están vacíos o constan de un solo vértice no aportan coordenadas de arista.

**Lema 5.1 (descomposición PSD).** Si $X\succeq0$ tiene entradas nulas en los pares no adyacentes de $G$, entonces $X$ es una suma de matrices PSD $X_B$ con soporte en los bloques $B\in\mathcal B$.

**Demostración.** En un grafo conexo con más de un bloque, el árbol de bloques y vértices de corte tiene un bloque hoja $B$ que comparte un único vértice $v$ con el resto del grafo. Sean $U=B\setminus\{v\}$ y $R=V\setminus B$. En el orden $(U,v,R)$, la matriz tiene la forma

$$
X=\begin{pmatrix}
A&b&0\\
b^T&d&g^T\\
0&g&H
\end{pmatrix}\succeq0.
$$

Para cada $z\in\ker A$, al evaluar la forma cuadrática en $(sz,1,0)$ para todo $s$ real se obtiene $b^Tz=0$. Por tanto, $b\in\operatorname{range}A$ y existe un vector $u$ tal que $Au=b$. La matriz sobre $B$ dada por

$$
M_B=\begin{pmatrix}A&b\\b^T&u^TAu\end{pmatrix}
=\begin{pmatrix}I\\u^T\end{pmatrix}A\begin{pmatrix}I&u\end{pmatrix}
$$

es PSD. Extiéndase por cero. La matriz que queda al restarla de $X$ tiene soporte en $V\setminus U$ y es PSD, pues su forma cuadrática sobre cada $(t,z)$ en $(v,R)$ coincide con la de $X$ en $(-tu,t,z)$. Conserva todos los ceros requeridos. Se repite el procedimiento en el árbol de bloques restante. El último bloque ya no requiere descomposición. En un grafo disconexo se procede componente por componente. $\square$

**Teorema 5.2 (identidad de asignación a bloques).** Para todo grafo simple finito y todo $r\ge2$,

$$
\mathcal H_r(G)=\operatorname{conv}\mathcal U_r(G).
\tag{5.2}
$$

**Demostración.** Una asignación a bloques usa conjuntos disjuntos de vértices. Por tanto, la suma directa de las matrices de correlación factibles en los conjuntos seleccionados, con entradas diagonales unitarias en los vértices restantes, es factible en $G$. Así, $\mathcal U_r(G)\subseteq\mathcal Q_r(G)$.

Para la inclusión recíproca, sea $X=I+Y$ una realización de un punto de $\mathcal Q_r(G)$. Por el Lema 5.1, se puede escribir $X=\sum_B X_B$. Para $i\in B$, póngase $d_{iB}=(X_B)_{ii}$. Estas cantidades son no negativas y $\sum_{B\ni i}d_{iB}=1$ para cada vértice. En cada bloque, normalícense a uno las entradas diagonales positivas e incorpórense coordenadas unitarias independientes en los demás vértices de $B$. Se obtiene una matriz de correlación PSD $R_B$ con soporte en $G[B]$. En una matriz PSD, si una entrada diagonal es cero, también son cero toda su fila y su columna. Por tanto, para cada arista $ij$ en el único bloque $B$ que la contiene,

$$
Y_{ij}=\sqrt{d_{iB}d_{jB}}\,(R_B)_{ij}.
\tag{5.3}
$$

Póngase $f_{iB}=d_{iB}^{1/2-1/r}$ si $r>2$ y $f_{iB}=1$ si $r=2$. Sea $D_B$ la matriz diagonal con entradas $f_{iB}$. Como $0\le f_{iB}\le1$, la matriz

$$
T_B=D_BR_BD_B+I-D_B^2
$$

es una matriz de correlación con soporte en el bloque. De manera independiente para cada vértice $i$, asígnese este a uno de los bloques incidentes $B$ con probabilidad $d_{iB}$. Sea $S_B$ el conjunto de vértices asignados a $B$. La submatriz principal $T_B[S_B]$ es una realización local y los conjuntos $S_B$ son disjuntos dos a dos. El vector aleatorio resultante pertenece a $\mathcal U_r(G)$.

Para cada arista $ij$ de $B$, la probabilidad de que ambos extremos se asignen a $B$ es $d_{iB}d_{jB}$. Si ambas probabilidades son positivas, la esperanza de la coordenada elevada a la potencia $r$ es

$$
d_{iB}d_{jB}\left|f_{iB}f_{jB}(R_B)_{ij}\right|^r
=(d_{iB}d_{jB})^{r/2}|(R_B)_{ij}|^r
=|Y_{ij}|^r.
$$

Si alguna de las dos probabilidades es cero, tanto la esperanza como $Y_{ij}$ son cero. La asignación tiene soporte finito, de modo que el vector de potencias de las entradas de $Y$ es una combinación convexa finita de vectores de $\mathcal U_r(G)$. $\square$

La restricción sobre el exponente es necesaria para que el resultado valga en todos los grafos. En una estrella de dos hojas los bloques son aristas, por lo que el segundo miembro de (5.2) es el símplex de emparejamientos. Como se vio en la Sección 3, este símplex está estrictamente contenido en $\mathcal H_r$ para $0<r<2$.

En un grafo de bloques completos, (5.2) descompone la imagen convexificada mediante asignaciones a cliques con conjuntos disjuntos de vértices. La identidad sigue siendo válida para bloques arbitrarios.

**Proposición 5.3 (una obstrucción en un separador de dos vértices).** La identidad que se obtiene al sustituir los bloques de (5.2) por las cliques maximales de un grafo cordal falla incluso en el diamante formado por los triángulos $abc$ y $abd$ con arista común $ab$.

**Demostración.** Sean $u_c,u_d$ ortonormales y $\theta=\pi/6$. Tómense $u_a=\cos\theta\,u_c+\sin\theta\,u_d$ y $u_b=\sin\theta\,u_c+\cos\theta\,u_d$. Estos vectores de Gram son unitarios, $u_c\perp u_d$ y los cuadrados de sus correlaciones dan

$$
x_{ac}=x_{bd}=x_{ab}=3/4,\qquad
x_{ad}=x_{bc}=1/4.
$$

El objetivo $x_{ac}+x_{bd}+x_{ab}$ vale $9/4$. Este valor es óptimo. Para cualquier realización, sean $t=|\langle u_a,u_b\rangle|$ y $s=\sqrt{1-t^2}$. Como $u_c\perp u_d$, la desigualdad de Bessel da $x_{bd}\le1-|\langle u_b,u_c\rangle|^2$. Si $u_a,u_b$ son linealmente independientes, la restricción de $u_a u_a^T-u_b u_b^T$ al subespacio que generan tiene autovalores $s,-s$, como se comprueba mediante su traza y su determinante. Si son dependientes, la diferencia es nula. Así, $x_{ac}+x_{bd}\le1+s$ y el objetivo queda acotado por $1+s+t^2=9/4-(s-1/2)^2$.

En una asignación disjunta a las dos cliques maximales, si ambos vértices compartidos se asignan a la misma clique, el objetivo recibe a lo sumo dos contribuciones unitarias en ella y ninguna en la otra. Si se asignan a cliques distintas, la arista común aporta cero y las otras dos coordenadas con peso suman a lo sumo dos. La misma cota vale cuando se deja un vértice sin asignar, y por tanto también para toda combinación convexa de asignaciones. Al asignar $a,b,c$ a la clique $abc$ y tomar iguales sus tres vectores de Gram, se alcanza dos. La diferencia entre los óptimos es exactamente $1/4$. $\square$

## 6. Una formulación semidefinida con politopos de emparejamientos locales

Supóngase que cada bloque de $G$ es libre de triángulos o es un triángulo. Sean $\mathcal T$ la familia de bloques triangulares y $\mathcal F$ la de los demás bloques. Para cada arista se introduce una variable $p_e\ge0$. Para cada $B\in\mathcal T$ se introducen una variable $\lambda_B\ge0$ y una matriz simétrica $W_B$ de orden tres.

**Teorema 6.1.** El conjunto $\mathcal H_2(G)$ es exactamente la proyección sobre $x$ del siguiente sistema.

$$
\begin{aligned}
(p_e)_{e\in E(B)}&\in P_M(G[B]) &&(B\in\mathcal F),\\
W_B&\succeq0,\quad (W_B)_{ii}=\lambda_B &&(B\in\mathcal T,\ i\in B),\\
\lambda_B+\sum_{e\in E(B)}p_e&\le1 &&(B\in\mathcal T),\\
\sum_{e\ni v}p_e+\sum_{\substack{B\in\mathcal T\\v\in B}}\lambda_B&\le1 &&(v\in V),\\
x_e&=p_e &&(e\in E(B),\ B\in\mathcal F),\\
x_{ij}&=p_{ij}+\tfrac12(\lambda_B+(W_B)_{ij}) &&(ij\in E(B),\ B\in\mathcal T).
\end{aligned}
\tag{6.1}
$$

**Demostración.** Por el Teorema 5.2, se parte de una asignación a bloques con un vector de la imagen por cuadrados en cada conjunto elegido. En un bloque libre de triángulos, por el artículo II, cada vector local es una combinación convexa de vectores de incidencia de emparejamientos sobre los vértices seleccionados. En un bloque triangular, si se eligen dos vértices, el cuadrado de su entrada de arista puede tomar cualquier valor de $[0,1]$. Se representa mediante una combinación convexa del vector de incidencia de la arista y el vector cero. Si se eligen los tres vértices, su vector está en $\mathcal Q_2(K_3)$, la envolvente convexa descrita en la Proposición 2.2. Se lo puede representar como combinación convexa de un punto de la copia afín del eliptopo, que ocupa los tres vértices, y el origen. El estado vacío no ocupa ningún vértice. Todas estas representaciones usan solo vértices del conjunto elegido.

Al tomar esperanzas, $p_e$ es la probabilidad de elegir la arista $e$ en un emparejamiento y $\lambda_B$ es la probabilidad de elegir el estado del triángulo completo en la copia afín del eliptopo. En un triángulo se elige a lo sumo uno de los tres estados de arista o el estado del triángulo completo. Cada vértice queda ocupado en un único bloque a lo sumo. Al sumar las matrices de correlación de los estados del triángulo completo, ponderadas por sus probabilidades, se obtiene $W_B$ con diagonal $\lambda_B$. La contribución esperada en cada arista es la que figura en la última línea de (6.1). Queda probada la necesidad para toda combinación convexa de asignaciones a bloques.

Recíprocamente, supóngase factible el sistema (6.1). En cada bloque libre de triángulos elíjase una distribución finita sobre los emparejamientos cuyas probabilidades marginales de arista sean $p_e$. Tal distribución existe por la definición de $P_M$. En un triángulo elíjanse los estados de arista con probabilidades $p_e$, el estado del triángulo completo con probabilidad $\lambda_B$ y el estado vacío con la probabilidad restante. Si $\lambda_B>0$, las coordenadas del vector del triángulo completo son $(\lambda_B+(W_B)_{ij})/(2\lambda_B)$, factibles por la Proposición 2.2. Si $\lambda_B=0$, su contribución es nula. Sea $a_{vB}$ la probabilidad de que el estado de $B$ ocupe el vértice $v$. En un bloque libre de triángulos, dicha probabilidad es $\sum_{e\in E(B):e\ni v}p_e$. En un triángulo se añade $\lambda_B$ a esa suma. Las desigualdades de vértice dan $\sum_{B\ni v}a_{vB}\le1$.

Para acoplar las distribuciones, asígnese a cada vértice $v$ un estado que elige un bloque incidente $B$ con probabilidad $a_{vB}$ o no elige ninguno con probabilidad $1-\sum_{B\ni v}a_{vB}$. En la arista de incidencia entre $v$ y $B$, la condición de compatibilidad exige que el estado de $B$ ocupe $v$ exactamente cuando el estado de $v$ elige $B$. Ambas distribuciones locales asignan la misma probabilidad a este suceso.

Se trata de una extensión de distribuciones marginales en un árbol finito, caso particular del principio de consistencia acíclica de Vorob’ev [7]. Elíjase una raíz en cada componente del bosque de incidencia y tómese su estado según la distribución prescrita. En los nodos siguientes se toma el estado según su propia distribución, condicionada al valor del suceso binario fijado por su padre. Los sucesos de probabilidad nula nunca necesitan condicionamiento, pues también tienen probabilidad nula para el padre. Por inducción desde la raíz, cada nodo conserva su distribución marginal y todas las restricciones de incidencia se cumplen simultáneamente. En particular, cada vértice se usa a lo sumo en un bloque. Cada realización es una asignación a bloques con vectores factibles de la imagen por cuadrados y, por ello, pertenece a $\mathcal U_2(G)$. La esperanza de su vector de aristas es precisamente el vector $x$ de (6.1). El Teorema 5.2 prueba la suficiencia. $\square$

**Corolario 6.2 (grafos cactus).** Si cada bloque de $G$ consta de un solo vértice, una arista o un ciclo, entonces $\mathcal H_2(G)$ admite una formulación semidefinida extendida exacta de tamaño $O(|V|+|E|)$, con una matriz de orden tres por triángulo y, además de estas restricciones matriciales, solo desigualdades lineales escalares.

**Demostración.** Un bloque con un solo vértice no tiene coordenadas de arista. En un bloque de una arista, el politopo de emparejamientos es un intervalo. En un ciclo de longitud al menos cuatro, la no negatividad y las desigualdades de grado bastan si la longitud es par. Si es impar, se añade la desigualdad $\sum_{e\in E(B)}p_e\le(|B|-1)/2$. Para contrastar esta descripción con las desigualdades de Edmonds, obsérvese que todo subconjunto propio de vértices induce una unión disjunta de caminos y vértices aislados. En cada camino, al sumar las desigualdades de grado sobre la clase más pequeña de su bipartición se acota la masa de sus aristas internas por la parte entera de la mitad de su número de vértices. La suma sobre las componentes da la cota de conjunto impar requerida. En el ciclo completo, esta cota se sigue de la desigualdad adicional si la longitud es impar, y de sumar las desigualdades de grado si es par. La sustitución en (6.1) da un número lineal de variables y restricciones escalares y un bloque PSD de orden tres por triángulo. $\square$

Por consiguiente, en un cactus, cualquier objetivo cuadrático en las entradas de arista con pesos reales admite una formulación SDP exacta con estas matrices pequeñas. Su máximo se alcanza también en la imagen por cuadrados, pues el máximo de una función lineal sobre un conjunto compacto coincide con su máximo sobre la envolvente convexa. Por el Teorema 3.1, un bloque triangular no admite en general una formulación lineal finita. Para los bloques libres de triángulos de (6.1), los politopos de emparejamientos sirven como oráculos locales. La Proposición 7.4 da una cota inferior para la complejidad de extensión en esta clase.

## 7. Algoritmos y complejidad

Para una función de pesos $w:E\to\mathbb R$, escribimos

$$
\Phi_G(w)=\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2.
$$

El Teorema 6.1 permite calcular este máximo eligiendo aristas de un emparejamiento y bloques triangulares con conjuntos de vértices disjuntos. Al elegir un triángulo completo se ocupan sus tres vértices. El mayor peso de ese estado en un bloque triangular $B$ es

$$
T_B(w)=\tfrac12\left(\sum_{e\in E(B)}w_e+
\max_{R\in\mathcal E_3}\sum_{ij\in E(B)}w_{ij}R_{ij}\right).
\tag{7.1}
$$

Un estado de arista tiene el peso de la arista y ocupa sus dos extremos. El acoplamiento en el árbol de bloques del Teorema 6.1 demuestra que el máximo sobre estas elecciones es exacto, incluso con pesos negativos. Para pesos racionales, (7.1) se puede evaluar en aritmética racional.

### 7.1. Un oráculo exacto para el triángulo

Schmidt resolvió el problema general del estado fundamental del sistema clásico de tres espines [13, §III]. Su ecuación (61) identifica los acoplamientos que admiten óptimos colineales, y (65)–(67) dan las entradas de Gram óptimas en el caso coplanario. Al invertir los signos de los acoplamientos se obtiene el problema de maximización de esta sección. La fórmula en una variable que sigue incluye pesos nulos y empates y proporciona los datos racionales para la recursión por bloques.

Sean $a=w_{12}$, $b=w_{13}$ y $c=w_{23}$. La función soporte $h$ del eliptopo de orden tres es

$$
h(a,b,c)=\max_{-1\le t\le1}
\left(\sqrt{a^2+b^2+2abt}+ct\right).
\tag{7.2}
$$

En efecto, fijemos vectores unitarios $v,w$ con $\langle v,w\rangle=t$. El máximo de $a\langle u,v\rangle+b\langle u,w\rangle$ sobre los vectores unitarios $u$ es $\|av+bw\|$. Cuando $av+bw$ es distinto de cero, basta elegir $u$ en su dirección y sentido. Todo $t\in[-1,1]$ puede realizarse en un plano.

Los valores de (7.2) en los extremos son $|a-b|-c$ y $|a+b|+c$. Si $abc<0$ y

$$
t_*=\frac{(ab/c)^2-a^2-b^2}{2ab}\in[-1,1],
$$

hay un tercer candidato,

$$
h_*=-\frac{ab}{2c}-\frac{c(a^2+b^2)}{2ab}.
\tag{7.3}
$$

El mayor de los candidatos admisibles es el máximo buscado. Para comprobarlo, supongamos primero que $ab\ne0$ y pongamos $s=\sqrt{a^2+b^2+2abt}$. Los extremos del intervalo recorrido por $s$ son $|a-b|$ y $|a+b|$. En esta variable la función objetivo es el polinomio cuadrático

$$
s+\frac{c}{2ab}(s^2-a^2-b^2).
$$

Si $c/(2ab)\ge0$, el polinomio es creciente para $s\ge0$. Si $c/(2ab)<0$, al completar el cuadrado se obtiene el maximizador sin restricciones $s_*=-ab/c$. Cuando $s_*$ pertenece al intervalo, la sustitución da (7.3). En los demás casos el máximo se alcanza en un extremo. Si $ab=0$, la raíz cuadrada de (7.2) es constante y bastan los extremos. Esto incluye el caso $a=b=0$.

Para pesos racionales, tanto el valor óptimo como las entradas de una matriz óptima del eliptopo son racionales. Elegido un $t$ que alcance el máximo, sea $s=h-ct$. Si $s>0$, las tres correlaciones son

$$
R_{12}=\frac{a+bt}{s},\qquad
R_{13}=\frac{b+at}{s},\qquad R_{23}=t.
\tag{7.4}
$$

Son los productos internos de la construcción en el plano. Si $s=0$, se puede tomar $u=v$, con lo que se obtienen las correlaciones $(1,t,t)$. En ambos casos $t$ y $s$ son racionales. Por la Proposición 2.2, el vector de coordenadas $(1+R_{ij})/2$ pertenece a la imagen por cuadrados. Por ejemplo, los pesos $(1,1,-1)$ dan $h=3/2$ y $T_B=5/4$. El vector de cuadrados $(3/4,3/4,1/4)$ alcanza este valor.

### 7.2. Optimización en el árbol de bloques

**Teorema 7.1 (optimización exacta en el árbol de bloques).** Sea $G$ un grafo cuyos bloques son libres de triángulos o son triángulos. Para pesos racionales, el valor exacto de $\Phi_G(w)$ y un vector óptimo racional de $\mathcal Q_2(G)$ pueden calcularse en tiempo polinomial en el tamaño del grafo y en la longitud en bits de los pesos.

**Demostración.** Elegimos como raíz de cada componente del bosque de incidencia entre vértices y bloques un vértice del grafo. En cada vértice $v$ guardamos dos valores para los bloques descendientes. El valor $F_v^0$ corresponde al caso en que $v$ está libre y $F_v^1$ al caso en que el bloque padre ya lo ocupa. Para un bloque hijo $B$ de $v$, sean $G_B^0$ y $G_B^1$ los valores óptimos en $B$ y sus descendientes cuando el estado local deja libre u ocupa $v$, respectivamente. A un estado imposible le asignamos $-\infty$. En los vértices, la recursión es

$$
F_v^1=\sum_{B}G_B^0,\qquad
F_v^0=F_v^1+\max\{0,\max_B(G_B^1-G_B^0)\}.
\tag{7.5}
$$

Si $v$ es una hoja, ambos valores son cero. En un bloque cuyo vértice padre es $v$ partimos de $\sum_{u\in B\setminus\{v\}}F_u^0$. Por cada vértice hijo $u$ que ocupe el estado local sumamos $F_u^1-F_u^0$. En un bloque libre de triángulos el estado es un emparejamiento. Basta sumar al peso de cada arista los ajustes de sus dos extremos, con ajuste cero en $v$. Para dejar $v$ libre eliminamos sus aristas incidentes. Para ocuparlo probamos por turno cada arista incidente y calculamos un emparejamiento de peso máximo en el grafo que resulta al retirar sus dos extremos. Ambos cálculos toman tiempo polinomial. En un triángulo bastan el estado vacío, los tres estados de arista y el estado completo. Este último aporta (7.1) más los ajustes de los vértices hijos que ocupa.

Cada $T_B(w)$ exige un número acotado de operaciones y comparaciones racionales en (7.2)–(7.3). Tomemos como denominador común el producto de los denominadores de los pesos iniciales y de los $T_B(w)$. Su longitud en bits es polinomial en la de la entrada. Al multiplicar todos los pesos por ese denominador, los valores de los estados son enteros. Todo valor factible de un subárbol es la suma de un subconjunto de los pesos así escalados. Por tanto, tanto los valores intermedios como los pesos modificados de los emparejamientos tienen longitud polinomial en bits. La recursión resuelve un número polinomial de problemas de emparejamiento de peso máximo con pesos enteros, cada uno en tiempo polinomial, y compara cinco estados en cada triángulo.

Por último, al recorrer las elecciones en sentido inverso se recuperan aristas y triángulos con conjuntos de vértices disjuntos. Asignamos el valor uno a cada arista del emparejamiento, el valor $(1+R_{ij})/2$ a las aristas de los triángulos elegidos, según (7.4) y su caso $s=0$, y cero a las demás. Por la Proposición 2.2 cada vector triangular admite una realización de Gram. La suma directa de estas realizaciones, de las de las aristas elegidas y de bloques identidad en los vértices restantes da una realización en $G$. Así, el vector racional pertenece a $\mathcal Q_2(G)$ y alcanza el valor calculado. La construcción también da una cota polinomial para la longitud en bits de la salida. $\square$

La formulación semidefinida local también permite aproximar el valor con error aditivo en tiempo polinomial mediante el algoritmo de separación de Padberg y Rao para las desigualdades de emparejamiento de Edmonds [8]. En los cactus, el Corolario 6.2 proporciona un programa semidefinido de tamaño lineal. La recursión anterior devuelve el valor exacto para pesos racionales.

En grafos generales, ya es NP-difícil decidir si se alcanza un umbral dado.

**Teorema 7.2 (reducción desde la dimensión de ortogonalidad).** Para todo entero $k\ge1$ y todo grafo simple finito $H$ de $n$ vértices, existe un grafo $G$ con $n+k$ vértices y pesos en $\{0,1\}$ tal que

$$
\Phi_G(w)\le n,\qquad
\Phi_G(w)=n
\quad\Longleftrightarrow\quad
H\text{ admite una representación ortogonal real en }\mathbb R^k.
\tag{7.6}
$$

Aquí los vértices adyacentes de $H$ reciben vectores no nulos y ortogonales. En esta familia, decidir si $\Phi_G(w)=n$ es NP-difícil ya para $k=3$.

**Demostración.** Tomemos el complemento de $H$ sobre sus vértices originales y añadamos $k$ vértices $a_1,\ldots,a_k$, no adyacentes entre sí y adyacentes a todos los vértices originales. En el grafo resultante $G$ asignamos peso uno a las aristas entre un vértice nuevo y uno original, y cero a las restantes. Una realización de Gram factible asigna vectores unitarios $u_i$ a los vértices originales y una familia ortonormal $b_1,\ldots,b_k$ a los nuevos. Por la desigualdad de Bessel, $\sum_j|\langle u_i,b_j\rangle|^2\le1$ para cada $i$. El objetivo es la suma de estas $n$ cantidades. Alcanza $n$ precisamente cuando todos los $u_i$ pertenecen al espacio generado por $b_1,\ldots,b_k$. La condición de soporte sobre los vértices originales exige que $u_i$ y $u_l$ sean ortogonales para cada arista $il$ de $H$.

Recíprocamente, dada una representación ortogonal real en dimensión a lo sumo $k$, normalizamos sus vectores y asignamos a los vértices nuevos una base ortonormal de $\mathbb R^k$. Esta realización alcanza $n$. La compacidad garantiza que todo valor máximo se alcanza. Para $k=3$, el resultado de Peeters [10, Teorema 3.1 y Observación 3.2] da la NP-dificultad sobre los reales. Chawin y Haviv [11, §1.2, Definición 2.1 y Observación 2.2] precisan el alcance sobre cada cuerpo y la convención para vértices adyacentes. $\square$

**Teorema 7.3 (una brecha relativa constante).** Fijemos $0<\eta<5/2924$. Para pesos en $\{0,1\}$ es NP-difícil distinguir $\Phi_G(w)=T$ de $\Phi_G(w)\le(1-\eta)T$, donde $T=|V(G)|-3$ viene dado por la construcción. En particular, se puede tomar $\eta=1/585$.

**Demostración.** Fijemos un racional $0<\delta<1/17$ y elijamos un racional $\delta'$ con $\delta<\delta'<1/17$. Por el Teorema 1.1 de Austrin, O’Donnell, Tan y Wright [15] y la formulación ponderada de su §2.1, es NP-difícil distinguir una instancia que admite una 3-coloración propia de otra en que toda 3-coloración deja al menos una fracción $\delta'$ del peso en aristas monocromáticas. Guruswami y Sinop [14, Observación 2.2] también recogen esta cota. Si la instancia contiene un lazo de peso positivo, la completitud perfecta descarta el caso positivo. En esta rama tomamos $H=K_4$. Toda 3-coloración de $K_4$ deja al menos una de sus seis aristas monocromática, por lo que $H$ satisface la cota requerida $\delta$. En caso contrario, normalizamos los $s$ pesos positivos para que sumen uno y sustituimos cada peso $p_e$ por $\lfloor Kp_e\rfloor$ aristas paralelas, donde $K=\lceil s/(\delta'-\delta)\rceil$. Como $\delta'-\delta<1/17$, se cumple $K>17s$. La multiplicidad total $m$ satisface $K-s<m\le K$ y, en particular, $m>0$. Toda coloración propia sigue siendo propia. En una instancia negativa, toda coloración deja al menos $K\delta'-s\ge K\delta\ge m\delta$ copias monocromáticas. En ambas ramas se descartan los vértices aislados. Sean $m$ el número de aristas de $H$ contadas con multiplicidad y $d_v$ el grado contado con multiplicidad. Estos números están acotados por un polinomio para $\delta,\delta'$ fijos. El grafo de salida $G$ es simple porque las restricciones de ortogonalidad repetidas determinan una misma no arista.

Tomemos una terna ortonormal $A=(a_1,a_2,a_3)$ como referencia para los tres colores. Por cada vértice $v$ de grado $d_v$ creamos $d_v$ copias de un par de ternas ortonormales $B=(b_1,b_2,b_3)$ y $X=(x_1,x_2,x_3)$. En cada copia exigimos $a_i\perp b_i$ y $b_i\perp x_i$ para $i=1,2,3$. En el grafo de restricciones de ortogonalidad se obtienen así dos prismas triangulares con el triángulo $B$ en común. Por cada arista $uv$ de $H$ exigimos que el vector $x_1$ de toda copia de $u$ sea ortogonal al de toda copia de $v$. Asignamos peso uno a las aristas permitidas entre un vértice de la terna de referencia y un vértice de una copia, y cero a las demás aristas. El grafo tiene $3+6\sum_v d_v=3+12m$ vértices y se construye en tiempo polinomial.

![Dos prismas triangulares con un triángulo central común](figures/two-prisms-es.png)

*Figura 2. Restricciones de ortogonalidad en una copia. Cada triángulo es una terna ortonormal. Las aristas que unen vértices correspondientes imponen las restricciones del prisma. Entre copias de vértices adyacentes del grafo de entrada, los dos representantes $x_1$ también deben ser ortogonales.*

Sea $P_A$ la proyección ortogonal sobre el espacio generado por $A$. Cada vector $y$ de una copia aporta $\|P_Ay\|^2$ al objetivo, pues los términos prohibidos ya son cero. Cada uno de los $T=12m$ sumandos es a lo sumo uno. Dada una 3-coloración propia, realizamos cada $x_1$ mediante el vector de referencia de su color. En efecto, podemos tomar para $B$ cualquiera de los dos desplazamientos cíclicos no triviales de $A$ y para $X$ cualquiera de los dos de $B$. Las cuatro combinaciones producen los tres desplazamientos cíclicos de $X$ con respecto a $A$. En cada paso los vectores correspondientes son ortogonales. Se cumplen las restricciones entre las copias de vértices adyacentes y el objetivo alcanza $T$.

Por el Apéndice A, si la pérdida de una copia es a lo sumo $5/43$, existe un único índice de la terna de referencia $j$ con $|\langle x_1,a_j\rangle|^2>1/2$. Se asigna a esa copia el color $j$.

En cada vértice, elegimos una copia con pérdida a lo sumo $5/43$ si existe y conservamos su color. A los demás vértices les asignamos colores independientes y uniformes entre los tres disponibles. Dos vértices adyacentes con copias elegidas reciben colores distintos. En caso contrario, dos representantes ortogonales tendrían ambos producto interno al cuadrado mayor que $1/2$ con el mismo vector unitario, en contra de la desigualdad de Bessel. Cada arista incidente con un vértice de color aleatorio es monocromática con probabilidad $1/3$. En una instancia negativa la esperanza del número de aristas monocromáticas es al menos $\delta m$. Por tanto, al menos $3\delta m$ aristas, contadas con multiplicidad, tienen algún extremo de color aleatorio. La suma de los grados de estos vértices es al menos ese número. Cada copia en uno de ellos pierde más de $5/43$. Al dividir por $T=12m$ se obtiene una pérdida relativa al menos $5\delta/172$. Para cada $\eta<5/2924$ basta elegir un racional $\delta$ con $172\eta/5\le\delta<1/17$. Para la brecha explícita $1/585$ sirve $\delta=172/2925$. $\square$

### 7.3. Tamaño de las formulaciones extendidas exactas

**Proposición 7.4.** Existe una familia de grafos libres de triángulos con $N$ vértices para los cuales la complejidad de extensión lineal de $\mathcal H_2$ es $2^{\Theta(N)}$.

**Demostración.** Sea $n$ par. Orientemos las aristas de $K_n$ y reemplacemos cada vértice $v$ por un camino $p_v-c_v-q_v$. Por cada arco $u\to v$ añadimos la arista $q_up_v$. El grafo resultante $F_n$ tiene $N=3n$ vértices. Las aristas que unen caminos distintos forman un grafo bipartito, con partes $\{q_v\}$ y $\{p_v\}$. Los dos vecinos de un vértice central $c_v$ no son adyacentes. Por tanto, $F_n$ es libre de triángulos.

En un emparejamiento perfecto de $F_n$, el centro de cada camino se empareja con uno de sus extremos. El otro extremo se empareja con un vértice de otro camino. Al proyectar sobre las aristas que unen caminos distintos se obtiene, pues, un emparejamiento perfecto de $K_n$. Recíprocamente, cada emparejamiento perfecto de $K_n$ determina esas aristas de $F_n$ y deja exactamente un extremo libre en cada camino. Al unirlo con su centro se obtiene una única extensión a un emparejamiento perfecto de $F_n$.

Por el Artículo II [2, Teorema 1.1], $\mathcal H_2(F_n)=P_M(F_n)$. Su cara de cardinalidad $N/2$ es el politopo de emparejamientos perfectos de $F_n$. La proyección de esta cara es el politopo de emparejamientos perfectos de $K_n$. Pasar a una cara y proyectarla conserva como cota superior el tamaño de toda formulación extendida. La cota inferior $2^{\Omega(n)}$ de Rothvoß [9, Teorema 1] da, por tanto, $2^{\Omega(N)}$ para $\mathcal H_2(F_n)$. Para la cota superior, la descripción de Edmonds contiene una desigualdad por conjunto impar de vértices, una por vértice y una por arista [2, (1.3)]. A lo sumo hay $2^N+N+\binom N2$ desigualdades, lo que da $2^{O(N)}$. $\square$

## 8. Relación con los presupuestos de completación

El reparto de la diagonal del Lema 5.1 da una identidad para la imagen antes de tomar su envolvente convexa. Para todo $r>0$,

$$
\mathcal Q_r(G)=
\left\{
x:\ x_{ij}=(d_{iB}d_{jB})^{r/2}z_{ij}^{B},\
z^B\in\mathcal Q_r(G[B]),\
d_{iB}\ge0,\ \sum_{B\ni i}d_{iB}=1
\right\},
\tag{8.1}
$$

donde $B$ es el único bloque que contiene la arista $ij$. La inclusión de izquierda a derecha se deduce de (5.3), válida para todo $r>0$. Para la inversa, elijamos una matriz de correlación local $R_B$ que realice cada $z^B$. Multipliquémosla a izquierda y derecha por la matriz diagonal de entradas $\sqrt{d_{iB}}$ y extendamos el resultado por ceros. La suma es una matriz de correlación en $G$ con el soporte y las potencias prescritos.

Los presupuestos de completación se definen en el Artículo I [1, §10]. Una solicitud unitaria prescribe simétricamente una entrada de $[-1,1]$ en cada arista y deja libres las demás entradas. El presupuesto adaptativo $B_{\mathrm{ad}}(G)$ es la menor cota de traza que admite una completación PSD para toda solicitud, con la diagonal elegida después de conocerla. El presupuesto reservado $B_{\mathrm{res}}(G)$ es la menor suma de las entradas de una diagonal no negativa que permite completar toda solicitud. Por [1, Teorema 10.1],

$$
B_{\mathrm{ad}}(G)=2\max_{d,z}
\sum_B\sum_{ij\in E(B)}\sqrt{d_{iB}d_{jB}}\,z_{ij}^B,
\qquad z^B\in\mathcal Q_1(G[B]).
\tag{8.2}
$$

Las restricciones $\sum_{B\ni i}d_{iB}=1$ de (8.1) vinculan los bloques incidentes en $i$.

Sea $\mathcal D(G)$ el conjunto de diagonales no negativas que permiten una completación PSD para toda solicitud unitaria en las aristas de $G$. Entonces $B_{\mathrm{res}}(G)=\min_{d\in\mathcal D(G)}\sum_v d_v$.

**Teorema 8.1 (diagonal compartida en los vértices de corte).** Para todo grafo simple finito,

$$
d\in\mathcal D(G)
\quad\Longleftrightarrow\quad
d|_B\in\mathcal D(G[B])\quad\text{para todo bloque }B.
\tag{8.3}
$$

Por consiguiente, al variar $d^B$ entre las diagonales reservadas factibles en el bloque $B$,

$$
B_{\mathrm{res}}(G)=
\min_{d^B\in\mathcal D(G[B])}
\sum_{v\in V}\max_{B\ni v}d_v^B.
\tag{8.4}
$$

**Demostración.** Para la necesidad en (8.3), extendemos arbitrariamente a todo $G$ una solicitud en un bloque y restringimos a él una completación global. Para la suficiencia, dada una solicitud, elegimos completaciones PSD locales con las restricciones de la diagonal prescrita. En un vértice de corte, los vectores de las dos realizaciones de Gram que se quieren unir tienen la misma norma. Si es positiva, identificamos por una isometría las rectas que generan de modo que los dos vectores coincidan, y tomamos ortogonales entre sí sus complementos ortogonales en las dos realizaciones. Si la norma es cero, se incluyen ambos sistemas de Gram en su suma directa ortogonal y se asigna el vector cero al vértice compartido. La matriz de Gram obtenida conserva las dos completaciones locales, la diagonal común y cada entrada prescrita. Repitiendo el procedimiento a lo largo del árbol de bloques obtenemos una completación global. Las entradas entre bloques que la solicitud deja libres quedan determinadas por la construcción. Esto prueba (8.3). También puede deducirse aplicando el Lema 5.1 a la matriz PSD de prueba con soporte en $G$ de [1, Teorema 10.2] y sumando las desigualdades de los bloques.

Aumentar una coordenada de la diagonal preserva la factibilidad, pues basta sumar una matriz diagonal no negativa a cada completación. Así, el máximo coordenada a coordenada de cualquier familia factible en los bloques es globalmente factible por (8.3). Recíprocamente, las restricciones de una diagonal globalmente factible forman una familia cuyo máximo coincide con esa diagonal. Como en el Artículo I, los mínimos se alcanzan. Esto prueba (8.4). $\square$

En (8.1), la masa diagonal normalizada de un vértice de corte se reparte entre los bloques. En (8.4), una misma entrada de la diagonal reservada sirve a todas las completaciones locales. Por ejemplo, los tres bloques de arista de $P_4$ admiten la diagonal reservada $(1,1)$. Su extensión común tiene traza cuatro.

El mismo argumento de restricción y pegado para la diagonal reservada se aplica cuando dos piezas inducidas se cortan en una clique y no hay aristas entre sus partes exclusivas. Para cada solicitud, las completaciones locales coinciden en toda la matriz de Gram de la clique común. Basta identificar por una isometría el subespacio compartido y tomar mutuamente ortogonales los dos complementos. La Proposición 5.3 muestra el obstáculo para una extensión análoga de la regla de asignación en la imagen por cuadrados.

## 9. Preguntas abiertas

En un bloque biconexo queda por describir la geometría de la envolvente. ¿Qué descripción explícita admite $\mathcal H_2(K_n)$? La obstrucción del diamante sugiere estudiar qué información debe conservarse en un separador de dos vértices para combinar las soluciones en ambos lados.

El criterio de igualdad para grafos bipartitos completos del Artículo II [2, Corolario 6.1 y el párrafo posterior a (6.2)], que también se deduce del Artículo I [1, (11.11)], reformula la conjetura de existencia de Hadamard como la identidad $B_{\mathrm{ad}}(K_{4k,4k})=2(4k)^{3/2}$ para todo entero positivo $k$. La fórmula de la diagonal compartida (8.4) ofrece otra forma de estudiar el cociente $B_{\mathrm{res}}/B_{\mathrm{ad}}$ planteado en el Artículo I.

**Observación (representaciones semidefinidas exactas).** La formalización en Lean que acompaña a [12] demuestra que, para todo $C>0$ y todo $n$ par suficientemente grande, cualquier representación semidefinida afín real exacta del politopo de emparejamientos perfectos de $K_n$ tiene una matriz de orden mayor que $n^C$. Imponer la ecuación de una cara en la sección afín y componer la proyección conserva el orden de la matriz. La Proposición 7.4 traslada esta cota a $\mathcal H_2(F_n)$, y la cara por supresión de aristas del Lema 2.1 la traslada a $\mathcal H_2(K_N)$. En efecto, dado $D>0$, tomemos $C=D+1$. Como $N=3n$, se cumple $n^{D+1}>N^D$ en cuanto $n>3^D$. Por tanto, ambas familias requieren matrices de orden mayor que $N^D$ para todo $n$ par suficientemente grande.

## Apéndice A. Una estimación cuantitativa para los dos prismas

Para una terna ortonormal $E$, sea $P_E$ el proyector ortogonal sobre su espacio generado. Consideremos dos ternas $E,F$ que forman un prisma, con $\langle e_j,f_j\rangle=0$. Sean $r_j=\|(I-P_E)f_j\|^2$ y $C=\sum_j r_j<1/2$. En la columna $j$ de $M=(\langle e_i,f_j\rangle)$, elijamos una entrada de valor absoluto máximo $q_j$. Como la diagonal es nula, $q_j^2\ge(1-r_j)/2$. Dos columnas distintas pueden tener entradas no nulas simultáneamente en una sola fila. Por ortogonalidad de $f_j,f_k$ y por Cauchy–Schwarz aplicado a los residuos, el producto interno de sus proyecciones sobre $E$ tiene valor absoluto a lo sumo $\sqrt{r_jr_k}$. Si sus entradas máximas ocuparan la misma fila, su producto en valor absoluto sería al menos $(1-C)/2>C/2\ge\sqrt{r_jr_k}$. Por tanto, las tres entradas máximas ocupan filas distintas.

La otra entrada fuera de la diagonal en la columna $j$, de valor absoluto $s_j$, está en la fila elegida por una columna distinta $k$. Por tanto, $s_j^2q_k^2\le r_jr_k$. Como $q_k^2\ge(1-r_k)/2>r_j$, se sigue que $s_j^2\le r_k$. En consecuencia, $q_j^2=1-r_j-s_j^2\ge1-C$. Cada recta de $F$ forma con alguna recta de $E$ un ángulo agudo o nulo cuyo seno es a lo sumo $\sqrt C$.

Volvamos a las ternas $A,B,X$. Sean $a=\|(I-P_A)P_B\|_F$, $b=\|(I-P_A)P_X\|_F$, de modo que la pérdida es $L=a^2+b^2$. Los dos proyectores de rango tres satisfacen $\|(I-P_B)P_A\|_F^2=3-\operatorname{tr}(P_AP_B)=a^2$. Al insertar $P_A+(I-P_A)$ y usar que un proyector tiene norma de operador uno, se obtiene

$$
\|(I-P_B)P_X\|_F\le a+b.
$$

Si $L\le5/43$, entonces $a^2\le L$ y $(a+b)^2\le2L<1/2$. Apliquemos la estimación de un prisma primero a $B,X$ para elegir una recta de $B$ correspondiente a $x_1$, y luego a $A,B$ para elegir su recta de referencia. Los senos de los ángulos con la recta intermedia son a lo sumo $a+b$ y $a$, respectivamente.

Sea $h=\sqrt2$. Al desarrollar el cuadrado y usar $2ab\le(14/27)a^2+(27/14)b^2$ y $h<99/70$, se obtiene

$$
a^2+((1+h)a+hb)^2\le\frac{8126}{945}(a^2+b^2)
\le\frac{8126}{8127}<1.
$$

En efecto, los coeficientes de $a^2,b^2$ tras la primera estimación son $4+2h+(14/27)(2+h)$ y $2+(27/14)(2+h)$, ambos a lo sumo $8126/945$. Se sigue que $a+b<(\sqrt{1-a^2}-a)/\sqrt2=\sin(\pi/4-\arcsin a)$. El ángulo entre la recta representante y la de referencia está acotado por la suma de los dos ángulos, luego es estrictamente menor que $\pi/4$. El cuadrado del producto interno supera $1/2$ y la unicidad se sigue de la desigualdad de Bessel. $\square$

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó a desarrollar y comprobar los argumentos, a formalizar los resultados en Lean y a preparar el manuscrito. Claude (Anthropic) colaboró en la auditoría de las demostraciones y en la revisión del texto. El autor sigue siendo responsable de los argumentos, las referencias, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

1. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Artículo I, Preprint 1.0.1, 2026. [DOI](https://doi.org/10.5281/zenodo.24973117).
2. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Artículo II, Preprint 1.0, 2026. [DOI](https://doi.org/10.5281/zenodo.24988172).
3. J. Agler, W. Helton, S. McCullough, and L. Rodman. Positive semidefinite matrices with a given sparsity pattern. *Linear Algebra and its Applications* **107** (1988), 101–149. [DOI](https://doi.org/10.1016/0024-3795(88)90240-6).
4. K. M. A. Chai. Three-by-three correlation matrices: its exact shape and a family of distributions. *Linear Algebra and its Applications* **458** (2014), 589–604. [DOI](https://doi.org/10.1016/j.laa.2014.06.039).
5. M. Laurent and S. Poljak. On the facial structure of the set of correlation matrices. *SIAM Journal on Matrix Analysis and Applications* **17** (1996), 530–547. [DOI](https://doi.org/10.1137/0617031).
6. C.-K. Li and B.-S. Tam. A note on extreme correlation matrices. *SIAM Journal on Matrix Analysis and Applications* **15** (1994), 903–908. [DOI](https://doi.org/10.1137/S0895479892240683).
7. N. N. Vorob'ev. Consistent families of measures and their extensions. *Theory of Probability and Its Applications* **7** (1962), 147–163. [DOI](https://doi.org/10.1137/1107014).
8. M. W. Padberg and M. R. Rao. Odd minimum cut-sets and $b$-matchings. *Mathematics of Operations Research* **7** (1982), 67–80. [DOI](https://doi.org/10.1287/moor.7.1.67).
9. T. Rothvoß. The matching polytope has exponential extension complexity. *Journal of the ACM* **64** (2017), artículo 41. [DOI](https://doi.org/10.1145/3127497).
10. R. Peeters. Orthogonal representations over finite fields and the chromatic number of graphs. *Combinatorica* **16** (1996), 417–431. [DOI](https://doi.org/10.1007/BF01261326).
11. D. Chawin and I. Haviv. Improved NP-hardness of approximation for orthogonality dimension and minrank. *SIAM Journal on Discrete Mathematics* **37**(4) (2023), 2670–2688. [DOI](https://doi.org/10.1137/23M155760X).
12. OpenAI. *Exponential PSD rank of positively shifted matching matrices*. Preprint, 5 de octubre de 2026. [Manuscrito y fuentes](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026). [Teorema en Lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/MatchingPSD/AffineLift.lean).
13. H.-J. Schmidt. Theory of ground states for classical Heisenberg spin systems III. arXiv:1707.06512v2 (2017). [arXiv](https://arxiv.org/abs/1707.06512v2).

14. V. Guruswami and A. K. Sinop. Improved inapproximability results for maximum $k$-colorable subgraph. *Theory of Computing* **9**(11) (2013), 413–435. [DOI](https://doi.org/10.4086/toc.2013.v009a011).

15. P. Austrin, R. O'Donnell, L.-Y. Tan y J. Wright. New NP-hardness results for 3-coloring and 2-to-1 label cover. *ACM Transactions on Computation Theory* **6**(1) (2014), artículo 2, 1–20. [DOI](https://doi.org/10.1145/2537800).
