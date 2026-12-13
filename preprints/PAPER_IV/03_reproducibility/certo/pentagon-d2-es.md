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

Los últimos factores son no negativos en este caso. Por tanto, se satisfacen todas las pruebas duales. El Teorema 5.2 da retención cuadrática completa, y la retención independiente da retención completa para todo $r\ge2$. Como los factores de retención son a lo sumo uno, $\kappa_r(C_5)=1$.

La distinción respecto de la imagen convexificada es esencial. En tres aristas sucesivas, se toman coordenadas $(1/4,3/4,1/4)$ y se fijan las otras dos en cero. Este vector es la combinación convexa, con coeficientes $1/4$ y $3/4$, del matching sobre las dos aristas exteriores y del matching de una sola arista central. Así, pertenece a $\mathcal H_2(C_5)=P_M(C_5)$. Su única coordenada de par positiva tendría que ser al menos $1/4$, pero su capacidad en (5.2) es $2(1/4)^2=1/8$. No es Poisson-admisible.
