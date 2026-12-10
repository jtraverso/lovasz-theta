### C.3. Un certificado de suma de cuadrados y una configuración que lo alcanza

Para los pesos de la Proposición 8.1,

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
\boxed{\ D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.\ }
\tag{C.7}
$$

Para verificarla, se expanden ambos lados y se usa $B^2=pq(1-p)(1-q)$, $2y^2=17-12\sqrt2$ y $8y=12\sqrt2-16$. Para $D>0$, todos los términos del lado derecho son no negativos, por lo que $S(t,p,q)\le V$. Si $D=0$, la no negatividad de $p,q$ fuerza $p=q=0$ y $S=3$. Como $\sqrt2<17/12$, se tiene $V>3$. Así, todas las ramas de (C.4) están acotadas por $V$, incluido el caso degenerado.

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
\tag{C.10}
$$

Aquí $0<t,y<1$. Los vectores tienen normas unitarias y sus productos interiores en $13,24,35,45$ se anulan. Sus correlaciones al cuadrado relevantes son

$$
\begin{aligned}
R_{12}^2&=12-8\sqrt2,\\
R_{14}^2=R_{23}^2&=10-7\sqrt2,\\
R_{15}^2=R_{25}^2&=3-\tfrac32\sqrt2.
\end{aligned}
\tag{C.11}
$$

Así, el objetivo vale

$$
-(12-8\sqrt2)+2(10-7\sqrt2)
+4\left(3-\tfrac32\sqrt2\right)
=20-12\sqrt2.
$$

La matriz de Gram de (C.10) pertenece a $\mathcal R(\mathrm{house})$, por lo que se alcanza la cota superior. De manera equivalente, los tres términos de (C.7) se anulan en $p=q=y$ y $t=\sqrt2-1$, pues $(2+y)t=1-y$. El valor es irracional porque $\sqrt2$ es irracional. Esto demuestra la Proposición 8.1. $\square$
