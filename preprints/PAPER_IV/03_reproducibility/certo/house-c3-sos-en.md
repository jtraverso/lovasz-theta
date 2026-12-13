### C.3. One sum-of-squares certificate and an attaining configuration

For the weights in Proposition 8.1,

$$
(a,b,c,d,\alpha,\beta)=(1,1,-1,0,2,2),
$$

the square branch in (C.4) equals $2$. The triangle branch equals $3$: if $h=|\langle u_1,u_2\rangle|$, maximizing the roof vector gives $2(1+h)-h^2=3-(1-h)^2\le3$, with equality at $h=1$.

The remaining branch is

$$
S(t,p,q)=3-pq-(p+q+pq)t^2
+2t\sqrt{pq(1-p)(1-q)}.
\tag{C.6}
$$

Set $y=(3\sqrt2-4)/2$, $V=20-12\sqrt2$, $D=p+q+pq$, and $B=\sqrt{pq(1-p)(1-q)}$. A single identity gives the global bound:

$$
\boxed{\ D\bigl(V-S(t,p,q)\bigr)
=(Dt-B)^2+2q(p-y)^2+2p(q-y)^2.\ }
\tag{C.7}
$$

To verify it, expand both sides and use $B^2=pq(1-p)(1-q)$, $2y^2=17-12\sqrt2$, and $8y=12\sqrt2-16$. For $D>0$, every term on the right is nonnegative, so $S(t,p,q)\le V$. If $D=0$, nonnegativity of $p,q$ forces $p=q=0$ and $S=3$. Since $\sqrt2<17/12$, one has $V>3$. Thus every branch of (C.4) is at most $V$, including the degenerate case.

To attain the bound, set $t=\sqrt2-1$ and use the following unit vectors in $\mathbb R^3$:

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

Here $0<t,y<1$. The vectors have unit norms, and their inner products on $13,24,35,45$ vanish. Their relevant squared correlations are

$$
\begin{aligned}
R_{12}^2&=12-8\sqrt2,\\
R_{14}^2=R_{23}^2&=10-7\sqrt2,\\
R_{15}^2=R_{25}^2&=3-\tfrac32\sqrt2.
\end{aligned}
\tag{C.11}
$$

Thus the objective equals

$$
-(12-8\sqrt2)+2(10-7\sqrt2)
+4\left(3-\tfrac32\sqrt2\right)
=20-12\sqrt2.
$$

The Gram matrix of (C.10) belongs to $\mathcal R(\mathrm{house})$, so the upper bound is attained. Equivalently, the three terms in (C.7) vanish at $p=q=y$ and $t=\sqrt2-1$, since $(2+y)t=1-y$. The value is irrational because $\sqrt2$ is irrational. This proves Proposition 8.1. $\square$
