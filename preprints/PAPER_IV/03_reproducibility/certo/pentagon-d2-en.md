### D.2. Full retention on the pentagon

Let $z$ be the cyclic vector of squared edge correlations of a matrix in $\mathcal R(C_5)$. Adjacent coordinates have sum at most one by Bessel's inequality. Also $z(E)\le2$, since the quadratic image lies in the matching polytope [2]. The compatibility graph is itself a pentagon. Thus the all-half test holds, and it remains to prove (D.2).

For $|S|\le1$, the result is immediate. For two meeting edges use the adjacent-sum bound. For two disjoint edges use

$$
1-u-v+2uv=(1-u)(1-v)+uv\ge0
\qquad(0\le u,v\le1).
\tag{D.3}
$$

Three consecutive edges, with squared correlations $a,b,c$, form an induced four-vertex path. Its principal determinant gives $1-a-b-c+ac\ge0$, which implies (D.2). Any other set of three edges consists of an adjacent pair and an edge disjoint from both; apply (D.3) to the pair's sum and the third coordinate.

For four successive edges $a,b,c,d$, put $x=1-b-c\ge0$. The two principal four-vertex path determinants give nonnegative slacks

$$
u=x-a(1-c),\qquad v=x-d(1-b).
$$

Writing $F=F_z(S)=x-a(1-2c)-d(1-2b)+2ad$, direct expansion gives

$$
xF=uv+acv+bdu+ad(1-3bc).
\tag{D.4}
$$

Every term is nonnegative, because

$$
1-3bc=\tfrac14+\tfrac34(b-c)^2
+\tfrac34(1-b-c)(1+b+c)\ge\tfrac14.
$$

If $x>0$, this proves $F\ge0$. If $x=0$ and $b,c<1$, the slack constraints force $a=d=0$, giving $F=0$. The two remaining endpoints are $b=1,c=0$, which forces $a=0$ and gives $F=d$, and $c=1,b=0$, which forces $d=0$ and gives $F=a$. Thus the four-edge test holds on the whole closed domain.

For all five edges, let $s$ be the largest adjacent sum. If $s\ge1/2$, label an adjacent pair attaining it as $b,c$. The four-edge expression above is nonnegative, and adding the remaining coordinate $e$ changes it by $e(2s-1)\ge0$. If $s\le1/2$, put $m=\sum_i z_i$, with indices read cyclically. A second identity gives the full-support test directly:

$$
\begin{aligned}
F_z(E(C_5))={}&(m-1)^2+\sum_i z_i^2\\
&+\sum_i(z_i+z_{i+1})
\bigl(\tfrac12-z_i-z_{i+1}\bigr)\ge0.
\end{aligned}
\tag{D.5}
$$

The last factors are nonnegative in this case. All dual tests therefore hold. Theorem 5.2 gives full quadratic retention, and independent thinning gives full retention for every $r\ge2$. Since retention factors are at most one, $\kappa_r(C_5)=1$.

The distinction from the convexified image is essential. On three successive edges take coordinates $(1/4,3/4,1/4)$ and set the other two coordinates to zero. This vector is the convex combination, with coefficients $1/4$ and $3/4$, of the matching on the two outer edges and the singleton middle edge. Thus it belongs to $\mathcal H_2(C_5)=P_M(C_5)$. Its only positive pair coordinate would have to be at least $1/4$, whereas its cap in (5.2) is $2(1/4)^2=1/8$. It is not Poisson-admissible.
