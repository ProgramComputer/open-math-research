# The sharp primal residual of ADMM with two relative curvatures

## Statement

Consider minimizing $f(\xi)+g(\zeta)$ subject to $A\xi+B\zeta=b_0$ in real inner product spaces. The maps are linear. On their convex effective domains the objectives are real and

$$
f(\xi)-\tfrac{c_1}{2}\Vert A\xi\Vert^2,\qquad g(\zeta)-\tfrac{c_2}{2}\Vert B\zeta\Vert^2
$$

are convex, with $c_1,c_2\gt0$. Fix a feasible pair $(\xi_\star,\zeta_\star)$ minimizing the ordinary Lagrangian at $\lambda_\star$, as follows from primal and dual attainment with zero gap. Start from arbitrary $\lambda_0,\zeta_0$. At iteration $i$ minimize, in order, over the respective effective domains

$$
\begin{gathered} \xi_i \in\mathrm{argmin}_{\xi}\quad f(\xi)+\langle\lambda_{i-1},A\xi\rangle +\tfrac t2\Vert A\xi+B\zeta_{i-1}-b_0\Vert^2,\\\\ \zeta_i \in\mathrm{argmin}_{\zeta}\quad g(\zeta)+\langle\lambda_{i-1},B\zeta\rangle +\tfrac t2\Vert A\xi_i+B\zeta-b_0\Vert^2,\\\\ \lambda_i=\lambda_{i-1}+t(A\xi_i+B\zeta_i-b_0). \end{gathered}
$$

Assume these minima are attained. In particular the first update uses only the image of the starting point in the second block.

**Theorem.** If $0\lt t\le c_1$ and $n\ge4$, then

$$
\Vert A\xi_n+B\zeta_n-b_0\Vert \le \frac{\sqrt{\Vert \lambda_0-\lambda_\star\Vert^2+t^2\Vert B(\zeta_0-\zeta_\star)\Vert^2}} {nt+c_1c_2/(c_1+c_2)}.
$$

This proves the second conjecture after Example 3 of Zamani, Abbaszadehpeivasti and de Klerk (Mathematical Programming 208, 2024, p. 261). We use the weighted interpolation method of their Lemma 2 and Theorem 4, equations (22) through (25). The key is to retain enough of the variation of the first block to control a correction involving the initial and final iterates. This allows the same curvature estimate to act on the accumulated and final images.

## Normalization and support

Put $a=c_1/t\ge1$, $b=c_2/t\gt0$ and write

$$
\begin{gathered} x_i=A(\xi_i-\xi_\star),\quad z_i=B(\zeta_i-\zeta_\star),\quad u_i=(\lambda_\star-\lambda_i)/t,\\\\ r_i=x_i+z_i,\quad d_i=z_i-z_{i-1},\quad p_i=u_i+d_i. \end{gathered}
$$

Thus $u_{i-1}=u_i+r_i$. Let $F_i=(f(\xi_i)-f(\xi_\star)+\langle\lambda_\star,x_i\rangle)/t$ and define $G_i$ analogously with the second block. At the reference pair all four of $x_\star,z_\star,F_\star,G_\star$ vanish. For $1\le i\le n$ and $j$ an iterate from 1 through $n$ or the reference pair, the following quantities are nonnegative, where a dot denotes the real inner product.

$$
\begin{gathered} B_i=(2F_i-a\Vert x_i\Vert^2)+(2G_i-b\Vert z_i\Vert^2),\\\\ L^f_{ij}=2(F_j-F_i)-2p_i\cdot(x_j-x_i)-a\Vert x_j-x_i\Vert^2,\\\\ L^g_{ij}=2(G_j-G_i)-2u_i\cdot(z_j-z_i)-b\Vert z_j-z_i\Vert^2. \end{gathered}
$$

Indeed, compare the first minimizer to its convex combination with $\xi_j$ of weight $\theta\in(0,1)$ on the latter. Use relative convexity for the objective and expand the penalty. Dividing the resulting upper bound on the nonnegative objective change by $t\theta/2$ gives

$$
0\le L^f_{ij}+\theta(a+1)\Vert x_j-x_i\Vert^2,
$$

since $u_{i-1}-x_i-z_{i-1}=p_i$. Let $\theta$ decrease to zero. The second block uses $u_{i-1}-r_i=u_i$. The same argument at the reference pair for the unaugmented Lagrangian gives each term of $B_i$ nonnegative.

## A telescoping estimate

Fix a vector $Y$. Set $w_k=2k^2-3k-1$, $v_k=x_{k+1}-x_k$ and

$$
\begin{gathered} H_i=(a-1)\Vert x_i\Vert^2+b\Vert z_i\Vert^2+2Y\cdot x_i,\\\\ P_k=\Vert u_k+kr_k\Vert^2+2(Y-x_k)\cdot(u_k+kr_k-(k-1)d_k)\\\\ \quad +(k-1)^2\Vert d_k\Vert^2-2((k-1)F_k+kG_k)-k\Vert Y\Vert^2. \end{gathered}
$$

For $1\le k\lt n$, substitution of $u_k=u_{k+1}+r_{k+1}$ and expansion of squares gives the identity

$$
\begin{gathered} P_k-P_{k+1} =B_{k+1}+(k^2-1)L^f_{k,k+1}+(k^2-k)L^f_{k+1,k}\\\\ \quad +(k^2+k)L^g_{k,k+1}+k^2 L^g_{k+1,k}+H_{k+1}\\\\ \quad +w_k\Vert v_k\Vert^2+(a-1)(2k^2-k-1)\Vert v_k\Vert^2\\\\ \quad +b(2k^2+k)\Vert d_{k+1}\Vert^2\\\\ \quad +\Vert (k-1)d_k+(k+1)x_{k+1}-kx_k-Y\Vert^2 . \end{gathered}
$$

At the start,

$$
\Vert u_0\Vert^2=P_1+2u_0\cdot(x_1-Y)-2F_1+H_1+B_1+\Vert x_1-Y\Vert^2.
$$

Since $w_1=-2$, combine the initial square and the last square at $k=1$ using

$$
\Vert x_1-Y\Vert^2-2\Vert v_1\Vert^2+\Vert 2x_2-x_1-Y\Vert^2=2\Vert x_2-Y\Vert^2.
$$

Now take $Y=X=x_n$ and write

$$
\begin{gathered} Z=z_n,\quad R=X+Z,\quad U=x_1-X,\quad u=u_n,\quad z=z_0,\quad d=d_n,\\\\ E=\sum_{i=1}^n x_i,\quad J=\sum_{i=1}^n z_i,\quad T=E+J=u_0-u,\\\\ M=2\Vert x_2-X\Vert^2+\sum_{k=2}^{n-1}w_k\Vert v_k\Vert^2. \end{gathered}
$$

Sum the identity, keeping $M$ and all $H_i$ and dropping the remaining nonnegative terms. Bound each sum of squared norms by the squared norm of the sum divided by $n$, from below. Thus

$$
\begin{gathered} \Vert u_0\Vert^2\ge P_n+2u_0\cdot U-2F_1+ \tfrac{a-1}{n}\Vert E\Vert^2+\tfrac b n\Vert J\Vert^2+2X\cdot E+M . \end{gathered}
$$

The accumulated deviation $P=E-nX-U$ satisfies

$$
P=x_2-X-\sum_{k=3}^{n-1}(k-2)v_k,\qquad 2\Vert P\Vert^2\le(n-2)M .
$$

This follows by Cauchy on $n-2$ terms since $w_2=1$ and $w_k\ge2(k-2)^2$ for $k\ge3$.

## Recovering the harmonic correction

Let $\Delta=\Vert u+T\Vert^2+\Vert z\Vert^2$. Add $\Vert z\Vert^2$ to both sides of the estimate for $\Vert u_0\Vert^2$ and subtract $L^f_{1n}+n(L^f_{n\star}+L^g_{n\star})$ from the lower bound. This cancels the objective values. Using $p_1=u+T-x_1-z$ and $p_n=u+d$ gives

$$
\begin{gathered} \Delta\ge {}\Vert u\Vert^2+n^2\Vert R\Vert^2+\Vert z+U\Vert^2+2\Vert X+U\Vert^2\\\\ +2X\cdot(E-X-U)+M+(n-1)^2\Vert d\Vert^2-2n d\cdot X\\\\ +(a-1)(\Vert E\Vert^2/n+n\Vert X\Vert^2+\Vert U\Vert^2)+b\Vert J\Vert^2/n+nb\Vert Z\Vert^2. \end{gathered}
$$

The sum of both support inequalities between steps 1 and $n$ in the first block gives $U\cdot(aU+X+U+d+z-T)\le0$. For steps $n-1,n$ in the second block it gives $d\cdot R\le-b\Vert d\Vert^2$. Define

$$
s=\frac{b}{a+b},\quad C=as,\quad h=\frac{s}{n-s},\quad q=\frac Cn,\quad K=\frac{q}{1+q}.
$$

We have $0\lt h\le1/3$, $nh=s(1+h)$ and $q(1+h)=ah$. Add the following nonpositive expression to the lower bound on $\Delta$.

$$
2hU\cdot(aU+X+U+d+z-T)+2ns d\cdot R .
$$

To simplify the result, use two square completions. First, for any $V,W,D$,

$$
a\Vert V\Vert^2+b\Vert W\Vert^2+2D\cdot V+\Vert D\Vert^2 \ge C\Vert V+W\Vert^2+2s D\cdot(V+W).
$$

The difference is $\Vert D+L\Vert^2+(a+b-1)\Vert L\Vert^2$ with $L=V-s(V+W)$. Use this inequality with $(E,J,(1+h)U)$ divided by $n$, and with $(X,Z,-d)$ multiplied by $n$. Second,

$$
\begin{gathered} \Vert u\Vert^2+\Vert z+U\Vert^2+q\Vert T\Vert^2+2hU\cdot z\\\\ \quad +((a+2)h+(a+1)h^2)\Vert U\Vert^2 \ge K\Delta . \end{gathered}
$$

Here the difference times $1+q$ equals $\Vert u-qT\Vert^2+\Vert z+(1+q)(1+h)U\Vert^2$.

Subtract the three nonnegative differences from the corrected lower bound, with the specified weights. Collecting terms using $P=E-nX-U$ gives

$$
\begin{gathered} \Delta\ge n(n+C)\Vert R\Vert^2+K\Delta + S,\\\\ S=(a+1+ah-(a+1)h^2)\Vert U\Vert^2+2hU\cdot d\\\\ \quad +M-\Vert P+(2+h)U\Vert^2/n+((n-1)^2-n)\Vert d\Vert^2. \end{gathered}
$$

Indeed the cross terms in $T$ from the first application cancel $-2hU\cdot T$, and the second application cancels $2ns d\cdot R$. To bound $S$, use $2hU\cdot d\ge-h^2\Vert U\Vert^2-\Vert d\Vert^2$. The coefficient of $\Vert d\Vert^2$ stays nonnegative and that of $\Vert U\Vert^2$ is at least $2+h-3h^2\ge2$. Finally, $(2+h)^2\le6\le n+2$, so weighted Cauchy gives

$$
\begin{gathered} \Vert P+(2+h)U\Vert^2 \le (n-2+(2+h)^2)(\Vert P\Vert^2/(n-2)+\Vert U\Vert^2)\\\\ \le n(M+2\Vert U\Vert^2). \end{gathered}
$$

Consequently $S\ge0$. Since $1-K=n/(n+C)$, we obtain $(n+C)^2\Vert R\Vert^2\le\Delta$. Taking square roots and restoring $t$ proves the theorem.

## Equality

Here is a scalar example for every allowed choice of parameters. Write $C_0=c_1c_2/(c_1+c_2)$, choose $r\gt0$, and take

$$
X_0=C_0r/c_1,\quad Z_0=C_0r/c_2,\quad H=2ntr,\quad A=B=1,\quad b_0=0 .
$$

Use $f(v)=c_1v^2/2+H\max(0,v-X_0)$ and $g(v)=c_2v^2/2+H\max(0,v-Z_0)$. Zero gives the reference pair and multiplier. Start with $\zeta_0=0$ and $\lambda_0=-(nt+C_0)r$. Then $\xi_i=X_0$, $\zeta_i=Z_0$ and $\lambda_i=\lambda_0+itr$ for $1\le i\le n$. Indeed $X_0+Z_0=r$ and the required subgradients $-\lambda_i+t(Z_0-\zeta_{i-1})$ and $-\lambda_i$ belong to the respective kink intervals, both $[C_0r,C_0r+H]$. These conditions certify the two convex minimizations inductively. Both sides of the bound equal $r$.
