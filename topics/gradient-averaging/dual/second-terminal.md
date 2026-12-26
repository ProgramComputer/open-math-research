# Contact at the last query for arbitrary step lengths

Alternative proof of the [terminal lemma](terminal.md) building on the contact argument in [the variation note](variation.md) for issue 693. Assume the notation, strict positivity of all $u_i$, the interpolation equations, balanced multipliers and adjoint identities from that note. In particular the optimum is strictly above the Huber benchmark, a maximizing trajectory has $k\cdot(x_i-x_N)\ge0$ for each earlier index and $k=g_N\ne0$. The positive step lengths need no lower bound.

**Claim.** The final lifted value $u_N$ is minimal among the finite lifted values. Every optimal dual satisfies $\lambda_{\star N}>0$. In particular $v_N=0$ at every maximizer of that schedule.

If $h_i\ge1$ then $y_i=(1-1/h_i)x_i+x_{i+1}/h_i$ belongs to the iterate hull, so

$$
u_i\ge u_N+k\cdot(y_i-y_N)\ge u_N+\Vert k\Vert^2.
$$

For $0<h_i<1$ interpolation gives

$$
u_i-u_{i+1}\ge g_{i+1}\cdot(y_i-y_{i+1})
=\Vert g_{i+1}\Vert^2-(1-h_i)g_{i+1}\cdot g_i\ge0.
$$

The last inequality uses $\Vert g_{i+1}\Vert\ge(1-h_i)\Vert g_i\Vert$ from Lipschitz continuity. Equality requires $g_{i+1}=(1-h_i)g_i$ because no gradient vanishes, so $y_i=y_{i+1}$. Induction proves the minimum assertion. The sites attaining that minimum form a terminal interval $T$. Each $i\in T$ has $y_i=y_N$ and $g_i=c_i k$ with $c_N=1$ and $c_i>1$ before $N$. Hence

$$
v_i=c_i v_N+(c_i-1)u_N>0 \qquad(i\in T,\ i<N).
$$

Suppose $\lambda_{\star N}=0$. No arc from the minimizer enters $T$ by the preceding strictness. Every $i\in T$ therefore satisfies

$$
q_i\cdot g_i=\sum_{j\text{ finite}}\lambda_{ji}(u_i-u_j)\le0.
$$

At $N$ we have $q_N=0$ and $w_N=k$. Descend through the remaining interval. Whenever $w_{i+1}$ is a positive multiple of $k$, the sign above gives $q_i\cdot w_{i+1}\le0$. But $h_i q_i\cdot w_{i+1}=\Vert q_i\Vert^2+q_i\cdot p_i\ge \Vert q_i\Vert^2$, forcing $q_i=0$ and $w_i=(1-h_i)w_{i+1}$, again a positive multiple of $k$. Consequently $q_i\cdot g_i=0$ for every $i\in T$ and any positive incoming arc must start in $T$ as well. This contradicts net inflow one at $T$. By complementary slackness $v_N=0$ on the entire optimal face.

This is an analytic proof with no numerical dependencies. It establishes neither the benchmark implication nor an obstruction.

In fact $T=\lbrace N\rbrace$. Choose an optimal dual without terminal outflow, as in the preceding endpoint variation argument. If $T'=T\setminus\lbrace N\rbrace$ were nonempty, no arc from the minimizer or from $N$ would enter $T'$. The same backwards induction starting with $w_N=k$ forces $q_i=0$ for every site of $T'$ and precludes any positive incoming arc from earlier sites outside $T'$. Net flow on $T'$ is zero, so there are no outgoing arcs either. Internal flow balance then gives $\sum_{i\in T'}p_i=0$. But each such $p_i=h_i w_{i+1}$ is a strictly positive multiple of $k$. This contradiction proves strictness.
