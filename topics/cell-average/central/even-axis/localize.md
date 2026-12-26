# Localization for even half degrees

Argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. Use the notation of [the determinant formula](matrix.md). No Lean or Rocq claim.

**Proposition.** Consider simultaneous zeros $q=B_e=W_e=0$ with $0<s,r<1$, $0<t\le1$ and either choice $e=t/(2n)$ or $1/(2n)$. Along any sequence with $n=2m\to\infty$ both $A=nu$ and $B=nv$ are bounded above.

**Strategy.** One row of the endpoint kernel has a large coefficient. We retain it and subtract the top wave from each remaining row, choosing the variable in which we take rows according to the larger of the two radii. The subtracted terms combine to give a matrix of the special form in Lemma 2 of the determinant formula. Two scalar tests then exclude any unbounded radius. When $nr$ stays bounded the division by $r$ costs too much. We keep a second, explicit row in that case.

## 1. Wave estimates

All second solutions here have their original real normalization. Write $X_i=\mathbf X(D_{2i})$, $Y_i=\mathbf Y(D_{2i})$, $X_f=\mathbf X(f)$, $Y_g=\mathbf Y(g)$. In particular $X_0=\mathbf X(1)$ and $Y_0=\mathbf Y(1)$. We use subscripts in parentheses for column entries. Put $\lambda=1-e h v^2$, so that $\lambda=1+O(1/n)$.

**Lemma 1.** For $A,B$ bounded below by a fixed positive constant, uniformly for $1\le i\le m$,

$$
\begin{aligned}
|X_i|&\lesssim\sqrt{iu}\min(1,iu),&
|X_i-X_{i-1}|&\lesssim u\sqrt{iu},\\
|\mathbf X(P_{2i})|&\lesssim u^2/\sqrt{iu},&
|X_0|&\lesssim u^2(1+|\log u|).
\end{aligned}
\tag{1}
$$

The estimates hold in the other coordinate. Also

$$
|X_m-X_f/\lambda|\lesssim u^2/\sqrt A,\qquad |X_f|\asymp\sqrt A,\qquad
|Y_g|\asymp\sqrt B\thinspace (tr+dv/n).
\tag{2}
$$

**Proof.** Apply [the Legendre estimates (4)](../axis/interior/corner.md#3-bounds-and-oscillation) to both solutions $P,Z$ at all indices. They give $|P_l|+|Z_l|\lesssim(lu)^{-1/2}$ and

$$
u^2|P_l'|+|1-u^2 Z_l'|\lesssim(lu)^{3/2}
$$

for $lu\le1$, and $u^2(|P_l'|+|Z_l'|)\lesssim\sqrt{lu}$ otherwise. Use (1) of the determinant formula, $1-s\le u^2$ and $C_i/z\lesssim(iu)^2$. The difference estimate uses $D_{2i}-D_{2i-2}=(4i+1)P_{2i}$. The estimate for $X_0$ follows by definition.

In $X_m-\mathbf X(f_0)$ the extra term is $-\delta\mathbf X(P_n)$. We have $|\mathbf X(f_0-f_2)|\lesssim u\sqrt A$ by the same bounds, since $\zeta=O(n)$. This difference enters $X_f/\lambda$ with coefficient $O(1/n)$. For the other estimates, consider at $s$ the two columns

$$
u^2(P_{n+1}',-Z_{n+1}')^{\mathsf T}/\sqrt A,\qquad
\sqrt A(P_{n+1},-Z_{n+1})^{\mathsf T}.
$$

Their determinant is 1 and their norms are bounded. The first determines $X_m/\sqrt A$ up to a vanishing term. At $r$ the corresponding two columns combine with coefficients $tr$ and $dv^2/B$ to give $Y_g/\sqrt B$. Bounded invertibility proves (2).

## 2. Two expansions of the kernel

For $0\le i<m$ write $j=m-i$ and put

$$
p_i=\frac{\delta(z-t)(4j+1)}{(z-C_i)(z-t C_{j-1})},\qquad
p_i'=\frac{\delta(z-t)(4j+1)}{(z-t C_i)(z-C_{j-1})}.
$$

The two orders of the [endpoint reproducer](../axis-even/axis.md#2-computing-the-axis-polynomial) give

$$
\begin{aligned}
Q(x,y)&=D_n(x)+\sum_{i=0}^{m-1}p_i D_{2i}(x)
\left(P_{2j}(y)+\frac{tD_{2j}(y)}{z-t C_j}\right),\\
Q(x,y)&=\rho D_n(y)+\sum_{i=0}^{m-1}p_i' D_{2i}(y)
\left(P_{2j}(x)+\frac{D_{2j}(x)}{z-C_j}\right).
\end{aligned}
\tag{3}
$$

Here $\rho=\delta(z-t)/(d(z-1))$. Both coefficients are $O(1/(i+1))$ by $z-C_i\gtrsim nj$ and $z-C_{j-1}\gtrsim n(i+1)$.

Before using (1), we justify the lower bounds on $A,B$ when the larger radius tends to infinity. If $B\to0$ and $A\to\infty$, then $r\to1$ and $g(r)/z\to1$ by Markov's inequality applied to the two normalized terms, whereas $f(s)/z\to0$ by the Legendre bounds at $s$. This contradicts $g(r)=r f(s)$.

If $A\to0$ and $B\to\infty$, then $D_n(s)/n^2\to1/2$. In the first line of (3) divided by $n^2$ the $i=0$ term vanishes in the limit since $p_0/d$ is bounded and $D_n(r)/n^2\to0$. For $1\le i<m$ the normalized summands are bounded by $K/n$ by $|D_{2i}|\lesssim i^2$, $|P_{2j}|\le1$ and $z-t C_j\gtrsim ni$. They are uniformly $o(1/n)$ on closed subintervals of $0<i/m<1$ by the Legendre bounds at $r$. Thus $Q$ cannot vanish. Passing to subsequences, both radii are bounded below when their maximum tends to infinity.

**Lemma 2.** If $A\ge B$ and $A\to\infty$, and $r$ is bounded below, there is a column $C$ such that

$$
M=X_f Y_0^{\mathsf T}+ C Y_g^{\mathsf T}/r+o(\sqrt A\thinspace v^2),
\qquad C_{(0)}/u^2=p_0/d+o(1).
\tag{4}
$$

If $B\ge A$ and $B\to\infty$, there is a column $J$ such that

$$
M=X_f J^{\mathsf T}+\rho X_0 Y_m^{\mathsf T}+o(\sqrt B\thinspace u^2),
\qquad J_{(0)}/v^2=1+o(1).
\tag{5}
$$

No lower bound on $r$ is required in (5).

**Proof.** In the first line of (3) separate

$$
C=\sum_{i=0}^{m-1}\frac{p_i X_i}{z-t C_j}.
$$

After deleting the $i=0$ term this column has norm at most

$$
K\sum_{i\ge1}\frac{\sqrt{iu}\min(1,iu)}{ni^2}=O(u/n)
$$

by splitting at $1/u$. This proves the estimate on $C_{(0)}$. In the leading term replace $X_m$ by $X_f$ at cost $O(\sqrt A |Y_0|/n)$ by (2), admissible since $|\log v|=O(\log n)$. The remaining row columns in $y$ are

$$
R_i=\mathbf Y(P_{2j})+
\frac{tY_j-Y_g/r}{z-t C_j}.
$$

They have norm at most $K v^2/\sqrt{jv}$. Indeed $|Y_j-Y_m|\lesssim iv\sqrt B$ and $z-t C_j\gtrsim d+ni$. Also $|tY_m-Y_g/r|\lesssim d v^2/\sqrt B$. For this last estimate the determinant formula gives the two terms from $-(d/r)\mathbf Y(P_{n+1})$ plus a second-component correction of $-bd v^2/r$.

In the second line of (3) separate

$$
J=\lambda^{-1}\sum_{i=0}^{m-1}\frac{p_i' Y_i}{z-C_j}.
$$

The coefficient at $i=0$ is $(4m+1)/(\lambda(z-C_{m-1}))=1+O(1/n)$ and the other terms have norm $O(v/n)$. The remaining row columns are

$$
R_i'=\mathbf X(P_{2j})+(X_j-X_f/\lambda)/(z-C_j).
$$

For $i\ge1$ these have norm at most $K u^2/\sqrt{ju}$ by (1) and (2). At $i=0$ use $p'_0=O(\delta)$ to get $|p'_0 R'_0|\lesssim u^2/\sqrt A$.

In (4) division by $\sqrt A\thinspace v^2$ bounds the remaining sum over $1\le i<m$ by a constant times

$$
\frac1{\sqrt B}\sum_{i=1}^{m-1}\frac1{\sqrt{i(m-i)}}.
$$

The sum is bounded by splitting at $m/2$. Its end portions of relative lengths $\eta$ cost $O(\sqrt\eta)$. The term at $i=0$ is $O(|X_0|/\sqrt{AB})=o(1)$ after this normalization. For (5) exchange $A,B$ and $u,v$. This proves both estimates if both radii diverge.

If $B$ stays bounded in (4), the middle interval $\eta m\le i,j\le(1-\eta)m$ requires cancellation. On it the entries of $p_i R_i/v^2$ are $O_\eta(1/n)$ with differences $O_\eta(1/n^2)$. Indeed the rational coefficients have relative differences $O_\eta(1/n)$, and $Y_j$ has differences $O_\eta(1/n)$. For $P_{2j},Z_{2j}$ at $r$ use the transfer of [the localization argument](../axis/interior/corner.md#3-bounds-and-oscillation). The vectors $(p_l,v p_l'/l)$ for either solution stay bounded and a step is a rotation by $\arccos r=O(1/n)$ after rescaling the second entry by $l/(l+1)$. Thus their differences are also $O_\eta(1/n)$.

For either solution at $s$, the partial sums on this middle interval of $(p_{2i+1},u p_{2i+1}'/(2i+1))$ have norm $O_\eta(1/(u\sqrt A))$. Indeed each two-step operation differs from rotation through $2\arccos s$ by $O_\eta(1/n)$, acting on vectors of norm $O_\eta(1/\sqrt A)$. Summing the recurrence telescopes up to this accumulated error. The inverse of the identity minus the rotation has norm $1/(2u)$. Consequently the partial sums of the derivative parts of $X_i/\sqrt A$ are $O_\eta(1/u)$ by summation by parts, and the additive terms $s(1-a C_i)/\sqrt A$ are individually $O(1/\sqrt A)$. A second summation by parts gives $O_\eta(1/A+1/\sqrt A)$ for the normalized middle interval. First let $n$ tend to infinity and then let $\eta$ go to zero. The same proof applies when $A$ stays bounded in (5), with $p_i' R_i'/u^2$ and the coordinates exchanged. This proves the lemma.

## 3. Excluding unbounded radii

Suppose $\max(A,B)\to\infty$. Pass to subsequences throughout. First let $nr\to\infty$. If $A\ge B$ and $r$ is bounded below use (4). Otherwise use (5), which the proof also established for both radii diverging regardless of order. In particular if $r\to0$ and $A>B$, both radii diverge and $A/B\to1$.

Set $L=tr+dv/n$. We have $L\gtrsim r$ because $B$ is bounded below and $d\ge (1-t) C_m$. In (5) replace $\rho Y_m$ by $\rho Y_g/(tr)$. Indeed

$$
|\rho(Y_m-Y_g/(tr))|\lesssim \frac{v^2}{r\sqrt B}
$$

by the calculation in Lemma 2 and bounded $\rho d/t$ from [the other axis proof](vertical.md). In the entries $M_{00},M_{01}$ the cost relative to $\sqrt B u^2$ is $O(v/(nr))=o(1)$. For the other two entries we avoid the factor $1+|\log u|$ in the bound on $U(1)$ by contracting first. The two columns obey

$$
D_n(r)Y'-g(r)V(D_n)=d(1-rg(r)/z)
\tag{6}
$$

by (1) of the determinant formula and the Wronskian. Thus in the first numerator of $\mathcal L$ this difference costs after division by $v^2$ at most $K|U(1)|$, since $|g(r)|\le Kz$ at the common zero. This is negligible:

$$
\frac{|U(1)|}{\sqrt{AB}\thinspace L}
\lesssim\frac{u^{3/2}(1+|\log u|)}{n\sqrt v\thinspace L}\to0.
$$

When $r\to0$ use $v\to1$ and $nr\to\infty$. When $r$ is bounded below use $n\sqrt v\gtrsim\sqrt n$.

In either expansion the resulting errors in $M_{00}$ are $o(\min(\sqrt A v^2,\sqrt B u^2))$ and those in $\mathcal L(M)$ are $o(\sqrt{AB} L)$. Indeed the two multipliers in (2) of the determinant formula cost at most $K\sqrt B L/v^2$ and $Kr\sqrt A/u^2$. For (4) use $(v/u)^{3/2}\le1$, and for (5) use bounded $(u/v)^{3/2}$. Likewise $E=o(\sqrt{AB}\thinspace L)$ by (3) of the determinant formula. For $r\to0$ the $u^2$ term is handled like $U(1)$ above and $r^2/(\sqrt{AB}L)\lesssim r/\sqrt{AB}$.

By Lemma 2 of the determinant formula, the two main terms are $v^2 X=u^2Y/r$ and $X'Y'$ times a common factor, either $1+p_0/d+o(1)$ or $1+\rho/t+o(1)$. Both factors are bounded below. Thus $X=o(\sqrt A)$, $Y=o(\sqrt B L)$ and $X'Y'=o(\sqrt{AB}\thinspace L)$. This contradicts (2).

## 4. Points within order $1/n$ of the horizontal axis

Suppose $nr\to w<\infty$. In (5) we now keep $\rho Y_m$ exactly. Use (6) and $Y=rv^2 X/u^2$ as before. Equations $M_{00}=0$ and $\mathcal L(M)+E=0$ become

$$
\begin{aligned}
0&=X(1+o(1))+\rho u^2 D_n(r)+o(\sqrt B u^2),\\
0&=X'\left[Y'(1+o(1))+\rho r V(D_n)\right]
+\rho d U(1)(1-rg(r)/z)+E+o(\sqrt{AB}L).
\end{aligned}
\tag{7}
$$

If $d\to\infty$, then $\rho\to0$ and $nL\sim d$. The first test gives $X=o(\sqrt A)$ since $|D_n(r)|\lesssim\sqrt n$ here. It also gives $Y=o(r\sqrt B)$ by multiplication by $rv^2/u^2$. In the second test the terms involving $U(1)$ and $E$ are $o(\sqrt{AB}L)$ by the estimates above with $nL\to\infty$. The $\rho r V(D_n)$ term is $o(\sqrt B L)$. This again contradicts (2).

For bounded $d$ take a subsequence with $\rho\to R>0$, $d\to d_0$ and $\delta\to\delta_0=R d_0=(1+R)D$. Here $t\to1$. By the first test of (7),

$$
f(s)/\xi_m=-R\cos w+o(1).
$$

Indeed $D_n(r)/\xi_m\to\cos w$ by (4) of the horizontal proof. Integrating that estimate gives $P_{n+1}(r)/(r\xi_m)\to\sin w/w$, interpreted as 1 at zero. Divide $g(r)=r f(s)$ by $r\xi_m$ to obtain

$$
(1+R)\cos w+d_0\sin w/w=0.
\tag{8}
$$

In particular $w>\pi/2$. The second solutions at this same scale satisfy

$$
\frac{V(D_n)}{\xi_m}=-\frac\pi2\sin w+o(1),\qquad
\frac{nY'}{\xi_m}=\frac\pi2(d_0\cos w-w\sin w)+o(1).
$$

The derivative estimate follows from the horizontal waves and $Z_{n+1}(0)=-1/\xi_m$. Integrating it gives $n Z_{n+1}(r)/\xi_m\to-(\pi/2)\cos w$ by $\xi_m^2/n\to2/\pi$. Hence the bracket multiplying $X'$ in (7), scaled by $n/\xi_m$, tends to

$$
\frac\pi2\bigl(d_0\cos w-(1+R)w\sin w\bigr),
$$

of magnitude $(\pi/2)\sqrt{d_0^2+(1+R)^2 w^2}$ by (8).

Pass to limits $u\to u_0$, $s\to s_0$. If $u_0=0$ then $X=o(\sqrt A)$ by the first test, while $|U(1)|+|E|=o(\sqrt u)$ by their bounds and $u\gtrsim1/n$. This is impossible in (7) since $|X'|\gtrsim\sqrt A$ and $\sqrt{AB}L\asymp\sqrt u$.

Finally suppose $u_0>0$. By (4) of the horizontal argument applied at $s$, $X/(\xi_m\sqrt u)$ differs from $\cos(\lambda_m\arcsin s)$ by $o(1)$ and $X'/(\xi_m\sqrt u)$ differs from $-(\pi/2)\sin(\lambda_m\arcsin s)$ by $o(1)$. Thus the first term of the second test in (7) has limiting magnitude

$$
\frac\pi2 \sqrt{u_0}\sqrt{1-R^2 u_0^3\cos^2 w}
\sqrt{d_0^2+(1+R)^2 w^2}.
$$

The sum of the other terms tends to

$$
u_0^2\left(-\delta_0\thinspace \mathrm{arctanh}(s_0)+\frac83 s_0\right).
$$

Here $e\zeta\to1$, $K\to4$ and $c\to-2/3$ in (3) of the determinant formula. Since $\delta_0\ge D>8/3$ and $\mathrm{arctanh}(s_0)\le s_0/u_0$, this has magnitude at most $\delta_0 u_0 s_0$. For $s_0>0$ the first magnitude is strictly larger, since $1-u_0^3\ge s_0^2$ and $d_0\ge\delta_0$. For $s_0=0$ the first magnitude is positive by (8) and the other is zero. This rules out the last unbounded sequence and proves the proposition.
