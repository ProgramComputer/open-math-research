# A sharper explicit even localization

Supporting argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/review.md) passed for the range below. No Lean or Rocq verification.

**Proposition.** In the [even projection](../projection.md) take $n=2m$, $N=n+1$, $1/4\le t\le1$, $0<s,r<1$ and the [effective bend](../../effective-even/horizontal.md). At a simultaneous zero $Q=G=W_e=0$, write $u=\sqrt{1-s^2}$ and $v=\sqrt{1-r^2}$. Then

$$
\begin{cases}
\max(Nu,Nv)<512 & r>1/2,\\
Nv<8192 & r\le1/2 .
\end{cases}
$$

In particular for all $N\ge9460$ both radii are below 512. The [separately reviewed](review/small-review.md) [small-weight argument](small.md) extends both conclusions to $0<t<1/4$. It also excludes radii at most one for $N\ge513$, $r>1/2$ at every weight. Consequently for $N\ge9460$ both radii lie strictly between 1 and 512 throughout the path. Control of this bounded region is open.

Use the identity $0=B_0+S_1+S_2$ and order convention of the projection. [Telescoping the row derivative](mixed.md) greatly reduces the mixed costs. We compare them with the leading term after dividing by $\delta$, which itself depends on how much the second leading term contributes. When the column radius is tiny, we combine two coefficients of $P_N(s)$ before taking absolute values. The [horizontal band](horizontal.md) needs a different argument.

## 1. Scalar estimates

Assume $R\ge512$. Then $N\ge513$ and $m\ge256$. We have $0<\delta<6$ by [Lemma 2 of the horizontal-axis estimate](../../effective-even/horizontal.md#1-coefficients), and

$$
(1+\rho)/\delta>.339,\qquad
(1+\rho)/\delta>.3565\quad(N\ge8193).
\tag{1}
$$

Indeed the two end terms in the [secular equation](../../even-axis/horizontal.md#1-the-two-competing-oscillations) are at most $1/d$ and $1/\delta$. The interior bound in the cited Lemma 2 holds for $C_m<z\le C_m+6$, since the denominators use $C_m$ and the numerator at most $C_m+6$. Use $\delta/d\le\rho$ and subtract the interior upper bound from one. This gives

$$
\frac{1+\rho}{\delta}\ge\frac23-\frac49\log2-
\left(\frac34+\frac1{4m}\right)\frac{1+\log m}{m}.
$$

Evaluate at $m=256,4096$ using $\log2<.694$ and $\log m<5.546,8.318$ respectively. Thus $N\ge8193$ gives $\delta<5.62$.

Write $l=\rho d/\delta=(z-t)/(z-1)$ and $A=(1-a)e\zeta K E_1/\delta$. Then

$$
1\le l\le1+2/N^2,\quad e\zeta K/\delta\le1.501,\quad e\le.189\delta/N,\quad
1-2\delta/N\le X\le1+2.14\delta/N\le1.026,\qquad |M_f|\le3.26\delta .
\tag{2}
$$

Use $a,b\le2/N^2$ and the explicit bend with $K\ge4$, $\zeta\ge 2N-1$. Then $0<\lambda\le1$, $|1-hv^2|\le1.5$ and

$$
X=\lambda X_0+
\frac{e(1-hv^2)\zeta u^2}{N}\frac{2n-1}{n-1}
\left(\frac{2n+1}n s^2-1\right).
$$

The product of the last two factors is bounded by $2.01$. This proves (2) using $X_0=1+\delta u^2/N$. Also

$$
A=(1+a)\left(-1+\frac{5(1-3b)r^2}{2(1-6b)}\right).
$$

## 2. Leading terms above the horizontal band

For $r>1/2$ put $U=\rho Xtr^2/L^2$. Then

$$
(1+U)/\delta>.339-3/N.
\tag{3}
$$

If $t<.9$ then $\rho\le l\delta/(.1 C_m)<\delta/N$. Otherwise with $x=dv/(trN)$ the loss from $1/(1+x^2)$ is at most $x/2$ and $\rho x/2\le\delta/N$ since $v/r<\sqrt3$. Use (1), (2) and $tr^2/L^2=1/(t(1+x^2))$.

By [transfer (5)](../transfer.md) and (2) of [the mixed estimates](mixed.md#1-transfer-and-derivative-estimates),

$$
|u^2 Z_N(s)|\le1.254/\sqrt N,\quad
|u^2 Z_N(s)-asp-Aspu^2|\le2.5/\sqrt N,\quad
|J(1)|\le1.83(r/L)/\sqrt{Nv}.
\tag{4}
$$

The shifted $Z_N(s)$ is $Z_N^{\mathrm{real}}(s)-\mathrm{arctanh}(s)p$, $p=P_N(s)$. Apply Cauchy–Schwarz with $\mathrm{arctanh}(s)\le s/u$. For the second inequality use $|A|\le2$ and $\sqrt{u^3+36us^2/\pi^2}\le6/\pi$. The last bound uses transfer at degree one.

**Second order.** Here $R=Nv$, and $|\beta|\le1.61/\sqrt R$ by $|\beta|L\le .8\tau(R)/\sqrt R$ and $r/L\le\sqrt{1+4/R^2}$. By the [leading term identity](../heads.md#1-estimates-for-the-second-order),

$$
c_0(X f_0(s)-F X_0)=sp e(1-hv^2)\zeta K u^2.
\tag{5}
$$

Thus (3) and (4) give

$$
B_0/\delta>.339-3/N-(4.04+.51+3.33)/R>.317.
$$

Here $1-c_0=\delta/\zeta$, $X_0\ge1$, and $|p|u^2\le.8/\sqrt N$.

**First order.** Now $R=Nu$ and $S=Nv\le R$. Write $T=d+(2N-1)t\ge2N-1$ and $D=(2N-1)v^2(t+d/N)/T\le2v^2$. The [last-column identity](../heads.md#4-above-the-horizontal-band) and $H(1)=sp-u^2 Z_N(s)$ give

$$
\frac{B_0-1-U}{\delta}=l\beta D u^2 Z_N(s)
+sp\left(l\beta(1-D-a-Au^2)-\frac{M_f}{\delta}J(1)\right)
-\frac{l X}T J(D_{n-2}).
\tag{6}
$$

This grouping preserves cancellation when $v$ tends to zero.

For $v>1/2$ we have $S\ge R/2$. Here $|l\beta|\le1.62/\sqrt S$, $|J(1)|\le1.84/\sqrt S$ and $lX|J(D_{n-2})|/T\le.53/N$ by contraction. Also $|M_f|/\delta\le2.32$ and $|1-D-a-Au^2|\le1.39$. Indeed $-.376\le A\le1.501-2.5v^2$ by the scalar identity and $v^2\le.75$. When $A\ge0$, $D+A u^2\le1.501$. Thus by $|p|\le.8/\sqrt R$ the total cost in (6) is at most

$$
\frac{1.62\cdot 2\cdot1.254+.53}{R}
+\frac{.8(1.62\cdot1.39+2.32\cdot1.84)}{\sqrt{RS}}.
$$

Together with (3) this gives $B_0/\delta>.309$.

For $v\le1/2$, $S\ge16$, we have $0\le A\le1.501-2.5v^2$, $|1-D-a-Au^2|\le1$ and $|M_f|\le\delta$. The last follows from $\lambda\ge1-.189\cdot6\cdot 2.5/N$ and $0\le1-hv^2\le1$. Use $r\ge\sqrt3/2$, $r/L\le\sqrt{1+4/S^2}$ to get $|l\beta|\le.97/\sqrt S$ and $|J(1)|\le1.85/\sqrt S$. The cost is at most

$$
\frac{.97\cdot 2\cdot1.254+.53}{R}
+\frac{.8(.97+1.85)}{\sqrt{RS}} .
$$

Hence $B_0/\delta>.302$.

For $S<16$ use $v<1/32$, $1/L<4.01$. The terminal solution at degree one gives $J(1)=r^2\beta-rv^2\gamma$. Since $l(1-a)=1-b$, the coefficient difference satisfies

$$
\left|l(1-D-a-Au^2)-r^2 M_f/\delta\right|\le 6v^2+6/N^2.
$$

Indeed the constant part costs at most $b+l D+v^2+ehv^2$. The part multiplied by $e\zeta K u^2/\delta$ costs at most $b+(1+h/3)v^2$ before multiplication, from $(1-b)E_1=1-b-2hv^2/3$.

For the shifted solution in $\gamma$, transfer (5) and the energy derivative estimate in the proof of (3) of the mixed bounds give

$$
v^2|\gamma|\le 4.01\left(v+\frac{1.254}{N^2}(2S^{3/2}+\sqrt S)\right)<.13 .
$$

The shift costs $v^2\mathrm{arctanh}(r)|(P_N,vP_N'/N)|\le v$. For the real second solution its value is bounded by $1.254/\sqrt S$, and its scaled derivative by this same factor times $1+1/S$, since $\sqrt{1+1/N+1/(2S^2)}\le1+1/S$. Apply Cauchy–Schwarz in the definition of $\gamma$. Using $|l\beta|<4.02$ in (6) the total cost is at most

$$
\frac{4.02\cdot2v^2\cdot1.254}{\sqrt N}
+\frac{.8}{\sqrt R}\left(4.01(6v^2+6/N^2)+.13\right)+\frac{2.1}N<.011.
$$

Again $B_0/\delta>.30$. These estimates prove the first case of the proposition by [Lemma 1](mixed.md) and $0=B_0+S_1+S_2$. The [horizontal argument](horizontal.md) proves the other case. Finally if $N\ge9460$ then $r\le1/2$ would imply $Nv\ge9460\sqrt3/2>8192$, a contradiction.

## Reproduction

Use Python 3 with assertions enabled. No additional packages are needed. Run the following from this directory.

~~~sh
python3 -B check.py
~~~

The six rows give the radius ranges and upper bounds for the combined, first and second costs after division by $\delta$. All comparisons are rational. The script checks the numerical evaluation of mixed bounds (7) and (9). The reductions to those bounds and the estimates on leading terms are analytic.
