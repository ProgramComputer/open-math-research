# Horizontal exclusion from half-degree 256

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/review.md) passed after correction of the first column step. No Lean or Rocq verification.

**Proposition.** Let $n=2m\ge256$, $N=n+1$, $0<t\le1$ and take the [effective bend](../../effective-even/horizontal.md). The simultaneous equations $Q=G=W_e=0$ have no solution with $0<s<1$ and $0<r\le1/2$.

Here $Q,G$ are the [scaled node polynomials](../../even-axis/matrix.md#1-notation), and $W_e$ is the weight test for the [modified rule](../../bend/bend.md). Use the [projection identity](../projection.md) in its second order throughout. Its algebra holds for all $0<t\le1$, since $L>0$ and the scaling factors are nonzero. The [previous horizontal exclusion](../sharpen/README.md), including its [small-weight extension](../sharpen/small.md), suffices for $n\ge9460$. Below we cover all $4602$ even $n$ from $256$ through $9458$.

The main obstruction is close to the axis $r=0$ at nearly equal weights. There one leading term can nearly cancel the constant, and the absolute bound for one mixed sum is much larger than the gap. We keep the oscillation of that sum. In the derivative expansion of $Q$, indices on two adjacent diagonals produce two cosine sums with the same frequencies up to small phase shifts. A single univariate lower bound per degree treats the whole angular square where we need this improvement. Finally $G=0$ forces enough phase in $r$ to keep the leading terms apart.

## 1. Scale and leading terms

Retain $M=C_m=N(N+1)/2$, $C_j=(2j+1)(j+1)$, $z=M+\delta$, $d=z-tM$, $\rho=\delta(z-t)/(d(z-1))$, $u=\sqrt{1-s^2}$ and $v=\sqrt{1-r^2}$. Thus $v>.866$. Write

$$
D=5.74,\quad \sigma=\delta/D,\quad
H=r/L,\quad h_\ast=tH,\quad c=dv/(NL)=\sqrt{1-h_\ast^2}.
$$

Here $L^2=t^2r^2+d^2v^2/N^2$. The variable $h_\ast$ differs from the bend parameter $h=5(1-3b)/2$. We have $\delta\ge t$, $d\ge1$, $0<\rho\le1$ and

$$
\sigma\le(1+\rho)/2,\qquad 1\le \ell=\rho d/\delta\le1+2/N^2.
\tag{1}
$$

For the first bound use the [secular sum](../../even-axis/horizontal.md#1-the-two-competing-oscillations). Its end terms are at most $1/d,1/\delta$, using $tM\le z-1$ and $t(4m+1)\le\delta(z-t)$ respectively. The interior terms decrease with $z$ and increase with $t$. Put $T_j=M-C_j$. The check [checks.cpp](checks.cpp) verifies for each degree

$$
\sum_{j=1}^{m-1}\frac{M(4j+1) C_{m-j}}{T_j T_{j-1}T_{m-j}}<.6515<1-2/D .
$$

Now use $\delta/d\le\rho$. The second bound in (1) follows directly. Minimizing $t^2+(1-t)^2(Nv)^2/4$ gives $H\le\sqrt{1+4/(Nv)^2}<1.001$. Also $H-h_\ast\le2r/(Nv)$, since $d\ge(1-t)M$. Thus $H\le h_\ast+.001$ when $r\le.1$.

We use the scalar identities in [the previous localization](../sharpen/README.md#1-scalar-estimates). For clarity the constants here hold already for $N\ge257$. Since $a,b\le 2/N^2$ and $K\ge4$, the bend satisfies $e\zeta K/\delta\le1.501$, $e\le.189\delta/N$. Then $|M_f|\le3.26\delta$ and

$$
.987<X<1.048,\qquad \sqrt{X^2+(suM_f/N)^2}<1.05.
$$

Indeed, with $y=u^2$,

$$
X=(1-ehv^2)(1+\delta y/N)+\frac{e\zeta K(1-hv^2)y}N
\left(1-y-\frac{n}{2n+1}\right).
$$

The last term lies between $-2.26 y\max(0,.501-y)\delta/N$ and $1.13\delta/N$. For the lower bound use $y-2.26y\max(0,.501-y)>-.003$ and $ehv^2(1+\delta/N)<.484\delta/N$.

Let $P=\sqrt{\pi Nu/2}\thinspace P_N(s)$ and $Z=\sqrt{2Nu/\pi}\thinspace Z_N^{\mathrm{real}}(s)$. The [transfer estimate (5)](../transfer.md) gives $P^2+Z^2\le1$. Define

$$
A_0=-1+\frac{5(1-3b)r^2}{2(1-6b)},\qquad q=\mathrm{arctanh}(s)+A_0s,\qquad
B=1.003\rho c(u/v)^{3/2}.
$$

Then $0\le q\le s/u$ since $-1\le A_0\le0$. Put $E=.012$ for $u<.72$ and $E=0$ otherwise. The leading part $B_0$ of [projection Lemma 2](../projection.md#2-choosing-the-order) satisfies

$$
B_0\ge .999+.987\rho h_\ast^2-\sigma E
-B\bigl(|Z|+.637 q|P|\bigr)-.080\sigma s u^{3/2}H |P|.
\tag{2}
$$

To see this, $\rho Xtr^2/L^2\ge .987\rho h_\ast^2$. Also $c_0X_0=(2N-1)(1+\delta u^2/N)/(2N-1+\delta)\ge1-\sigma E$. For the term with $\beta$, use $|\beta|L\le1.003\sqrt{2/(\pi Nv)}$ from transfer (4) and $d/L=Nc/v$. The bracket there is

$$
u^2(Z_N^{\mathrm{real}}(s)-q P_N(s))-a(1+A_0 u^2)s P_N(s).
$$

The second part costs at most $1.003a\sqrt{2N/\pi}/v^{3/2}<.001$ by $|P_N(s)|\le1$. For the last term use [the identity (5)](../sharpen/README.md#1-scalar-estimates) and $|J(1)|\le1.84 H/\sqrt{Nv}$ from [the mixed estimates (2)](../sharpen/mixed.md#1-transfer-and-derivative-estimates), contracting from degree two. This costs at most $2.26\delta\cdot .8\cdot1.84\thinspace s u^{3/2}H |P|/(N\sqrt v)$, as claimed.

## 2. Direct and telescoped bounds for the mixed sums

In (4) of the projection argument, use row $r$, column $s$, $j=m-i$, $k=2i+1$, $1\le i<m$. Denote the column operation by $\mathcal H$ to distinguish it from $H=r/L$. Thus $S_1$ uses the row $J$ and column $X\mathrm{ev}-F\mathcal H$, whereas $S_2$ uses the ordinary row evaluation and column $\mathcal H$. We prove

$$
|S_1|\le \sigma H|P|b_1(u)/v,\qquad
|S_2|\le\sigma\bigl(.765(u+.006)+.026\bigr)/v^{3/2},
\tag{3}
$$

with $b_1=1.030$ below $.15$, $.790$ from $.15$ through $.4$, and $.910$ above $.4$. At $u\ge.4$ we also have

$$
|S_1|\le \sigma H|P|\bigl(.820\cdot1.006+.030/u\bigr)/\sqrt u.
\tag{4}
$$

For $u\ge.5$ we use a separate combined bound $|S_1+S_2|<1.41\sigma$. All coefficient checks in this section run in [checks.cpp](checks.cpp). No monotonicity in $n$ is needed.

Write $S=Nu$ and take $\tau(S)=2.5$ for $S<1$, $\sqrt{(2S+1)/(2S-1)}$ otherwise. Let $\mathcal W_j$ be the column linear functional on the two terminal coordinates that gives the value on $W_j(1)$ of the projection argument. We use the following bounds, with $a_i$ as in that argument.

$$
\begin{aligned}
a_i&\le \sigma A_i, & A_i&=D(M+D)(4j+1)/(T_i T_{j-1}),\\
|D_{2i}(r)|&\le d_i/v^{3/2},&
d_i&=.8\sqrt{(k+.6)\left(1+\frac{2}{.866^2(2k+1)^2}\right)},\\
|J(D_{2i})|&\le H\sqrt{(k+2/.866)/N},&
|\mathcal W_j|&\le \frac{u\tau(S)}{\sqrt{2jN}}+\frac{1}{T_j}.
\end{aligned}
\tag{5}
$$

For the derivative use the energy for $Y=\sqrt v P_k$ in the angle $\arcsin r$ from [the horizontal wave estimates](../../effective-even/horizontal.md#2-the-complex-equation). With $\lambda=k+1/2$ it gives $Y^2+Y'^2/(\lambda^2+1/(4v^2))\le2(\lambda+.1)/(\pi\lambda^2)$. Project on $Y'+rY/(2v)$ and use $\sqrt{2/\pi}<.8$. The row estimate follows from [transfer (2)](../transfer.md#1-propagation) since $kv>1$. The column estimate uses [mixed (2)](../sharpen/mixed.md#1-transfer-and-derivative-estimates) at degree $2j$ for the value and contraction for the derivative. Those transfer proofs apply for any positive radius.

The checked sums are

$$
\begin{aligned}
\sum_i A_i d_i/\sqrt{2jN}&<.765,& \sum_i A_i d_i/T_j&<.026,\\
\sum_i A_i g_i/\sqrt{2jN}&<.820,& \sum_i A_i g_i/T_j&<.030,\qquad
g_i=.84\sqrt{k+2/.866}.
\end{aligned}
$$

Use the first line and $u\tau(S)\le u+.006$ for $S_2$. Indeed $S(\tau(S)-1)\le1.5$ below one and at most $S/(2S-1)\le1$ above it. For $S_1$, its column terminal norm is at most $.84 |P|\sqrt N/u^{3/2}$ by (1) and the $X,M_f$ estimates. The second line proves (4) since $\tau(S)<1.006$ when $u\ge.4$.

For the combined bound the terminal vector to which $\mathcal W_j$ is applied is

$$
(D_{2i}(r)-sP_N(s)M_f J(D_{2i}),\quad X P_N(s)N J(D_{2i})/u).
$$

Its two entries have magnitudes bounded by $g_i(v^{-3/2}+.040/u^{3/2})$ and $g_i\cdot1.001/u^{3/2}$ respectively, since $d_i\le g_i$, $su\le.5$ and $H\le1.001$. Thus a bound for $|S_1+S_2|/\sigma$ on $u\ge.5$ is

$$
(.820\cdot1.006+.030/u)
\sqrt{(u/v^{3/2}+.040/\sqrt u)^2+1.001^2/u}.
\tag{6}
$$

We now telescope $S_1$ to obtain its other bound in (3). This follows the [row difference argument](../sharpen/mixed.md#3-exact-row-difference-and-summation), retaining the individual coefficients. Set

$$
C_i^\ast=A_i\frac{k(k+1)}{2k+1},\quad
F_i=\frac{4j-1}{2j(2j-1)},\quad
L_i=1.14/N+\sum_{0\le l<i} F_l,\quad Z_i=\sqrt{N/(2j)} .
$$

The definition of $F_i$ includes $i=0$ with $j=m$. The step from $Y_m$ to $Y_{m-1}$ costs $F_0 S$ in addition to the terminal allowance. When $P=0$, the column terminal vector vanishes and $S_1=0$ directly. Otherwise let $Y_j$ denote the value of $X\mathrm{ev}-F\mathcal H$ on $W_j(1)$ divided by $\eta=.84|P|/\sqrt S$. Its normalized terminal norm is at most $N/u$. The endpoint formula in [projection Lemma 3](../projection.md#3-transfer-of-the-mixed-terms) gives $|Y_m|\le1.14u$ using $e\zeta K/\delta\le1.501$, $|1-hv^2|\le1.5$, $1+\delta/(2n+1)<1.012$ and $su\le.5$. The [column recurrence (4)](../sharpen/mixed.md#2-column-estimates) with $\widetilde T_j=z-C_j$ gives

$$
Y_{j-1}=\frac{\widetilde T_j}{\widetilde T_{j-1}}Y_j+E_j,\qquad
|E_j|\le F_i S\min\left(1,\sqrt{(2j-1+3.35/u)/N}\right)\quad(j\ge2).
$$

Indeed, for degree $l=2j-1$ with $lu\ge1$ use transfer (2). If $lu<1$ and $Nu\ge1$, contract from $K=\lceil1/u\rceil\le N$. The factor $Ku(2Ku+1)/(2Ku-1)$ is at most $10/3$ on $1\le Ku\le2$. If $Nu<1$ use contraction. The recurrence and (5) give

$$
|Y_j|\le\min\lbrace L_i S,\thinspace  Z_i\tau(S)+N^2/(S T_j)\rbrace .
$$

For each $i$ put

$$
R_i=C_i^\ast\begin{cases}
1/i+1/j&j\ge2,\\
1&j=1,
\end{cases}\qquad
w_i=.84\cdot1.003\left(\frac{R_i}{\sqrt{(k+1)N}}+
\frac{\mathbf1_{i=1} C_1^\ast}{\sqrt{2N}}\right).
$$

Telescoping all the row derivatives gives

$$
\frac{v|S_1|}{\sigma H |P|}\le
\sum_i w_i |Y_j|/\sqrt S+
\sum_{i<m-1}
\frac{.84\cdot1.003 C_{i+1}^\ast F_i}{\sqrt{(k+1)N}}\sqrt{(2j-1)u+3.35}.
\tag{7}
$$

Here is the calculation. Divide the row solution for $J$ by $H=r/L$ so its top norm is one, and write $p_{2i}$ for its underlying values. Then $J(D_{2i})/H=k(k+1)(p_{2i}-p_{2i+2})/(2k+1)$, and $|p_{2i}|\le1.003/(v\sqrt{2iN})$. For $c_i=a_i k(k+1)/(\sigma(2k+1))$, the initial and final terms have coefficients $c_1$ and $-c_{m-1}$. In the interior the coefficient of $p_{2i+2}$ is

$$
\left(c_{i+1}\widetilde T_j/\widetilde T_{j-1}-c_i\right)Y_j+c_{i+1}E_j.
$$

Use $c_i\le C_i^\ast$ and [mixed (6)](../sharpen/mixed.md#3-exact-row-difference-and-summation). Its ratio proof only needs $z\ge M$, $0<t\le1$ and $j\ge2$. This gives (7).

To bound the first sum of (7) take $S\le2$ and $S\ge2$ separately. In the latter case $\tau(S)\le1.3$. Intersect the increasing and decreasing bounds on $|Y_j|/\sqrt S$. With $Z_i'=1.3 Z_i$ the verified sum is

$$
\sum_i w_i\max\left(\sqrt2 L_i,
\sqrt{\frac{L_i}{2}\left(Z_i'+\sqrt{(Z_i')^2+4L_iN^2/T_j}\right)}\right)<.690.
$$

The checks also give $\sum_i w_i/\sqrt{2j}<.076$ and $\sum_i w_i\sqrt N/T_j<.012$. Thus for $u\ge.1$ the first sum of (7) is at most $(.078+.012/u)/\sqrt u$, since $\tau(S)<1.021$. For the second sum use its tangent lines at $u=.1,.8$ by concavity. The respective intercepts and slopes are bounded above by $(.233,.978)$ and $(.405,.410)$. The script [scalar.py](scalar.py) uses intervals of width $.001$ in $u$, taking the decreasing terms at the left endpoint and increasing terms at the right. It verifies the asserted $b_1$, a combined cost below $1.400\sigma$ for $u\le.5$ before the factor $H\le1.001$ on $S_1$, and (6) below $1.410$. Thus in every case $|S_1+S_2|<1.41\sigma$.

**First exclusion.** For $r\ge.1$ we have $\rho c\le1.001\delta\ell v/(Nr)$, since $L\ge r/1.001$. By (1),

$$
\frac{1+.987\rho}{\sigma}\ge1.987.
$$

The loss from $1-h_\ast^2=c^2$ in (2) costs at most $.223\sigma$. Using $P^2+Z^2\le1$, $q\le s/u$ and $u^3+.637^2us^2\le1$, the term with $B$ costs at most $.243\sigma$. For small $\sigma$ we need to replace $.999$ in (2) by $1-.003\sigma$. Indeed the correction for the $a$ term is at most $.003\sigma$ since $\rho\le\delta\ell$ and $1.003a\sqrt{2N/\pi}/v^{3/2}<.0005$. The last term of (2) costs at most $.041\sigma$ since $s u^{3/2}<.5$. Even after $E\le.012$ this leaves $B_0/\sigma>1.46$. This contradicts $B_0+S_1+S_2=0$.

## 3. A lower bound from a single cosine sum

Assume $r\le.1$, $u\ge.4$ and $\rho\ge.2$. Put $T=s/u$, $\phi=\arcsin s$, $\psi=\arcsin r$. We prove

$$
S_2\ge-\frac{\sigma}{v^{3/2}}\left[
.110+.850 r+1.054\left(\frac{.024T}{(1-T/16)^8}+.0036+\frac{.1+.26T}{257}\right)\right].
\tag{8}
$$

The distinguishing point is the sign in (8). A separate absolute estimate on every summand costs about $.79$ in place of $.110$ near $s=r=0$.

**Derivative expansion.** Let $\lambda_i=2i+3/2$, $\xi_i=(-1)^i l_i=P_{2i+1}'(0)$. Use both diagonals $j=m-i-b'$ with $b'=0,1$ and $1\le i<m$. Define

$$
w_{ij}=\frac{D(z-t)l_i l_j}{l_m(z-t C_i)(z-C_j)},\quad
U_i=\frac{v^{3/2}D_{2i}(r)}{\xi_i},\quad
V_j^\ast=\frac{\xi_m}{\xi_j}\mathcal H(D_{2j}).
$$

Then

$$
v^{3/2} S_2/\sigma=\sum_{i,j} w_{ij} U_i V_j^\ast.
$$

Indeed insert $(4j+1)P_{2j}=D_{2j}-D_{2j-2}$ into the mixed expansion and use $C_j-C_{j-1}=4j+1$. The second diagonal has opposite sign before extracting $\xi_i\xi_j/\xi_m$ and positive sign afterwards. The $i=0$ terms are in $B_0$ and the last column $j=0$ on the second diagonal is retained.

**Coefficient comparison.** For the check allow also $i=0$ on the second diagonal only. Define upper coefficients

$$
W_{ij}=\frac{D(M+D)}{T_i T_j}
\sqrt{\frac{2(\lambda_i+.1)(\lambda_j+.1)}{3.1415\lambda_m}}.
$$

By [Wallis (2)](../../effective-even/horizontal.md#1-coefficients) these dominate $w_{ij}$. The code evaluates them upwards as $\widehat W_{ij}$ to absolute error below $2\cdot10^{-9}$ each. It checks

$$
\sum\widehat W_{ij}<.790,\qquad
\sum |1.5-2b'|\widehat W_{ij}<.810,\qquad
\sum\frac{\widehat W_{ij}}{\lambda_i}<.032,\qquad
\sum\frac{\widehat W_{ij}}{\lambda_i^2}<.009,\qquad
\sum\frac{\widehat W_{ij}}{T_i}<.00015.
$$

The exact $W_{ij}$ are symmetric in $i,j$, so the same bounds hold for them in either index. With $d\le5.741(1+\rho)/(2\rho)<17.23$ from (1), the cost of replacing the weights is below $.010$. In detail, $1-w_{ij}/W_{ij}$ is at most

$$
\frac{D+1}M+.00002+\frac{.05}{\lambda_m}
+\frac{.05}{\lambda_i}+\frac{.05}{\lambda_j}+\frac d{T_i}+\frac D{T_j}.
$$

This follows factor by factor from $1-(1+x)^{-1/2}\le x/2$, $\pi<3.1416$ and $z-tC_i\le T_i+d$. Sum with the preceding bounds and add $9460\cdot2\cdot10^{-9}$ for rounding.

**Wave comparison.** Write $L_k=P_k+(2\mathrm i/\pi) Z_k^{\mathrm{real}}$. Let $V_j(\phi)=u^{3/2}L_{2j+1}'(s)/\xi_j$ and $Y(\phi)=(\pi/2)\xi_m\sqrt u L_N(s)$. By the transfer formula $V_j^\ast=\mathrm{Re}(Y)\mathrm{Im}(V_j)-\mathrm{Im}(Y)\mathrm{Re}(V_j)$. We compare $V_j$ with $\exp(\mathrm i\lambda_j\phi)$ and $Y$ with $-\mathrm i\exp(\mathrm i\lambda_m\phi)$. The errors are at most

$$
e_j=\exp(.75 T/\lambda_j)-1+.4/\lambda_j^2,\qquad e_\ast=(.1+.26T)/257 .
$$

The first bound is [horizontal Lemma 4](../../effective-even/horizontal.md#2-the-complex-equation). For the second, $Y''+\lambda_m^2 Y=-Y/(4\cos^2\phi)$, $Y(0)=-\mathrm i$ and $Y'(0)=(\pi/2)l_m^2\in[\lambda_m,\lambda_m+.1]$. Variation of constants and the integral inequality for the norm give an error at most $.1/\lambda_m+(1+.1/\lambda_m)(\exp(T/(4\lambda_m))-1)\le e_\ast$ since $T<2.3$.

Thus $V_j^\ast$ differs from $\cos(2(i+b')\phi)$ by at most $e_\ast+(1+e_\ast)e_j$. Also $U_i=\mathrm{Re}\thinspace V_i(\psi)$ differs from $\cos(\lambda_i\psi)$ by at most $\exp(.75 r/(v\lambda_i))-1$ by the real part of the same lemma. In particular $|U_i|<1.054$. Its replacement costs at most $.032\cdot .75\cdot1.054 r/v<.026r$ in the sum after replacing $V_j^\ast$. For the first replacement use

$$
\sum W_{ij}e_j\le .024 T\exp(T/2)+.0036,\qquad
.790+\sum W_{ij}e_j<1
$$

by the checked moments and $T<2.3$. This gives the term in large parentheses of (8) using $\exp(T/2)\le(1-T/16)^{-8}$.

**Cosine sum.** Now replace $w_{ij}$ by $\widehat W_{ij}$ on the original indices $i\ge1$. Apply the cosine product identity. In each of the two resulting sums shift $\lambda_i\psi$ to $2(i+b')\psi$. The cost after averaging is bounded by $.810\psi<.815 r$ for $r\le.1$. Together with $.026r$ this is below $.850r$. Both sums are values of the same real polynomial

$$
f(\theta)=\sum_{p=1}^m f_p\cos(p\theta),\qquad
f_p=\sum_{i+b'=p,\ i\ge1}\widehat W_{ij},
$$

at $\theta=2(\phi\pm\psi)$. The checked bound is $f(\theta)>-.100$ for all real angles. This proves (8).

To justify the check, take $0\le\theta\le\pi$ by symmetry. The variation of $(f_p)$ extended by zero is below $11.4/m$, by direct summation. For $\tan(\theta/2)\ge80/m$, summation by parts gives

$$
|f(\theta)|\le\frac{11.4}{2m\sin(\theta/2)}\le
\frac{11.4}{160}\sqrt{1+(80/128)^2}<.085 .
$$

On the remaining range take the grid $\tan(\theta/2)=q/(Pm)$ for $0\le q\le80P$. The integer $P$ here is $6,3,2,1$ in the consecutive ranges divided at $n=384,700,2500$. The angular spacing is at most $2/(Pm)$. The error of linear interpolation is bounded by $\sum_p f_p(p/m)^2/(2P^2)$ using the second derivative. The code verifies the claim by subtracting this quantity and $.0001$ for arithmetic error from the minimum grid value.

## 4. The lower phase forced by the node

Assume now $\rho\ge.2$, $u\ge.85$ and $r\le.1$. We claim that $h_\ast>.360\rho$. Suppose the contrary. We have $t\ge1-d/M>.9994$ and $h_\ast/c\le.386\rho$, hence

$$
Nr\le .386\rho d/t\le .386\cdot 5.741/.9994<2.218.
$$

Write $y=(N+.5)r<2.223$. On $0\le w\le r$, the scaled derivative $D_n(w)/\xi_m$ differs from $\cos((N+.5)w)$ by less than $.0002$. Indeed the amplitude factor $(1-w^2)^{-3/4}$ differs from one by less than $.00006$, the real wave error from [horizontal Lemma 4](../../effective-even/horizontal.md#2-the-complex-equation) is below $.000026$, and the phase change $(N+.5)(\arcsin w-w)$ is at most $(N+.5)w^3/5<.000034$. Integrating gives the same error for $P_N(r)/(r\xi_m)$ versus $\sin y/y$.

The equation $G=0$ gives $F=g(r)/r$. Apply the energy estimate preceding the rounding of $\sqrt{2/\pi}$ in (5), now at $s$ with $u\ge.85$ and $k=N$. Division by the Wallis lower bound gives

$$
u^{3/2}|D_n(s)/\xi_m|
\le\sqrt{(1+.1/\lambda_m)(1+1/(2u^2\lambda_m^2))}<1.001 .
$$

Hence $F=XD_n(s)+sP_N(s)M_f$ yields

$$
|F/\xi_m|\le\frac{1.048\cdot1.001}{.85^{3/2}}+
\frac{.527\cdot3.26D}{257\sqrt{.85}}<1.39.
$$

In contrast, $g(r)/(r\xi_m)$ is within $.004$ of $t\cos y+d\sin(y)/y$. Observe $d\ge1$ and $y/d\le .387\rho$ throughout. If $y\le.8$ use $t\cos(.8)+d\sin(.8)/.8>1.59$. If $.8\le y\le1$ use $\sin(.8)/.387>1.85$. If $1\le y\le2.223$, then $\sin y>.793$ and $\cos y>-.608$, so the lower bound is $-.608+.793/.387>1.44$. This contradicts $G=0$.

## 5. Combining the estimates

The following check covers the remaining region $r\le.1$. Write $M_0=(1+\rho)/2$. Take bounds $|S_1|\le\sigma H|P|Y_1$ and $S_2\ge-\sigma Y_2$. By (1), (2), $P^2+Z^2\le1$ and $H\le h_\ast+.001$, a lower bound on $B_0+S_1+S_2$ is

$$
.999+.987\rho h_\ast^2-M_0(E+Y_2)-
\sqrt{B^2+\left(.637 B q+M_0(Y_1+.080s u^{3/2})(h_\ast+.001)\right)^2}.
\tag{9}
$$

We use the following ranges. All rows allow both endpoints, and the last three rows use (8).

| Case | $u$ | $\rho$ | $h_\ast$ | Upper bound for $r$ | Lower bound on (9) |
|---|---|---|---|---|---|
| 0 | $[0,.4]$ | $[0,1]$ | $[0,1]$ | $.1$ | $.055$ |
| 1 | $[.4,1]$ | $[0,.2]$ | $[0,1]$ | $.1$ | $.086$ |
| 2 | $[.4,1]$ | $[.2,1]$ | $[.55,1]$ | $.1$ | $.103$ |
| 2 | $[.4,1]$ | $[.2,.8]$ | $[0,.55]$ | $.045$ | $.122$ |
| 2 | $[.4,1]$ | $[.8,1]$ | $[0,.55]$ | $.017$ | $.008$ |

In the last two rows use $d\le5.741(1+\rho)/(2\rho)$, $t>.9994$ and $r=dv h_\ast/(Ntc)$. In cases 0 and 1 use $Y_1=b_1/v$, $u^{3/2}q\le\sqrt u$ and $Y_2=.337/v^{3/2}$ or $.796/v^{3/2}$ respectively by (3). In case 2 use the smaller of (3) and (4) for $Y_1$, and (8) for $Y_2$. Also use $q\le s^3/(3u^2)+2.51 r^2 s$ by the power series for $\mathrm{arctanh}$.

The [rational check](scalar.py) splits $h_\ast$ into intervals of length $.002$. In case 0 split $u$ at $.15$, in case 1 keep the full interval, and in case 2 split at multiples of $.01$ through $.96$ and then at multiples of $.002$. Use upper bounds on positive factors in the subtracted terms and lower bounds on positive denominators. For $s u^{3/2}$ also use the bound $.5$. In case 2, for intervals with $u\ge.85$, cap the upper endpoint of $\rho$ at the upper endpoint of $h_\ast$ divided by $.36$ by Section 4. Discard empty intervals. With these bounds (9) is concave in $\rho$, being affine minus the Euclidean norm of an affine vector. Checking both endpoints suffices.

This proves $B_0+S_1+S_2>0$ in all remaining cases, contradicting the projection identity. Together with the exclusion in Section 2 this proves the proposition.

## 6. Reproduction and arithmetic

Use a C++17 compiler with signed 128-bit integers and Python 3.8 or newer. Keep assertions enabled. Run in this directory.

~~~sh
clang++ -std=c++17 -O3 checks.cpp -o /tmp/horizontal-checks
/tmp/horizontal-checks
python3 -B scalar.py
~~~

Expect 19 lines of coefficient and Fourier bounds from the first program. In particular the reported largest cosine loss including arithmetic and interpolation is $.098232116$. The Python program checks the mixed estimates and the five rows above. The smallest printed margin exceeds $.008$. The displayed decimals in both programs are for inspection. The comparisons use integers or rational numbers.

The C++ type `U` rounds positive results up to multiples of $10^{-9}$. Denominators in the bound calculations are exact or rounded down. The routine `lower` is used on exact radicands. A floating-point estimate initializes the integer square root, after which integer comparisons correct and check both endpoints. Products of two stored nonnegative signed 64-bit values fit in signed 128 bits. Each result is range-checked before storage. For $\widehat W_{ij}$ the only rounded constant in the radicand is the upper approximation of $2/3.1415$. The fixed factors $\lambda_i+.1,\lambda_j+.1,\lambda_m$ are exact. The radicand exceeds $.9$, since $(\lambda_i+.1)(\lambda_j+.1)$ has its minimum at an endpoint on each diagonal. Rounding the constant, the radicand, its square root, $D(M+D)/T_i$ and the product before dividing by $T_j$ gives a total relative error below $10^{-8}$ before the final rounding. For example all intermediate values after the initial constant exceed $.9$, so each local relative error is at most $1.12\cdot10^{-9}$. The weights are smaller than $.1$ as can also be checked in the loop. Thus the final absolute error per coefficient is below $2\cdot10^{-9}$.

For cosine sampling set $B'=2^{30}$. The program truncates the exact sine and cosine of the grid angle towards zero on the mesh $1/B'$ using the half-angle formulas. It repeatedly multiplies by this complex pair, truncating both components on the same mesh. The approximate multiplier has modulus at most one. The Euclidean error after $p$ steps is at most $2\sqrt{2}p/B'$, below $.000013$ even at $p=4729$. Since the coefficient mass is below $.790$, an allowance $.0001$ suffices. Each rotation numerator is below $3(B')^2$ in magnitude, and the weighted sums below $10^9 B'$. The angle rational numerators before division have magnitude at most $2 B'(6\cdot4729)^2$. All these values fit in signed 64 bits.

The Python script uses fractions with square roots enclosed on the mesh $10^{-8}$ by integer square roots. The row checks use the same scalar expressions without sampling any zero or any continuous spectral parameter.
