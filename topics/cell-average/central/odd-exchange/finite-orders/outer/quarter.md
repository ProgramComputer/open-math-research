# Both coordinates near zero

**Lemma.** For $129\le m\le4095$ no triple in the odd continuation has $0\le x,y\le .25$, for any $0<t<1$. This includes the axis where the odd row vanishes identically. Agent-assisted, subject to the arithmetic assumptions below. [Independent agent-assisted review](../review/README.md) passed under the stated assumptions. No Lean or Rocq coverage.

The aligned projection can cost a factor $1/x$ when the larger coordinate $x$ is small. Here we use the [raw determinant](../../full-square/sign.md#1-the-polynomial-on-the-square), with the axes in their original order and both terminal tilts zero. Its first polynomial $F$ must vanish at a triple. The pure top entry is nearly one. Wave amplitudes alone bound the remaining entries for nearly all these orders. At the smallest orders, a trigonometric sum recovers the needed margin in the first term.

Use $N=2m$, $M=C_m=m(2m+1)$, $u=\sqrt{1-x^2}$, $v=\sqrt{1-y^2}$ and $c=.968$. Thus $u,v\ge c$. We write $\theta=\arcsin x$, $\phi=\arcsin y$. Both angles are below $.253$ and their tangents are below $.259$.

## 1. Scalar bounds

Take $0<t\le t_\ast\le1$. Put $s_1=\Sigma_1(t_\ast,M)$ and let $s_2$ be $\Sigma_2(t_\ast,M)$ with its numerator factor $M-t_\ast$ replaced by $M$. Use [the scalar sums](../../full-square/sign.md#2-a-holomorphic-weight-coordinate) with arguments $t,z$. These bound the actual sums from above. Indeed $z\ge M$, and $z/(z-a)$ decreases with $z$ for $a\ge0$. Put $c_d=1/(1-s_d)$ for $d=1,2$. Both constants are checked to be positive and less than 3. By monotonicity of $h$ and $h(0)=1$ in the [exchange proof](../../exchange.md#61-spectral-parameter), $z-t\ge M$. Thus

$$
1\le h\le c_1,\qquad \gamma\le c_1 M,\qquad \Gamma\le c_1/M,\qquad V_m\ge th/c_2.
$$

For inner indices $1\le i<m$, $j=m-i$, this gives

$$
A_i\le \bar A_i=\frac{c_1t_\ast M(4j+1)}{(M-C_i)(M-t_\ast B_j)},\qquad
v_j=V_j/V_m\le\bar V_j=\frac{c_2 M(4i+1)}{(M-t_\ast C_j)(M-B_i)}.
$$

For the latter estimate use $(z-t)/(z-t C_j)\le M/(M-t_\ast C_j)$. When $t\ge.99$ we also put $s_3=\Sigma_1(.99,M+3)$ and $c_3=1/(1-s_3)$. Since $z\le M+3$, this gives

$$
A_i\ge \underline A_i=\frac{.99 c_3 M(4j+1)}{(M+3-C_i)(M+3-.99 B_j)}.
$$

## 2. Amplitude bounds

Put

$$
R_i=\sqrt{(1+1/(4i))^2+\frac{1+.25^2}{16i^2c^2}},\qquad
w_i=\frac1{\sqrt{\pi i c}},\qquad
K_i=\sqrt{\frac{i}{m}}\sqrt{1+\frac2{(4i+1)c-1}} .
$$

Use the complex second Legendre solution $Z_k=Z_k^{\mathrm{real}}-\mathrm i\pi P_k/2$. At the first coordinate define

$$
T_i^\ast=-u^2 Z_{2i}',\qquad Q_i=T_i^\ast+1-C_i/z,\qquad
\Lambda_i=\frac{x T_i^\ast-(z-C_i)u^2 Z_{2i}}{z-B_{i-1}}.
$$

The [energy bound](../../../axis/finite/tail.md#1-coefficients-and-wave-bounds) gives

$$
|Z_{2i}|\le\frac{\sqrt\pi}{2\sqrt{iu}},\qquad |T_i^\ast|\le\sqrt{\pi i u} R_i .
$$

These pointwise inequalities there use just the Legendre equation and Wallis bounds, with no lower restriction on $mu$. Since $xR_i/u<.34$, the derivative term in $\Lambda_i$ is absorbed by the gap $C_i-B_{i-1}=2i$. Thus

$$
|\Lambda_i|\le\frac{u^2\sqrt\pi}{2\sqrt{iu}},\qquad
|W_i|=\frac{2|\Im\Lambda_i|}{\pi u^2}\le \frac1{\sqrt{\pi i u}}\le w_i .
$$

The same holds for $U_j$ at $y$ using $z/t$ instead of $z$. For $i<m$ set

$$
H_i=\sqrt{i/m}\left(R_i+w_i(1-C_i/(M+3))\right),\qquad H_m=R_m+3/M .
$$

By [Lemma 3 of the exchange proof](../../exchange.md#3-a-real-projection), for $i,l\ge1$,

$$
L_i=\frac{2A_i}{\pi}\Im(\overline{Q_i} Z_{2m}),\qquad
xD_l=-f_x\Lambda_l-u^2 Z_{2m}W_l,\qquad
T_{il}=-A_i f_x(Q_i W_l-P_{2i}'\Lambda_l).
$$

The formulas follow by substitution. The imaginary parts of the second solutions cancel in the last two identities, and continuity covers $x=0$. The last bracket has magnitude at most $2|Q_i||\Lambda_l|/(\pi u^2)$, since $\Im Q_i=\pi u^2 P_{2i}'/2$. With $|f_x|\le1/\sqrt{\pi m u}$ we obtain

$$
|L_i|\le A_i H_i,\qquad |T_{il}|\le A_i H_i w_l,\qquad L_m=1-\frac{z-M}{z}f_x\ge1-3/M .
$$

For the transfer at $y$, $|\Theta_j^y|\le K_j$ by the [normalized quadratic form](../../angular/uniform.md#2-a-transfer-that-cancels-the-endpoint-column) with exit index $2j+1$. Its displayed eigenvalue bound applies whenever $(4j+1)v>1$, as here. The second entry $q_j=-yJ_j^y/v$ has the stronger bound $|q_j|\le\sqrt{j/m}$. Indeed the Wronskian formula of the exchange proof gives

$$
|q_j|\le\frac{4jv}{\pi}|Z_{2m}(y)|\thinspace |Z_{2j}(y)|.
$$

Write $g=z/t-B_{j-1}$. The identity

$$
yE_j=\frac{y\Theta_j^y}{g}+\left(1-\frac{2j}{g}\right)\frac{v q_j}{2j}
$$

gives $|yE_j|\le(v/(2j))\sqrt{j/m}$, since $(y/v)K_j<\sqrt{j/m}$. Multiplying by the derivative bound at $y$ now yields

$$
|E_j S_r(y)|\le w_j R_r\sqrt{r/m}.
$$

## 3. The one-dimensional sums

Apply the preceding bounds to each part of $F$, putting $j=m-i$ and $r=m-l$. The top entry $L_m$ leaves a loss of at most $3/M$. The remaining terms, with the second sum in $F$ split at $i=m$, have absolute bounds

$$
\begin{aligned}
Z_1&=\sum_{1\le i<m}\bar A_i H_i w_j,\\
Z_2&=H_m\sum_{1\le l<m}\bar V_r w_l K_r,\\
Z_3&=\sum_{1\le i<m}\bar A_i H_i w_j\sum_{1\le l<i}\bar V_r w_l K_r,\\
Z_4&=\sum_{1\le i<m}\bar A_i H_i w_j\sum_{i\le l<m}\bar V_r w_l R_r\sqrt{r/m},\\
Z_5&=\frac{2 c_1 w_m^2}M\sum_{1\le i<m}2j\bar V_j\frac M{M-B_{i-1}}\frac M{M-B_{j-1}} .
\end{aligned}
$$

For $Z_5$ use $|W_i(1)-W_i|\le2W_i(1)$ by positivity of the Legendre coefficients, and $W_i(1)=z/(z-B_{i-1})$. The same endpoint formula applies to $U_j$ at $z/t$. The only nested sums $Z_3,Z_4$ use running prefixes and suffixes.

## 4. A gain at small orders

Only for $129\le m<168$ and $.99\le t\le1$, improve the lower bound $-Z_1$ on $\sum_{1\le i<m}L_i U_j$. We claim

$$
\left|\frac{(-1)^j\Theta_i^x}{\sqrt{i/m}}-\cos(2j\theta)\right|\le\frac{.57}{m}+\frac{.58}{i},\qquad
\left|(-1)^j\sqrt{\pi j v}\thinspace U_j-\cos((2j+1/2)\phi)\right|
\le\frac{.29}j+\frac{2.68j}{M-B_{j-1}}.
$$

To prove this, let $d_i=2i+1/2$. For $P=P_{2i}$ and $Z=(2/\pi)Z_{2i}^{\mathrm{real}}$ form the two columns of a matrix $\Phi_i$. The column for a solution $p$ is $\sqrt{\pi i}(Y,Y'/d_i)^T$, where $Y=\sqrt{\cos\theta}\thinspace p(\sin\theta)$ and the prime here denotes the angle derivative. At zero this matrix is

$$
(-1)^i\mathrm{diag}\left(a_i,\frac1{a_i(1+1/(4i))}\right),\qquad
a_i=\sqrt{\pi i}\thinspace 4^{-i}\binom{2i}{i}.
$$

This follows from parity and the Wronskian. The Wallis bounds $(1+1/(2i))^{-1/2}\le a_i\le1$ place both diagonal magnitudes in $[1-1/(4i),1]$. By the Legendre equation,

$$
Y''+\left(d_i^2+\frac{1}{4\cos^2\theta}\right)Y=0.
$$

Write $R(s)$ for the rotation with rows $(\cos s,\sin s)$ and $(-\sin s,\cos s)$. In the rotating frame the perturbation has norm $1/(4d_i\cos^2\theta)$. Integrating its iterated series bounds the difference from $R(d_i\theta)\Phi_i(0)$ by $e^{\tan\theta/(4d_i)}-1\le .034/i$. Thus $\Phi_i$ differs from $(-1)^i R(d_i\theta)$ by at most $.284/i$ in operator norm.

For the second claim, at angle $\phi$ this bounds the normalized regular solution. Use

$$
U_j=(1-2j/g)P_{2j}(y)+yP_{2j}'(y)/g .
$$

The change from $P_{2j}$ costs at most $2j(1+.34)/g$ after normalization, by the energy estimates.

For the first claim convert $\Phi_i$ to the state matrix $B_i$ with columns $\sqrt{\pi i u}(p(x),up'(x)/(2i))^T$. This is left multiplication by the matrix with rows $(1,0)$ and $(\tan\theta/(4i),1+1/(4i))$. Its distance from identity is at most $.259/i$, so $B_i$ differs from $(-1)^i R(d_i\theta)$ by at most $.56/i$. For the last constant use $\Vert \Phi_i\Vert \le1+.034/i$ from the rotating-frame estimate, giving $.284+.259(1+.034)<.56$. The matrices $B_i$ and $(-1)^i R(d_i\theta)$ have determinant one by the Wronskian and the rotation identity, respectively. In dimension two the adjugate is a linear isometry for operator norm, hence the same distance bound holds for the inverses. The first entry of $\sqrt{i/m} B_m B_i^{-1}$ is $\Theta_i^x$. The normalized product error is bounded by $.56/m+(1+.56/m).56/i$, proving the claim.

Let $e_{ij}$ be the sum of the two displayed phase errors and put

$$
d_\ast=\min_{1\le i<m}\underline A_i\sqrt{i/m}/\sqrt{3.142j}.
$$

Since the normalized magnitude of $U_j$ is at most one, the product of the two normalized factors is at least $\cos(2j\theta)\cos((2j+1/2)\phi)-e_{ij}$. Consequently

$$
L_i U_j+\bar A_i H_i w_j\ \ge d_\ast\left(1+\cos(2j\theta)\cos((2j+1/2)\phi)-e_{ij}\right).
$$

Indeed the left side is nonnegative. If the bracket is positive, the amplitude bound pays for the term $(1-C_i/z)f_x$ in $L_i/A_i$ and leaves at least $A_i\sqrt{i/m}/\sqrt{\pi jv}\ge d_\ast$ multiplying the bracket.

For $|\psi|\le.253$,

$$
\sum_{j=1}^{m-1}\cos(2j\psi)=\frac{\sin((2m-1)\psi)}{2\sin\psi}-\frac12\ge-.24(m-1).
$$

Use the limit at zero. Indeed $\psi/\sin\psi\le1.018$ by Taylor's bound, and $\sin r/r\ge-.23$ for all real $r$. For $\pi\le r\le4.35$ this last inequality follows from the tangent upper bound $\sin(r-\pi)\le\sqrt3/2+(r-4\pi/3)/2\le .23r$. Above $4.35$ use $|\sin r|\le1$. The stated constants suffice for $m\ge129$. We need the corresponding average of $\cos(2j\theta)\cos((2j+1/2)\phi)$. The product-to-sum formula gives the average of two cosines with arguments $2j(\phi\pm\theta)+\phi/2$. For either sign write $\psi=\phi\pm\theta$. When $|\psi|\le.253$ the loss relative to the unshifted sum is at most $(m-1)\phi/2$. For any $0<|\psi|\le.506$, the shifted average over $j$ is at least $-1/((m-1)\sin|\psi|)$ by the geometric sum.

If $\phi\le.04$, the loss per cosine is at most $.24+.02=.26$, using the geometric bound when $|\psi|>.253$. If $\phi\ge.04$, use the geometric bound for $\psi=\phi+\theta$ and the first bound for $\psi=\phi-\theta$. The loss on the product average is at most

$$
\frac12\left(.24+\phi/2+\frac1{128\sin\phi}\right)<.26
$$

by convexity and evaluation at $.04,.253$. This improves the lower bound by

$$
D=d_\ast\left(.74(m-1)-\sum_{i=1}^{m-1}e_{ij}\right).
$$

## 5. Arithmetic check

Use [quarter.cpp](quarter.cpp) with C++20, assertions enabled, binary64 round to nearest, correctly rounded operations and square roots, no reassociation or contraction. From this folder run

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off quarter.cpp -o quarter
./quarter
~~~

The code uses positive intervals with a relative expansion of $10^{-14}$ at input and after each operation. The assertions enforce intermediate endpoint magnitudes between $10^{-28}$ and $10^{20}$. The error of each operation and the two roundings in the outward factors are then below $10^{-15}$ in relative terms, so the expansion encloses the exact result. All integer products fit in signed 32 bits because $m\le4095$ and larger products start with an interval argument. Replace $\pi$ in upper bounds by $3.14159$. Tiny positive starting values $10^{-21}$ only increase majorants. The lower bound $s_3$ starts at its first summand.

The program also checks the stronger coefficient estimates in [the exterior argument](far.md). In the present argument it checks $3/M+\sum_d Z_d-D<.999$ throughout. Mode 0 uses $168\le m\le4095$ and $t_\ast=1$ with $D=0$. Mode 1 covers $129\le m<168$, $t_\ast=.99$ with $D=0$. Mode 2 covers those smaller orders and $.99\le t\le1$, $t_\ast=1$ with the gain from Section 4. On arm64 macOS the respective maxima were below $.96592,.97152,.98772$, at $m=168,129,129$. Thus $F>0$ everywhere in the claimed region.
