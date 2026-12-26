# A vertical-axis exclusion by summing Legendre increments

Companion to [the horizontal exclusion](horizontal.md) for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq coverage.

**Proposition 1.** For the analytic bend (1) of the horizontal proof, every even $n\ge512$ and all $0<t\le1$, the equations $q(0,r)=B_e(0,r)=0$ have no solution in $[-1,1]$.

We use the same notation as the horizontal proof. Write $r=\sin\phi$, $v=\cos\phi$ with $0\le\phi\le\pi/2$, by symmetry. Put $N=n+1$, $\lambda=n+3/2$ and $h=5(1-3b)/2$. The auxiliary equation at $r>0$ is

$$
t\frac{D_n(r)}{\xi_m}+d\frac{P_N(r)}{r\xi_m}=F(r),\qquad
F(r)=(1-e)\left(1+\frac{\delta}N\right)
-e(1-hv^2)\frac{l_{m-1}}{l_m}\left(1+\frac{\zeta}{n-1}\right). \tag{1}
$$

Indeed $D_n(0)=\xi_m$ and $P_n(0)=\xi_m/N$. The Legendre recurrence gives $zF_{n+1}(b,r)=trD_n(r)+dP_N(r)$. Since $1+\zeta/(n-1)\le3.04$, $e<2/n$ and $\delta<6$, we have

$$
0.978\le F(r)\le1.03.
$$

We also need the estimate

$$
\delta\le\rho d/t\le3(1+\rho). \tag{2}
$$

To prove it, the middle terms of the secular sum total less than $2/3$ even when bounded by their values at $t=1,z=M$, by the proof of Lemma 2 of the horizontal argument. Multiply the two end terms by $\rho d/t=\delta(z-t)/(t(z-1))$. Their sum becomes

$$
\frac{z(4m+1)}{(z-1)\zeta}+\frac{M\rho}{z-1}.
$$

Here the first term is at most 1 when $\delta\ge1$, and the second at most $\rho$. When $\delta<1$ the first term can exceed 1. The stronger numerical bound for the middle sum, below $0.663$, allows both factors $z/(z-1)\le1.00001$, which proves (2) in either case.

## 1. The two expansions

Take the normalization $U(r)=\delta(z-t)q(0,r)/(t\xi_m)$. Set $E_j(r)=D_{2j}(r)/\xi_j$, with $D_{2j}=P_{2j+1}'$. The endpoint reproducer in Section 2 of the [vertical asymptotic argument](../even-axis/vertical.md) gives

$$
U(r)=1+b_0+\rho E_m(r)+\sum_{j=1}^{m-1}w_j E_j(r),\qquad
b_0=\frac{\delta l_{m-1}}{\zeta l_m}>0. \tag{3}
$$

The mixed weights here are $w_j=(A_j+B_j)(z-C_j)/(z-t C_j)$, using $A_j,B_j$ of Lemma 3 of the horizontal proof. The orientation of the multiplier has changed because $r$ is in the second coordinate. Those bounds were linear in $\delta$, so $\sum w_j\le0.674\delta/6$. Since $E_j(0)=1$, equation (3) excludes $r=0$.

Near $r=1$ even one derivative in (3) can be large. We now combine the two groups before estimating. Define

$$
\begin{aligned}
p_j&=\frac{z-t}{z-t C_j},\qquad
k_j=\frac{l_{m-j}}{l_m(z-C_{m-j})},\\
H_j&=\frac{\delta(z-t)(4j+1)l_{m-j}}{l_m(z-C_{m-j})(z-t C_{j-1})},\qquad
L_j=\frac{t H_j}{z-t C_j}\quad(1\le j\le m).
\end{aligned}
$$

Expanding (3), with $p_0=1$, gives the identities

$$
\begin{aligned}
U(r)
&=1+\delta\sum_{j=1}^m (-1)^j k_j (p_j D_{2j}(r)-p_{j-1} D_{2j-2}(r))\\
&=1+\sum_{j=1}^m(-1)^j\left(H_jP_{2j}(r)+L_j D_{2j}(r)\right).
\end{aligned} \tag{4}
$$

For the second line use $D_{2j}-D_{2j-2}=(4j+1)P_{2j}$. Replace every derivative by $D_{2j}=D_n-\sum_{i=j+1}^m(4i+1)P_{2i}$ and eliminate $D_n$ by (1). At a root of (1),

$$
U(r)=1+\beta F(r)-\frac{\beta d P_N(r)}{r\xi_m}
+\sum_{i=1}^m \left((-1)^i H_i-(4i+1)\sum_{j<i}(-1)^j L_j\right)P_{2i}(r), \tag{5}
$$

where $\beta=l_m\sum_{j=1}^m(-1)^{m-j} H_j/(z-t C_j)$. This is the key cancellation. All remaining polynomials are ordinary Legendre polynomials.

## 2. The endpoint range

**Lemma 2.** If $r\ge\sin(1/2)$ and (1) holds, then $U(r)>0$.

*Proof.* Put $p=\delta/l_m$ and $u_i=l_i/(i+1)$, a decreasing sequence with $u_0=1$. We claim that $H_j=p a_j b_j$, where $a_j$ increases, $a_j\le u_{m-j}$, and $b_j$ decreases with $b_j\le5/4$. Indeed, for $i=m-j$,

$$
a_j=\frac{u_i(z-t)}{(m+i+3/2)(m+j+1/2)}\frac{M-C_i}{z-C_i},
\qquad
b_j=\left(1+\frac1{4j}\right)\frac{M-C_{j-1}}{z-t C_{j-1}}.
$$

The product $(m+i+3/2)(m+j+1/2)$ is at least $(m+3/2)(2m+1/2)\ge z$. The first fraction in $a_j$ increases, since the comparison at $j+1$ after clearing denominators reduces to $28ij+6i+8j^2+18j+3>0$, by $u_{i-1}/u_i=2(i+1)/(2i+1)$. The other monotonicities follow from $z\ge M$ and $z\ge tM$.

On any prefix $1\le j\le J$, a product of a nonnegative increasing sequence and a nonnegative decreasing sequence is a nonnegative combination of interval indicators. The coefficients sum to at most the product of the two separate maxima. To see this, decompose the increasing factor into its nonnegative increments times suffix indicators and the decreasing factor likewise into prefix indicators, then distribute. This bound is preserved if one of the sequences is multiplied by another nonnegative factor monotone in the same direction.

Alternating sums of ones on any interval have modulus at most 1. Alternating sums of $P_{2j}(r)$ have modulus at most $1/r$. Indeed use the integral average of $(r+\mathrm i v\cos x)^{2j}$ from the vertical asymptotic argument. In the geometric sum $|1+(r+\mathrm i v\cos x)^2|\ge2r$, since the square of this modulus equals $4r^2+v^4\sin^4 x$. We obtain

$$
\left|\sum_{j=1}^m(-1)^j H_jP_{2j}(r)\right|\le\frac{5p}{4r},\quad
\left|\sum_{j=1}^J(-1)^j\frac{H_j}{z-t C_j}\right|\le\frac{5p}{4}\frac{u_{m-J}}{z-t C_J}.
$$

The second inequality gives $|\beta|d/l_m\le5p/4$. Isolate the last term of $\beta$ to see that

$$
\beta\ge \frac{\rho(4m+1)}{z-t C_{m-1}}-\frac{5\delta}{4(2n+1)}
\ge \rho-0.0066(1+\rho).
$$

For the last step, the main term is $\rho/t-\rho d/(t(z-t C_{m-1}))$ and (2) applies. In (5) the sum of the remaining prefix bounds is at most

$$
\frac{5p}{4}\sum_{j=1}^{m-1}\frac{(4j+5)u_{m-j}}{z-t C_j}
\le \frac{5p}{4}\cdot1.002\sum_{i=1}^\infty\frac{u_i}{i}
<2.992p .
$$

Indeed $(4j+5)/(2m+2j+3)\le1.002$. With $c_i=4^{-i}\binom{2i}i$ we have $u_i/i=c_i/i+c_i/(i+1)$. Summing by integrating $(1-x)^{-1/2}$ with its constant term removed gives $2\log 2+1$.

For $v\ge1/4$ Lemma 5 of the horizontal proof gives $|P_N|<0.072$. For $v<1/4$ use $|P_N|\le1$ and $r>0.968$. In either case $(1+|P_N|)/r<2.24$. Finally $l_m\ge18$ by (2) of the horizontal proof. Hence

$$
U(r)\ge 1+0.978\rho-1.03\cdot0.0066(1+\rho)
-(2.992+1.25\cdot 2.24)\frac{1+\rho}{6}>0.
$$

This proves the lemma. $\square$

## 3. The central range

Suppose now $0<\phi\le1/2$ and put $\theta=\lambda\phi$. By the two wave estimates of the horizontal proof,

$$
|E_j|\le1.13/v^{3/2},\qquad
|P_N/(r\xi_m)|\le 1.034/(\lambda r\sqrt v).
$$

For $\theta\ge7$, substitute (1) in (3). Using $v\ge0.877$, $r\ge0.958\phi$ and (2), this gives

$$
\frac{U(r)}{1+\rho}\ge0.978-\frac{0.337\cdot1.13}{0.877^{3/2}}
-\frac{3\cdot1.034}{7\cdot0.958\sqrt{0.877}}>0.
$$

It remains to consider $\theta<7$, so $\phi<0.014$. The real part of Lemma 4 of the horizontal proof gives uniformly in $j$

$$
|E_j-\cos(\lambda_j\phi)|\le0.0004,\qquad
\left|\frac{P_N(r)}{r\xi_m}-\frac{\sin\theta}{\theta}\right|\le0.001.
$$

For the latter integrate $E_m(\sin x)\cos x$ from 0 to $\phi$ and use $1\le\phi/r\le1.00004$.

If $U(r)=0$, (3) forces $\cos\theta\le-0.32$ since $0<\rho\le1$. Then (1) requires $P_N(r)/(r\xi_m)>0$, so $\sin\theta>-0.007$. Together these bounds imply $\theta<\pi+0.008$. In particular the paired angles in each mixed group of (3) have sum at most $\pi+0.029$. Their mean cosine is at least $-0.015$ by the addition formula, and the cosine of the smaller angle is also at least $-0.015$. Since the multiplier $(z-C_j)/(z-t C_j)$ decreases in $j$, the smaller angle has the larger coefficient of the pair. Each weighted pair thus has average cosine at least $-0.015$, including a possible midpoint. The term $B_0$ of the symmetric group is included as $b_0$ in (3) and must be paired with $B_{m-1}$. This uses $E_0=1$, for which the same cosine estimate holds.

Consequently $U(r)=0$ requires $\rho\ge0.988$ and $\cos\theta\le-0.988$, so $\theta>2.98$ and $d\le6.1$. But then $P_N(r)/(r\xi_m)<0.056$, too small for (1) since $E_m<0$ and $F(r)\ge0.978$. This contradiction completes the proof. $\square$
