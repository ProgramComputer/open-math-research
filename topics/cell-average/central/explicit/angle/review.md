# Independent check of the bound for the even projection

Agent-assisted mathematical and implementation review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). I used the [projection and radial estimates at 50a8411](https://github.com/ProgramComputer/open-math-research/tree/50a841166993ab6f8bdfc9438da9279bfe304f31/topics/cell-average/central/explicit) and the draft `upper.cpp` with SHA-256 `149efe13a948c8f61c11440e680a1cb036915d3eb2db9825b158c7232d05de89`. No Lean or Rocq verification.

**Verdict.** The original draft has four places where the direct estimates I reconstructed do not justify its bounds. The corrected expressions below suffice. I implemented the corrected calculation with outward integer intervals in [fixed.cpp](fixed.cpp). Let $n=2m$ be even, $N=n+1=2m+1$ odd, $9460\le N\le 2^{20}$, $0<t\le1$, $0<\delta\le6$. Use $1\le b\le a\le513$ for the two sorted angles in `limitgap/README.md`, either order on the diagonal. In these ranges the result of the check is

$$
\left|\frac{Y_N-1-\rho}{\delta}-I\right|<.145.
\tag{1}
$$

For the secular root $\delta$ we obtain $tY_N/\delta>.0115$, conditional on the arithmetic assumptions of the earlier integral certificate. Thus the projection prevents the stipulated simultaneous zero throughout this range. The prior result for $N\ge2^{20}$ covers the upper tail. The earliest admissible odd $N$ is 9461, corresponding to even $n=9460$. The calculation does not cover even $N$, the smaller orders, or all other ingredients of the conjecture.

## 1. Changes from the unsigned draft

- In second order, `de` needs `16*e*sq(a*e)`. The term $1-\lambda$ in $X-1$ depends on the vertical angle $a$ even when the horizontal angle $b$ is small.
- In the short-end bound `dx` use `dE/v.col`. Its recurrence samples every $x_k\in[l,1]$. The height envelope $T(b,x_k)$ can exceed $T(b,l)$.
- In `shift` use `2.5*A*dg*ta`. The boundary term samples the rightmost height $H_R(h+\epsilon)$ in a cell. The pointwise envelope at $x$ can be smaller.
- The coefficient discrepancy `dk` multiplies `A*ta*v.Y+v.d*v.Z`. Both row-comparison options use the continuous coefficient $\kappa$, so the coefficient error contains the finite row height at $h+\epsilon$. Using the row envelope at $h$ leaves a product of discrepancies unaccounted for.

The corrected floating calculation in `uniform.cpp` agrees on the angular subdivision with the integer calculation. The argument below uses the latter. The closure of the sign argument needs only the existing integral bound $tI>-.20$.

## 2. Why the margin suffices

At a proposed simultaneous zero, the all-weight localization in `sharpen/README.md` and `sharpen/small.md` yields $r>1/2$ and both radii strictly between 1 and 512. Since $N\sin(513/N)>512$ and sine is increasing in this quadrant, the two scaled angles are in $(1,513)$. This also makes sorting the radii and sorting the angles equivalent.

Write $M=N(N+1)/2$, $z=M+\delta$, $d=z-tM$, $\rho=\delta(z-t)/(d(z-1))$. By the square test $\delta\ge t$ and by the effective horizontal bound $\delta<6$. The two end terms of the secular equation in `even-axis/horizontal.md` equal

$$
\frac t\delta\frac{z(2N-1)}{(z-t)(2N-1+\delta)},\qquad
\frac{t\rho}{\delta}\frac{M}{z-t}.
$$

The ratios after the two prefactors are at most one, since $z-t\ge M\ge2N-1$ and $\delta\ge t$. In the interior sum use the estimate from `effective-even/horizontal.md`, Lemma 2, valid down to $z>M$ by its proof. It follows that

$$
\frac{t(1+\rho)}{\delta}\ge
\frac23-\frac49\log2-\left(\frac34+\frac1{4m}\right)\frac{1+\log m}{m}>.3565
$$

for $m\ge4096$. In (1) multiply the error by $t\le1$. Hence $tY_N/\delta>.3565-.20-.145=.0115$. The [previous integral certificate](https://github.com/ProgramComputer/open-math-research/blob/50a841166993ab6f8bdfc9438da9279bfe304f31/topics/cell-average/central/explicit/integral/radial.md) already controls the entire rectangle, subject to its stated computational assumptions. I checked the consistency of both 679-slice logs with its rational verifier and used that result as an input. I did not regenerate its samples.

## 3. Backward transfer and regular comparison

Throughout, $\epsilon=1/N$, $E_0=1/9460$, $\theta=c\epsilon$, $w=\sin\theta$, $W=Nw$, $1\le c\le513$. Thus $\theta<.055$, $W/c>.9995$ and $c/W-1\le.168\theta^2$. In the code `E` stands for $E_0$. The letters `A,B` stand for upper bounds on the row and column terminal norms, distinct from the angle names in the earlier notes. Use

$$
T(c,x)=\min(1,\sqrt{x+3.36/c}),\qquad
\tau(c)=\sqrt{1+\frac{2}{2c-1}},\qquad
\mu(c)=\sqrt{1+4/c^2},\qquad
\nu(c)=\min(1,.802\tau(c)/\sqrt c).
$$

### 3.1. Norm and component bounds

For the discrete transfer from $k$ to $j\le k$, its squared norm is at most

$$
\min\left(1,\frac{j\theta+3.36}{k\theta}\right).
\tag{2}
$$

Indeed when $jw\ge1$ use `transfer.md` (2), obtaining $(j+2/w)/k$. Otherwise contract from $\lceil1/w\rceil$ when that index is at most $k$. The corresponding bound is $(10/3)/(kw)$ by $y(2y+1)/(2y-1)\le10/3$ on $1\le y\le2$. If $\lceil1/w\rceil>k$, contraction suffices. Since $(10/3)\theta/w<3.36$, this proves (2), hence $T(c,x)$ for $k=N$, $x=j\epsilon$. It holds in the continuum by passage to the limit at fixed $c$.

For a unit terminal vector the discrete second component satisfies $|Q_j|\le\tau(W)\sqrt{j/N}$ by the two-solution Wronskian argument of `sharpen/mixed.md` (2). If $W$ is just below one, the same proof applies. Indeed the eigenvalue proof of `transfer.md` (2) works with target index $N$ whenever $2Nw+w>1$ because $D(N+1)$ is then positive definite. Consequently the terminal matrix of the two solutions still has norm at most $\sqrt{2W/\pi}\thinspace \tau(W)$ by taking arbitrarily large odd initial indices. Alternatively, use only $W\ge1$ as guaranteed at a reduced triple. The regular vector $V_k=(P_k,wP_k'/k)$ satisfies $|V_N|\le\nu(c)$ since $\tau(W)^2/\tau(c)^2\le1/.999$ and $W/c>.9995$. Also $|V_k|\le\min(1,1.41/\sqrt{k\theta})$ by `transfer.md` (4) and contraction.

The corresponding continuum bounds for the regular vector and second component hold by continuity, using odd degrees tending to the scaled location. In the notation of `limitgap/README.md`, one has $|p_c(x)|\le\min(1,.8/\sqrt{cx})$ by `transfer.md` (5). For $D(x)=xq_a(x)/a$,

$$
|D(x)|\le\min(x^2/2,x/a,.91\sqrt{x}/a^{3/2}),\qquad
D'(x)=xp_a(x).
$$

Here the last alternative follows by taking the limit in `sharpen/mixed.md` (3). Use $|Q(x)|\le1.83\sqrt c\thinspace  x(1+\log(1/x))$ from `limitgap/transfer.md` (4) as a second bound near zero.


### 3.2. Symmetric product defect

Use the conjugation by a rotation of angle $\theta/2$ in `limitgap/transfer.md`. For the step from $j$ to $j-1$ its error against the exact step is at most

$$
\frac{\theta}{6j(j-1)}+\frac{.26\theta^2}{j}\qquad(j\ge2).
\tag{3}
$$

At $j=1$ compare just the first rows, with only the second term. The linear term is unchanged from the earlier proof. To improve the quadratic term, write $r_j=(j-1)/j$. In the exact second-order term both unsigned diagonal coefficients lie in $[r_j/2,1/2]$ by the diagonal contractions along both paths. In the conjugated step $R_{\theta/2}\mathrm{diag}(1,r_j)R_{\theta/2}$ both coefficients are exactly $(1+r_j)/4$. The error therefore costs at most $\theta^2/(4j)$. The higher terms cost at most $\theta^3/(6j(1-\theta/4))$ by the same interval argument, summing from order three. This gives (3).

For a product ending at $x=k\epsilon$, $k\ge3$, telescope (3) by contraction to obtain `defect(c,x,e)` at $e=\epsilon$,

$$
\theta\left(\min(1/18,\epsilon/(6x))+.26\theta\log(1/x)\right).
$$

This compares the conjugated product. Undoing both rotations adds at most $\theta T(c,x)$. The special row estimate below handles one of them more accurately.

### 3.3. Regular row

For a product starting at $k$ and ending at zero use only the top row, as in `limitgap/transfer.md`. Undoing the rotations in this row costs $(\theta/2+\theta^2/8)|V_k|\le.51\theta |V_k|$. Telescope with the exact factors below $j$ and the conjugated discrete factors above $j$. The unweighted linear error is at most $\theta/6$. After multiplication by $\sqrt{k\theta}/\theta$, the linear cost from (2) and (3) is bounded by

$$
\frac16\sum_{j\ge2}\frac{\sqrt{j\theta+3.36}}{j(j-1)}
\le\frac16\left(2.06\frac{15}{16}+\frac{1.834}{16}
+.235(16^{-3/2}+2/\sqrt{16})\right)<.37.
$$

For the tail use $\sqrt j/[j(j-1)]\le(j-1)^{-3/2}$ and integrate from 16 after including the first term.

For the quadratic errors the two product norms together, multiplied by $\sqrt{k\theta}$, are at most

$$
\sqrt{j\theta+3.36}\min(1,1.41/\sqrt{(j-1)\theta})<2.8,
$$

using just one in the minimum for $j=1$. To see this, maximize at $(j-1)\theta=1.41^2$ by monotonicity on each side. The extra factor uses the exact regular row from $j-1$ to zero. Without the weight the norm product is at most one. Now $\epsilon(1+\log N)\le10.2E_0$. The total regular error at $x=k\epsilon$ is bounded by `reg(c,x,e,norm)`,

$$
\theta\left(.51\thinspace \mathrm{norm}+
\min(1/6,.37/\sqrt{cx})+
.26c\cdot10.2 E_0\min(1,2.8/\sqrt{cx})\right),
$$

where $\mathrm{norm}$ bounds $|V_k|$. All the first-row identities are those in `limitgap/transfer.md`, Lemma 1.

## 4. Terminal changes and the leading contribution

For clarity let $c_s,c_r$ denote the actual horizontal and vertical angles. They are $a,b$ in first order, $b,a$ in second order. Use $s=\cos(c_s\epsilon)$, $r=\cos(c_r\epsilon)$, $u=\sin(c_s\epsilon)$ and $v=\sin(c_r\epsilon)$. In `leading` the upper bounds on $u,v$ are $U=c_s E_0$, $V=c_r E_0$ respectively. Let $e_{\mathrm b}, h_{\mathrm b},K_{\mathrm b}$ denote the bend quantities in `projection.md` and `sharpen/README.md`. Then

$$
e_{\mathrm b}\le .189\delta\epsilon,\quad
e_{\mathrm b}\zeta K_{\mathrm b}/\delta\le1.501,\quad
0\le h_{\mathrm b}\le5/2,\quad
1\le\chi=\rho d/\delta\le1+2\epsilon^2 .
$$

The exact formula for $X$ in `sharpen/README.md` (2), with the two final factors bounded by $2.01$ and $K_{\mathrm b}\ge4$, gives

$$
|X-1|\le\delta\epsilon(a\epsilon)^2
(1+.189\cdot2.5+1.501\cdot2.01/4),\qquad
0<M_f/\delta\le1,\quad
1-M_f/\delta\le 1.501u^2+3\epsilon v^2 .
\tag{4}
$$

Multiplication of the first bound by $c/W$ still leaves $16\epsilon(a\epsilon)^2$ when $\delta\le6$. Here $a$ is the larger angle in both orders. The vertical term in $1-\lambda=e_{\mathrm b}h_{\mathrm b}v^2$ explains this choice.

### 4.1. Direction of the modified terminal state

The inversion $z\mapsto z/|z|^2$ sends $z_\ast=(t,d_\ast)$ and $z_N=(t,dv\epsilon/r)$ to the continuum and discrete vertical terminal vectors $U_\ast,U_N$. In particular

$$
d v\epsilon/r=d_\ast(1+\epsilon)\frac{\tan(c_r\epsilon)}{c_r\epsilon}
+\delta\epsilon\tan(c_r\epsilon).
$$

Thus $|z_N|\ge |z_\ast|\ge1/\mu(c_r)$ and both inverses have norm at most $\mu(c_r)$. Since $\tan\theta/\theta\le1+.335\theta^2$ for these angles, $|z_N-z_\ast|/|z_\ast|$ is bounded by `turn(c_r,e)`,

$$
\epsilon+.337(c_r\epsilon)^2+6.02\mu(c_r)c_r\epsilon^2.
$$

For the tangent bound divide $1-\theta^2/6+\theta^4/120$ by $1-\theta^2/2$. The same change bounds the distance between unit directions, by the identity used in `limitgap/review.md`. The error of inversion is at most $\mu(c_r)$ times this change. Hence with $(A,B)=(1,\mu(b))$ or $(\mu(a),1)$, the terminal errors for $R,C$ are bounded by $A\thinspace \mathrm{ra}$ and $B\thinspace \mathrm{rb}$.

The column states $E_N,E_\ast$ are given by `limitgap/transfer.md` (5). In first order their unscaled forms are a scalar product with the regular vector, with a sign change in its second coordinate, times the perpendicular to the unit direction. In second order use the actual vector $p(-sM_fu\epsilon,X)$ and its continuum counterpart. The common scale on the finite side is $b/W$. Write $\eta=\nu(b)$. The bounds above give $|E_\ast|\le\eta$, $|E_N|\le1.001\eta$ and

$$
|E_N-E_\ast|\le 1.001\thinspace \mathrm{reg}(b,1,\epsilon,\eta)+
\eta(.168(b\epsilon)^2+\mathrm{de}).
$$

In first order $\mathrm{de}=2.01\thinspace \mathrm{turn}(b,\epsilon)$ covers both direction changes. In second order use (4), $|sM_fu\epsilon|\le6b\epsilon^2$ and $b/W<1.0005$, giving $\mathrm{de}=16\epsilon(a\epsilon)^2+6.1b\epsilon^2$.

### 4.2. Leading terms

Here $L_N=r|z_N|$, $h_y=tr^2/L_N^2\le\mu(c_r)$ and $|\beta|\le1.002\mu(c_r)\nu(c_r)$, since $1/r<1.002$. The common error after division by $\delta$ is

$$
\frac{\chi}{d}|X h_y-1|
\le 1.001\left(10 E_0^2+1.01\mu(c_r)c_r E_0^2+
16 E_0(aE_0)^2\mu(c_r)\right).
$$

Indeed $(1-t)/d\le 2\epsilon^2$, $h_y-1=[t(1-t)r^2-(dv\epsilon)^2]/L_N^2$ and $dv^2\epsilon^2/L_N^2\le v\epsilon/L_N$. Use (4) and $d\ge\delta$.

At degree one, the last recurrence step gives $p=sH(1)-uQ_1$ and $r\beta=rJ(1)-vQ_1$ with the corresponding row or column solution. Consequently

$$
|sp-H(1)|=|u^2Z_N(s)|\le U(U T(c_s,E_0)+2.5\sqrt{E_0}),\qquad
|J(1)-\beta|\le1.003 V\mu(c_r)2.5\sqrt{E_0}.
$$

Use `transfer.md` (3) for $Q_1$ and (2) here for the height. The first right side is `z` in `leading`.

For first order insert these estimates into `sharpen/README.md` (6). With $T_\ast=d+(2N-1)t\ge2N-1$, $D_\ast=(2N-1)v^2(t+d/N)/T_\ast\le2v^2$, and $A_\ast=(1-1/z)e_{\mathrm b}\zeta K_{\mathrm b} E_1/\delta$ of modulus at most 1.501, use

$$
|\chi(1-D_\ast-1/z-A_\ast u^2)-1|\le5 E_0^2+2.01 V^2+1.504 U^2 .
$$

Also $|J(1)|,|J(D_{n-2})|\le\mu(c_r)$ and $\chi |X|/T_\ast\le.51 E_0$. Add and subtract $\beta$ and $J(1)$ inside the coefficient of $sp$, using (4). This gives precisely the three additional costs of the first branch.

For second order use `projection.md` Lemma 2 and `heads.md` (2). Here $|c_0 X_0-1|/\delta\le1/(2N-1)\le .51E_0$ since $X_0=1+\delta u^2/N\le1/c_0$. The bracket divided by $\delta$ is bounded by $1.501\nu(c_s)U^2$. The remaining $\chi\beta$ term uses the same `z` bound and $1/z\le2E_0^2$. This proves the second branch of `leading`.


## 5. Mixed column and derivative errors

Use `limitgap/mixed.md` Sections 1 and 2, with $h=2i\epsilon$, $l=(2j+1)\epsilon=1-h$, $1\le i\le m-1$, $j=m-i$, $u_0=h+\epsilon$. Write $F=H_R$ and $g(x)=\kappa(x)Y(1-x)$. The finite row $A^N$ is the first component at $u_0$. For $x+y=1$ the continuous envelopes `Env` use

$$
K_0(x)=\frac2{x(1+y)}\ge1/K(y),\qquad
k_0(x)=\frac1{x(1+xy/2)}\ge\kappa(x).
$$

These follow from $\alpha,\alpha'\le1$. The bounds in Section 3.1 and the two formulas for $Y$ in `limitgap/README.md` give all the component bounds `Env`. In the code `c` is evaluated at $x,y$ and `v` at $h,l$.

The denominator estimates of `limitgap/mixed.md` hold here. In its notation

$$
1-\epsilon/l\le P_i/J\le1+5\epsilon,\quad
1\le P_j/K\le1+4.1\epsilon,\quad
1\le P_{j-1}/K\le1+2.1\epsilon/h .
$$

For example the three upper increments are bounded respectively by $\epsilon(1+2/(1-1.5\epsilon))$, $\epsilon(1+3/(1-\epsilon))$ and $(\epsilon/h)(2+12\epsilon)$ from $l\ge3\epsilon$, $h\ge2\epsilon$. The numerator before $1-\epsilon/(2l)$ lies in $[1,1+1.01\epsilon]$. Therefore `ki` bounds $\kappa_i$ since $(1-\epsilon/(2l))/(1-\epsilon/l)\le1+.75\epsilon/l$. The relative excess is at most $.75\epsilon/l+1.27\epsilon$. The deficit is at most $.5\epsilon/l+5\epsilon+2.1\epsilon/h$ by dropping numerator increases and using $1/(1+z)\ge1-z$. Both differences are also at most one, proving `dk`.

### 5.1. Decomposition

The finite product with its coefficient is equal to

$$
\begin{aligned}
&\kappa_i A^N(Y^N-Y)+\kappa_i(D^N-D)Z_C^N+\kappa_iD(Z_C^N-Z_C)\\
&\quad +(\kappa_i-\kappa)(A^N Y+D Z_C)
+g(h)A^N+\kappa D Z_C ,
\end{aligned}
$$

where $Y,Z_C$ are at $l$ and $D,\kappa$ at $h$. By (2), $|A^N|\le A T(a,u_0)$, giving the corrected coefficient cost `dk*(A*ta*v.Y+v.d*v.Z)`. The first three costs are `ey,ed,ez` and the final two terms will be compared with integrals.

For the column states at $l$ apply the conjugated product comparison and both half rotations, then apply Section 4.1 to the terminal error. This gives `dC` and `dE`. When forming $Z_C^N,Y^N$ from those states, the sine ratio and the rotation in the first summand add at most `rot` times the finite state norm. The second summand uses $P_j/K$ above. This proves `dz` and the first `dy` bound.

For `zn`, in the first summand of $Z_C^N$ set $k=2j+1$. The rotated second component is $k Q^N_{k-1}/(k-1)$ by the step recurrence. Its norm divided by $B$ is bounded by both $T(b,l)$ and $\tau(W)\sqrt{l}\sqrt{k/(k-1)}$. Since $k\ge3$ the latter is at most $1.231\tau(b)\sqrt l$. This uses the bound for even as well as odd degrees in `sharpen/mixed.md` (2).

Finally $D^N=(u_0/a)(b_1 a/W)V_{2i+1,2}$ with $W=N\sin(a\epsilon)$, $b_1=X$ or 1. We have $|b_1 a/W|\le1.001$ and its deviation from one is at most $.168(a\epsilon)^2+16\epsilon(a\epsilon)^2$ by (4). Apply `reg` at $u_0$ using the larger bound at $h$, and integrate $D'$ over $[h,u_0]$. This gives `dD`. The norm bound `rw` works for the finite and limiting regular vector.

### 5.2. Short column end

If $l\ge1/2$ use the alternate column recurrence in `limitgap/mixed.md` (5). The endpoint costs at most $2.01\eta b\epsilon$. The first order uses $\eta v/r$ by $v(t+d/N)\le L_N/r$, and the second order uses $2.27\eta u^2$ by `projection.md`, Lemma 3. The intervals $[x_k,x_k+2\epsilon]$ with $x_k=(2k-1)\epsilon$ partition $[l,1]$. For $y$ in one of them,

$$
\left|\frac{P_{k-1}}{P_j}-\frac{K(y)}{K(l)}\right|
\le4.1\epsilon+2\epsilon K_0(h),\qquad
\left|(W/b)^2(1-1/(4k))-x_k/y\right|
\le .34(b\epsilon)^2+2\epsilon/l .
$$

The first inequality compares the two finite ratios at $x_k,l$ and uses $|K'|\le1$. For the second, both $1-1/(4k)$ and $x_k/y$ lie in $[1-2\epsilon/l,1]$. Use the common measure $dy/x_k$ in this comparison, with integral at most $h/l$. The finite state error at $x_k$ costs at most `dE/v.col` because the defect decreases with $x_k$ and the coefficient $T(b,x_k)$ can rise to one. The remaining exact height change costs $2\epsilon b\eta$ by the differential equation. Each finite ratio multiplying the state error has size at most one. Adding these bounds gives `dx`.

## 6. Quadrature and the shifted row

For $\kappa=l/(2JK)$ logarithmic differentiation gives $|\kappa'|\le \kappa L_1$ with $L_1=1/x+1$ in first order and $L_1=1/x+1/y$ in second order. In first order the $-1/y$ from $l$ combines with the derivative of $1/J$ to give $-1/(1+x)$. In second order the same sum lies between $-1/y$ and zero. The remaining logarithmic derivative has magnitude at most $1/x$.

The identities $(Q/y)'=-bH/y$, $(K Y)'=-b K H_E/y$, $H'=bQ$ in the column and $D'=xp_a$ in the row give

$$
|(\kappa D Z_C)'|\le k_0(x)\thinspace \mathrm{DD},\qquad
|g'|\le k_0(x)\thinspace \mathrm{dg}.
$$

Integrating a derivative in both directions from the midpoint costs at most $\epsilon$ times its absolute integral. This accounts for `DD` in both choices. For the direct row option, $|A^N-F(h)|$ is bounded by `dR` from the transfer estimate at $u_0$ and an additional $\epsilon\sup |F'|$ over $[h,u_0]$. Apply the midpoint estimate to $gF$ and the product rule. This gives `direct`.

The shift option removes the large first derivative of the row from this quadrature estimate. On the cell $[h-\epsilon,h+\epsilon]$ put $F_\pm=F(h\pm\epsilon)$ and let $M_2$ be the supremum of $|F''|$. Since $F''=a(Q_R/x-aH_R)$, we have $M_2\le A a\thinspace \mathrm{deriv}$ with `bottom` a lower bound on $h-\epsilon$. In the transfer comparison retain the final inverse half rotation on the left. Its first row differs from $(1,a\epsilon/2)$ by at most $(a\epsilon)^2/8$ via Taylor's formula for the rotation matrix. Undoing only the other half rotation costs $a\epsilon T(a,u_0)/2$ times $A$. Thus

$$
|A^N-(F_++\epsilon F'_+/2)|\le\mathrm{rest}.
$$

Replacing the expression in parentheses by $F(h)+1.5\epsilon F'(h)$ adds at most $\epsilon^2 M_2$.

Consider the corrected integral

$$
\int_{h-\epsilon}^{h+\epsilon}g(x)F(x)\thinspace dx+
1.5\epsilon\thinspace [gF]_{h-\epsilon}^{h+\epsilon}.
$$

Freezing $g$ at $h$ costs at most $2.5\epsilon A T(a,u_0)\int |g'|$ on this cell. Indeed the ordinary integral costs one unit by the midpoint estimate and the two endpoint differences together cost 1.5 units, each over its own half cell. With $g$ frozen, the integral divided by $2\epsilon$ differs from $g(h)(F(h)+1.5\epsilon F'(h))$ by at most

$$
|g(h)| \epsilon^2 M_2(1/6+3/4).
$$

Use midpoint Taylor error $1/6$ and the two endpoint Taylor errors of size $\epsilon^2 M_2/2$ with coefficient $3/4$. Together the three errors have coefficient $1+1/6+3/4<2.1$. This proves `shift`. The endpoint terms telescope over all cells. Their absolute cost at the two outer endpoints must be added before taking the smaller of the direct and shifted totals. The code does this in `ends`.


## 7. Omitted ends and interval coverage

The centered cells partition $[\epsilon,1-2\epsilon]$. On the omitted left end, $\log(1/y)\le x/(1-x)$, so $|g|\le1.001\eta b=\mathrm{start}$. Also

$$
|\kappa D Z_C|\le \frac B2\left(\frac{b x}{1-x}+\frac2{2-x}\right)<.54 B .
$$

For the right end use $k_0(x)\le 1/(1-2\epsilon)\le 2.001/2$ and $K_0(x)\le2.01$. The integral of $\log(1/y)$ from zero to $2\epsilon$ is $2\epsilon(1+\log(1/(2\epsilon)))\le 2E_0\cdot9.5$. This follows by monotonicity in $\epsilon$ and $\log4730<8.5$. The same bound covers $2\epsilon\log(1/(2\epsilon))$ at the boundary. Hence with

$$
\mathrm{tail}=\min(9.5 b,\ 1.83\sqrt b\cdot10.5+2.01/b),
$$

the right integral costs at most

$$
2.001E_0\left(A\eta\thinspace \mathrm{tail}
+D_{\max} B(1.83 b\sqrt b\cdot10.5+2.01)\right),
$$

where $D_{\max}=\min(.5,1/a,.91/a^{3/2})$. The telescoped shift boundary costs at most $1.5 E_0 A(\mathrm{start}+1.001\eta\thinspace \mathrm{tail})$. These are the two parts of `ends`. The logarithm may be larger for larger $N$. Its product with $\epsilon$ is what we have bounded.

For any $x$ in an actual cell, $y=1-x$, the code uses $e=\min(E_0,x,y/2)\ge\epsilon$. The midpoint and complement obey

$$
\max(x-e,2x/3)\le h\le x+e,\qquad
\max(y-e,3y/4)\le l\le y+e.
$$

Indeed $|x-h|\le\epsilon$, $h\ge2\epsilon$ and $l\ge3\epsilon$. In particular $h-\epsilon\ge\max(x-2e,x/3)$ and $h+\epsilon\le h+e$. The uses of $e$ outside these enclosures are upper bounds on positive powers and increasing expressions. Thus each cost of a finite summand with mass $2\epsilon$ is bounded by integrating the pointwise majorant over that cell. Quadrature derivative costs already have integral form.

In `calc`, $x$ runs over dyadic panels $[2^{-k},2^{1-k}]$ for $2\le k\le20$ and the reflections of the panels for $2\le k\le19$. Their union is $[2^{-20},1-2^{-19}]$, covering every actual cell for $N\le2^{20}$. All costs are nonnegative. The extra domain can only increase the integrated bounds. Each panel has 8, 16 or 32 equal subintervals and every bound is computed over the whole subinterval. The angular search begins at $[1,513]^2$ in each order. A box is discarded only if its smallest column angle exceeds its largest row angle. Failing boxes are split in two, sharing the split endpoint, and an assertion prevents accepting an unresolved smallest box. No conclusion depends on point sampling.

## 8. Arithmetic and reproduction

The standalone [integer checker](fixed.cpp) uses scale $2^{41}$ and unsigned 128-bit integers. The functions `add` and `mul` check overflow before accepting their results. Division rounds the lower endpoint down and the upper endpoint up. The integer square root checks its defining inequalities by division, so squaring the returned lower root cannot overflow. Before the Newton iteration the doubling loop stops at or before $2^{64}$, and all iterates are above or at the floor root. Thus the sum in the update fits. Angular endpoints are multiples of $1/128$. The grid uses denominators at most $32\cdot2^{20}$ and all panel lengths are represented exactly.

The function `neglog` only supplies a majorant, used monotonically. Double the lower endpoint $k$ times to obtain $z\in[1/2,1]$. For $d=1-z$ the upper bound is $k\cdot .693148+\sum_{i=1}^{12}d^i/i+2d^{13}/13$. The omitted series is dominated by a geometric series of ratio at most one half. The [scalar check](constants.py) verifies $\log 2<.693148$ and the other rounded margins by rational inequalities.

Use Python 3.10 or later and Clang C++20 with 128-bit integers and overflow builtins. Keep assertions enabled. I used Apple Clang 21.0.0 on arm64 macOS. From the review directory run

~~~sh
python3 -B constants.py
clang++ -O3 -std=c++20 fixed.cpp -o fixed
./fixed
~~~

The output is

~~~text
PASS, rational scalar margins and positive gap 0.0115
first calls 236 leaves 97 bound 318684518358/2199023255552
second calls 297 leaves 119 bound 318112326336/2199023255552
~~~

Both bounds are below $.145$. I also reran with `-Wall -Wconversion -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all` and obtained the same counts and bounds. The original draft was reconstructed independently from its expressions and the prior estimates. The four corrections and integer arithmetic implementation were developed during this review. The new checker reuses the corrected expressions and subdivision, so it is an independent arithmetic implementation of the same analytic estimate. A fresh reader can check the analytic transfer and summation against this document.
