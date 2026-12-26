# Exclusion of the limiting corner system

Reviewed proof, 26 December 2026. Agent-assisted analysis. Independent review passed. No Lean or Rocq proof. This uses [the limiting system](../limit/limit.md) and [the localization theorem](../corner.md).

**Theorem.** The limiting system (1) has no solution. Consequently the deformed odd isotropic quotient form is positive definite for every sufficiently large odd half degree and every parameter on that degree's deformation. This does not identify a threshold or cover every intermediate degree. The complete all-degree conjecture remains open.

The main idea is to exploit the freedom to change the second Legendre solution. In the radial limit one can combine two real solutions into a complex wave whose value never vanishes. Dividing the determinant by the product of the two waves leaves a perturbation of 1. Its size decays at infinity. At moderate radii we prove a strict projection bound by interpolation.

## 1. The wave

Write $p_h(x),f_h(x),T_h(x),U_h(x)$ as in the limiting system. The symbols $\Re$ and $\Im$ denote real and imaginary parts. The following normalization uses $\kappa$ equal to the decimal constant PI in table.py and $g$ equal to GA there. These can be treated as exact decimals. No asymptotic formula for a Bessel function is needed. Define, for $x>0$,

$$
D(x)=-p_1(x)+\sum_{j\ge1}2j\left(H_j-\log x-g-\frac{i\kappa}2\right)
\frac{(-x^2)^j}{j!^2}.
$$

Then $D(0)=-1$ by continuity, $\Im D(x)=\kappa x^2 f_1(x)$ and

$$
D(xh)=T_h(x)+\xi_x f_h(x),\qquad
\xi_x=x^2(2\log x+2g+i\kappa).
$$

Termwise differentiation gives $D''-D'/x+4D=0$. Put $Z=D'/(2x)$, so $Z'=-2D/x$. The imaginary part of $\overline D Z$ is constant by this system and its limit at zero is $-\kappa$.

**Lemma 1.** The following bounds hold for $x>0$.

$$
\begin{aligned}
|Z(x)|&\le1.8/\sqrt x,\qquad |D'(x)|\le3.6\sqrt x,\\
1.74\sqrt x\le |D(x)|&\le 1+1.8\sqrt x,\qquad
|D(x)|\le 2\sqrt x\quad(x\ge .75),\\
|f_h(x)|&\le\min\left(h^2,.66\sqrt h/x^{3/2}\right)\quad(0\le h\le1).
\end{aligned}
$$

*Proof.* For any unit real projection of $Y=\sqrt x Z$ write $y$ for its value. It satisfies $y''+K y=0$, $K=4+1/(4x^2)$. Thus $y^2+(y')^2/K$ increases and $Ky^2+(y')^2$ decreases by differentiation. The table calculation in Section 5 checks at $x=16$ that

$$
D(16)=(-6.96402,-1.33651),\qquad
D'(16)=(-2.88951,13.88122)
$$

within $.0001$ per real component. Here $Y=D'/8$ and $Y'=Y/32-D/2$ at 16. Substitution shows the two diagonal entries of $(KYY^\mathsf T+Y'Y'^\mathsf T)/4$ are below 3.15 and the off-diagonal entry is below .01 in magnitude. The monotonicities now give $y^2+(y')^2/K\le 3.24$ for every $x$. This proves the $Z,D'$ estimates and the lower bound for $D$ by the constant imaginary part. Also

$$
|D(x)|\le .9\sqrt x\thinspace \sqrt{4+1/(2x^2)}
$$

by projecting $D=-x Z'/2$ and using Cauchy–Schwarz. This gives the two upper bounds for $x\ge .75$. Below .75 integrate the bound on $D'$ from zero.

The series for $p_h(x)$ equals the angular average of $\exp(2ixh\cos\theta)$ by integrating powers of cosine, so $|f_h(x)|\le h^2$. This implies the other estimate for $xh\le.75$ because $.75^{3/2}<.66$. Otherwise use $f_h(x)=\Im D(xh)/(\kappa x^2)$.

A solution of (1) must have $a\ge b>1$. Indeed if $b\le1$ then $f_1(b)>1/2$ by its alternating series. For $a\ge2$ the second bound for $f_1(a)$ excludes equality. For $a<2$, $f_1$ strictly decreases on $(0,2)$. Indeed its negative derivative divided by $2x$ starts with $1/2-x^2/6+x^4/48-x^6/720$, a positive lower bound there by the alternating series. This gives $a=b\le1$. But $p_h(a)>0$ for $h<1$ by the series and the first equation in (1) is then impossible.

## 2. Normalized determinant

At a candidate solution of (1), write $c=f_1(a)=f_1(b)$ and let $W$ denote the expression in its last line. Replacing $T(x)$ by $D(x)$ and $U_h(x)$ by $D(xh)+1-h^2$ for $x=a,b$ leaves $W$ unchanged. Indeed collect the coefficients of $\xi_a,\xi_b,\xi_a\xi_b$ using bilinearity. Each contains the factor $c+d I(f[a],f[b])=0$. Write

$$
w_b(t)=f_t(b)D(b)-f_1(b)D(bt),\qquad
\psi_b(t)=\frac{w_b(t)}{1-t^2}.
$$

This is a real solution since the imaginary terms cancel. It satisfies $w_b(1)=0$, $w_b'(1)=-2$ by $\Im(\overline D Z)=-\kappa$. Hence $\psi_b(0)=f_1(b)$ and $\psi_b(1)=1$. For $t=1-h$ set

$$
\begin{aligned}
E_1(a,b)&=\int_0^1\frac{D(ah)}{D(a)(1-h^2)}\frac{\psi_b'(t)}{D(b)}\thinspace dh,\\
E_2(a,b)&=\int_0^1\frac{f_h(a)}{1-h^2}
\frac{1}{D(b)}\left(\frac{D(bt)}{1-t^2}\right)'\thinspace dh .
\end{aligned}
$$

The prime inside an integral denotes differentiation in $t$ before substituting $t=1-h$. Expanding the shifted expression for $W$ gives

$$
W=D(a)D(b)\big[1+d(E_1+E_2)\big].
\tag{2}
$$

In detail the two terms containing the shifted $U[a]$ combine against the profile $w_b(t)-c(1-t^2)$. The constant from dividing $D(ah)+1-h^2$ by $1-h^2$ contributes $\psi_b(1)-\psi_b(0)=1-c$, cancelling the separate $c-1$. These integrals also define $E_1,E_2$ for arbitrary $a,b>0$, without requiring the equations in (1).

## 3. Bounds at infinity

We prove $|E_1+E_2|<1/2.8$ for $a\ge256$, $1\le b\le a$. Since $d_\ast<2.8$, this excludes (2) there. The equations for $w=w_b$ and $\psi=\psi_b$ are

$$
w''-w'/t+4b^2 w=0,\qquad
\psi''-\left(\frac1t+\frac{4t}{1-t^2}\right)\psi'+4b^2\psi=0 .
$$

As $w''(1)=w'(1)$, $\psi'(1)=0$. Both energies $y'^2+4b^2y^2$ increase with $t$. Therefore $|w|\le1/b$, $|\psi|\le1$, $|\psi'|\le2b$. Also $|w'|\le2.2\sqrt t$ by the formula

$$
w_b(t)=\frac{\Im(D(bt)\overline{D(b)})}{\kappa b^2}
$$

and the sharper bound $|D(b)|\le .9\sqrt{4.5}\sqrt b$ for $b\ge1$ from the proof of Lemma 1. Indeed the coefficient of $\sqrt t$ is at most $3.6\cdot .9\sqrt{4.5}/\kappa<2.2$. We use repeatedly

$$
|\psi_b'(t)|\le
\frac{2.2\sqrt t+2t\min(1,1/(b(1-t^2)))}{1-t^2}.
\tag{3}
$$

**The second integral.** The part differentiating $D(bt)$ has absolute value at most

$$
\frac{.66\cdot3.6\thinspace  b}{1.74\thinspace a^{3/2}}
\int_0^1\frac{dh}{\sqrt{ht}(1+h)(1+t)}
\le \frac{2.2b}{a^{3/2}},
$$

since $(1+h)(1+t)\ge 2$. For the remaining part, $2/((1+h)(1+t)^2)\le1$ and $|D(bt)/D(b)|\le1.62$. Integrate $1.62\min(1,.66/(ah)^{3/2})$ to get

$$
|E_2|\le 2.2 b/a^{3/2}+4/a .
\tag{4}
$$

**First integral for $b\ge160$.** Use $|D(ah)/D(a)|\le1.04\sqrt h+.58/\sqrt a$. On $h\le1/b$ use $|\psi'|\le2b$, giving at most $1.5/b$ by integration. On $h\ge1/b$ bound the numerator in (3) by $(2.2+1/(bh))\sqrt t$. Then

$$
|E_1|\le\frac{2.07}{\sqrt b}+\frac{2.7}b
+\frac{.334}{\sqrt{ab}}(1.1\log(4b)+1).
\tag{5}
$$

Indeed the $\sqrt h$ part uses the integral in (4) and $\int_{1/b}^1 h^{-3/2}t^{-1/2}\thinspace dh\le2\sqrt b$. The constant part uses $\int_{1/b}^1 h^{-1}t^{-1/2}\thinspace dh\le\log(4b)$ and $\int_{1/b}^1 h^{-2}t^{-1/2}\thinspace dh\le2b$ for $b\ge160$, by substitution $s=\sqrt t$. Bound (5) at $b=160$, $a=256$, and (4) by $2.2/16+4/256$. The sum is below .35.

**First integral for $1\le b\le160$.** Put $R(h)=D(ah)/D(a)$ and $G(h)=\psi_b'(1-h)/((1-h^2)D(b))$. On $1-1/a<h<1$ use (3), which gives $|G|\le.68/\sqrt{bt}$, and $|R|\le1.08$. For the rest substitute $R=(R'/h-R'')/(4a^2)$ and integrate by parts. Since $|R'|\le2.07a\sqrt h$, the endpoint term together with the omitted tail is bounded by $2/\sqrt{ab}$. The equation for $\psi$ gives

$$
|G'+G/h|\le (1+1/h)|G|
+\frac{4b^2|\psi_b(t)|}{(1-h^2)|D(b)|}.
$$

Here the exact coefficient of $G$ is $-1/(1+h)+(1-3t)/(h(1+t))$. The first term times $\sqrt h$ integrates to at most 9. On $h\le1/(2b)$ use $|\psi'|\le2b$, giving
$4\sqrt b\thinspace \mathrm{arctanh}(1/\sqrt{2b})/1.74<2.1$.
On the rest use (3), giving at most $4.2\cdot2\sqrt2/1.74<6.9$. For the second term use $|\psi|\le 1/(b(1-t^2))$ and

$$
\int_0^{1-1/a} \frac{\sqrt h\thinspace dh}{(1-h^2)(1-t^2)}
\le\mathrm{arctanh}\sqrt{1-1/a}\le\tfrac12\log(4a).
$$

Consequently

$$
|E_1|\le 2/\sqrt{ab}+5/a+.6\sqrt b\thinspace \log(4a)/a .
\tag{6}
$$

The sum of (4) and (6) decreases with $a$ and is convex in $\sqrt b$. At $a=256$ and $b=1,160$ it is below .34. This finishes the infinite region.

## 4. The finite rectangle

Write $F=D(a)D(b)$ and $S=F(E_1+E_2)$. We test $F+dS$ on $1\le b\le a\le256$ by interpolation. Each small rectangle has a single direction such that the projections at $d=0$ and $d=2.8$ both stay strictly positive on the entire rectangle. This proves nonvanishing at all intermediate $d$ by linearity.

The four grids in either variable have the following intervals and step sizes.

| Interval | Step $\Delta$ |
|---|---:|
| $[1,2]$ | $1/64$ |
| $[2,4]$ | $1/32$ |
| $[4,8]$ | $1/16$ |
| $[8,256]$ | $1/8$ |

Add 15 nodes on each side. Each grid cell uses degree 31 interpolation at the 32 consecutive nodes centered on its midpoint. We describe the analytic accuracy and the positivity test separately.

### 4.1 Interpolation error

Use complex continuations of the real and imaginary components of $D$ on the right half-plane, with the principal logarithm. For a complex variable $z$ denote the continuations by $D_R,D_I$, and use $D=D_R+iD_I$. Continue $w_z(t)$ by

$$
w_z(t)=\frac{D_I(zt) D_R(z)-D_R(zt)D_I(z)}{\kappa z^2}.
$$

The identities $w_z(1)=0$, $w_z'(1)=-2$ persist by analyticity. We first bound $F+dS$ for either parameter extended from a real node or intermediate point $x$ by $|z-x|\le44\Delta=\rho$, the other parameter staying real. Then $.078<|z|<264$, $x\le258$, $\rho/x\le44/49$ and $\rho\le5.5$.

For $0<l\le1$ the column $(D,D'/2)$ evolves by a constant skew matrix of norm 2 plus an entry $1/z$ on the second diagonal. The same holds for $D_R,D_I$. Along the segment from $xl$ to $zl$, integration of the norm inequality gives an amplification at most $e^{2\rho l} x/(x-\rho)$, since the singular entry integrates to at most $\log(x/(x-\rho))$. By Lemma 1, each of these three functions, denoted by $J$, satisfies

$$
|J(zl)|\le600e^{2\rho l},\qquad
|J'(zl)|\le\min(1200,2\cdot10^5\sqrt l)e^{2\rho l}.
\tag{7}
$$

For the bound with $\sqrt l$, integrate $J''=J'/z-4J$ once along the segment, using the first bound and the initial derivative $3.6\sqrt{xl}$. The resulting bound before the exponential factor is $10(3.6\sqrt{xl}+4\rho l\cdot600)$.

The angular integral in Lemma 1 gives $|f_h(z)|\le h^2 e^{2\rho h}$. From (7), $|w_z|\le 4\cdot10^7 e^{4\rho}$ and $|w_z'|\le1.1\cdot10^9\sqrt t\thinspace e^{4\rho}$. For $t\ge1/2$ using 1200 in (7) gives $|w_z'|\le 6\cdot10^6 e^{4\rho}$ and the differential equation gives $|w_z''|\le2\cdot10^7 e^{4\rho}$, using the cancellation of $z^2$ in $z^2w_z$. Thus

$$
|\psi_z'(t)|\le 4\cdot10^9\sqrt t\thinspace e^{4\rho}.
$$

For $t\le1/2$ differentiate the quotient directly. For $t\ge1/2$ write $w_z(t)/(1-t)=-\int_0^1w_z'(1+s(t-1))\thinspace ds$ before differentiating.

In the integrands for $S$, cancel the $D(a),D(b)$ denominators algebraically. The two terms then are

$$
\frac{D(ah)\psi_b'(t)}{1-h^2},\qquad
\frac{D(a) f_h(a)}{1-h^2}
\left[\frac{bD'(bt)}{1-t^2}+\frac{2tD(bt)}{(1-t^2)^2}\right].
\tag{8}
$$

With at most one parameter complex these are bounded by $2.4\cdot10^{12}e^{4\rho}/\sqrt t$ and $4\cdot10^{10}e^{4\rho}/\sqrt t$ respectively. The bounds justify analyticity and give $|F+dS|\le10^{23}$ throughout the specified disks. The interpolation remainder is at most

$$
10^{23}\frac{(16!)^2}{44^{32}}<.0012
$$

by Cauchy's derivative bound, the product of distances to the nodes and the divided-difference remainder. The bound for complex-valued interpolation follows by projecting onto the direction of the error before applying the real formula. The operator norm of one interpolation on its central cell is below 2 as checked below. Thus consecutive interpolation in both variables costs less than .004.

### 4.2 From samples to full cells

For the exact 32-node cardinal polynomials $L_j$ on nodes $-15,\ldots,16$ write $P$ for interpolation on $[0,1]$ and $B$ for the line through the central samples. The exact fraction calculation in [cardinal.py](cardinal.py) verifies

$$
\Vert P\Vert _\infty<2,\qquad
\Vert P f-B f\Vert _\infty\le.35\max_i|\Delta^2 f_i|.
$$

Here $\Delta^2$ denotes the unscaled centered second difference. The code expands each cardinal polynomial in the Bernstein basis by multiplying $(x-i)=-i(1-x)+(1-i)x$. For the first bound use the largest row sum of absolute coefficients at any Bernstein index.

For the second bound decompose the data into an affine function plus $\sum_i\Delta^2 f_i\thinspace \max(j-i,0)$. The code sums over $i$ the largest absolute Bernstein coefficient of $(P-B)$ applied to the ramp data $\max(j-i,0)$. The bounds follow from nonnegativity and partition of unity.

Let the lower left cell corner be $(a_0,b_0)$. Project onto the complex phase of $F$ at the center. The phase of $D$ changes at speed at most $3.6/1.74$, so at each of the four corners the phase difference for $F$ is at most $.125\cdot3.6/1.74$. Allow also $10^{-6}$ for the difference between each computed corner phase and the exact one. This follows from Section 5.3 since the normalized error is below $10^{-7}$ and $|F|/\sqrt{ab}\ge1.74^2$. Even with this allowance the angle stays below $.26$, its cosine is at least .965 and its absolute sine at most .26. We can project using one exact center phase throughout the cell. A lower bound on the projection of $Z=F+dS$ at a corner divided by $\sqrt{a_0 b_0}$ is therefore

$$
.965\Re Q-.26|\Im Q|,\qquad Q=\frac{Z\overline F}{|F|\sqrt{ab}},
$$

provided this bound is positive. The bilinear interpolant inherits that lower bound. To pass to tensor interpolation expand $P=B+(P-B)$ in each variable. If $M,N,R$ are the largest absolute second differences in each direction and their mixed second difference, each divided by $\sqrt{ab}$ at its central sample, the correction divided by $\sqrt{a_0 b_0}$ is bounded by

$$
1.25\big[.35(M+N)+.35^2 R\big].
$$

The factor accounts for the largest ratio of square-root weights within a stencil. The code in [verify.py](verify.py) restricts to grid pairs with the first interval at or above the second. On the same grid it includes the diagonal cells too. Its mask for second differences permits $b-a\le16(\Delta_a+\Delta_b)$, covering the indices in all required stencils. For corners it permits $b-a\le\max(\Delta_a,\Delta_b)$. The computed difference of projection bound and correction is above 1.7 on all ten grid pairs for both endpoint parameters.

It suffices that the sampled $Z$ be accurate within $.15\sqrt{ab}$. Indeed tensor interpolation magnifies this error by at most $4\cdot1.25$ in normalized units. Thus even after adding the interpolation error, $1.7-.75-.004>0$. The harmless additional rounding of the central projections and second-difference tests is addressed below.

## 5. Accuracy of the samples

The sample parameters, including the padding, are in $[.75,258]$. This section bounds errors after dividing by $\sqrt{ab}$.

### 5.1 Quadrature

Put $h=e^s/(1+e^s)$, $t=1/(1+e^s)$, so $dh=ht\thinspace ds$. The integrand for $S$ becomes

$$
\Phi(s)=
D(ah)\frac{h}{1+h}\psi_b'(t)+
D(a) f_h(a)\frac{bD'(bt)+2tD(bt)/(h(1+t))}{(1+h)(1+t)} .
\tag{9}
$$

We use the equally spaced real nodes $s=j/100$ from $-12$ to 20 with common weight .01.

For a direct estimate of the infinite trapezoidal error use the strip $|\Im s|\le .11$. Let $H,T$ be the values of $h,t$ at $\Re s$. Then $\Re h,\Re t>0$,

$$
H\le|h|\le1.002H,\qquad T\le|t|\le1.002T,\qquad
|h-H|=|t-T|\le.111HT=:\eta.
$$

Indeed $|1+e^s|\ge(1+e^{\Re s})\cos(.055)$, and $|e^{i\Im s}-1|\le.11$. The same argument as in (7), now continuing the argument $xT$ to $xt$, gives

$$
|J(xt)|\le100e^{2x\eta},\qquad
|J'(xt)|\le\min(200,2\cdot10^4\sqrt T)e^{2x\eta}.
$$

The identical estimates hold with $t,T$ replaced by $h,H$. The segment amplification apart from the exponential is at most $1/(1-.111)$. For the bound with $\sqrt T$, integrating once gives a factor at most $(3.6\sqrt{xT}+4x\eta\cdot100)/(1-.111)$. As in (7), $J$ can be either of the component functions or $D$.

These inequalities give $|\psi_b'(t)|\le10^7\sqrt T e^{2b\eta}$. Indeed for $T\le1/2$, differentiate the quotient directly using $|1-t^2|\ge .74$, $|D(b)|\le2\sqrt b$, and the two component derivative bounds. For $T\ge1/2$ use the integral for $w_b(t)/(1-t)$ from Section 4.1. On the segment from $t$ to 1 the same bounds hold with exponential $e^{2b\eta}$ by continuation from the corresponding real segment from $T$ to 1. The differential equation for $w_b$ gives $|w_b''|\le10^5 e^{2b\eta}$ there. Finally $|f_h(a)|\le 2H^2 e^{2a\eta}$ by the angular integral. This bounds (9) by

$$
10^{10} H \sqrt T\thinspace  e^{2(a+b)\eta}\le10^{10} H\sqrt T\thinspace e^{29}.
$$

The integrand is analytic in the strip. For completeness, the bound on the two horizontal integrals gives the infinite trapezoidal error at most

$$
\frac{4\cdot10^{10}e^{29}}{e^{22\pi}-1}<10^{-6}.
$$

Indeed $\int H\sqrt T\thinspace d\Re s=2$. Periodize by summing all translates by .01. The bound gives uniform convergence on a period. For a nonzero Fourier index $n$ shift the integral by $.11i$ toward decay to gain $e^{-22\pi |n|}$, with vanishing ends by the same bound. The Fourier series converges absolutely and equals the continuous periodization by uniqueness. Multiplying its value at zero by .01 and subtracting its constant term times .01 gives the stated geometric sum.

For the omitted samples at $s<-12$, $h<e^{-12}$. By Lemma 1 the first term of (9) divided by $\sqrt{ab}$ is at most $41h$ using $|\psi'|\le2b$ and $|D(ah)|\le1.08$. The second is at most $155h$, using $|f_h|\le h^2$, $|D(a)|/\sqrt a\le2$, $|D(bt)|/\sqrt b\le 2$ and $b|D'(bt)|/\sqrt b\le3.6 b$. The constant 155 is intentionally loose. The geometric sum costs less than .0013.

For $s>20$ one has $t<e^{-20}$. The equation of $\psi$ gives the estimate

$$
|\psi_b'(t)|\le \frac{4b^2 t}{(1-t^2)^2}
\int_t^1\frac{(1-r^2)^2}{r}\thinspace dr
\le 4.1b^2 t\log(1/t)
$$

by integrating the equation in divergence form from 1 and using $|\psi|\le1$. For $0<X\le258e^{-20}$ the wave series gives $|D'(X)|\le 6X(1+|\log X|)$. Use $D'(X)=-4X\sum (H_j-\log X-g-i\kappa/2)(-X^2)^j/j!^2$ and bound the terms $j\ge1$ by geometric series. Thus (9) divided by $\sqrt{ab}$ has magnitude at most $10^5(s+2)e^{-s}$. Integrating this decreasing bound from 20 gives less than .0048. In total the analytic quadrature and truncation errors for $S$ in normalized units are less than .007.

### 5.2 Coefficient construction and wave evaluation

The checker assumes IEEE binary64 round-to-nearest arithmetic for the real operations, standard rounded decimal operations in Python's Decimal, and ordinary double-precision dot products. The grid points in $a,b$ are exact binary fractions. No library evaluation of special functions enters the calculation. The compiler command in grid.py disables contraction of expressions in the wave evaluator. For rounding estimates below use relative error at most $2^{-52}$ per double operation, with absolute error below $10^{-300}$ at subnormal results. For a sum with cancellation apply this to the sum of absolute terms. A chain of $k\le10^5$ ordinary roundings costs at most $(1-2^{-52})^{-k}-1< 2k\thinspace 2^{-52}$ in relative units. For repeated products include all factors with multiplicities.

The function tables in [table.py](table.py) constructs degree-36 Taylor coefficients of $D$ at the centers $X=j/4$, $3\le j\le1040$. For the two initial coefficients it sums the defining expansions in 340-decimal-digit arithmetic, using Horner evaluation with the factorial factors. In its notation $P,U,B,V$ are sums with extra multipliers $1,k,H_k,kH_k$ respectively on $(-X^2)^k/k!^2$. Thus the displayed formulas for $D$ and $D'$ in this section give both initial entries. The truncation is at $n=j+100$. Since $k!\ge(k/e)^k$, the absolute terms at $k>n$ before multipliers are at most $(e/4)^{2k}$. The successive ratios in the original series are at most $1/16$. Even including the multipliers and logarithms, the two tails are smaller than $10^{-26}$, using $k\ge104$ and $H_k\le1+\log k$. The unsigned sums before multipliers are at most $e^{520}$. The degree and all individual multipliers are below $10^5$. Even $10^6$ accumulated decimal rounding factors of size $10^{-339}$ with this majorant cost less than $10^{-90}$.

The remaining coefficients obey

$$
d_{k+2}=-\frac{(k^2-1)d_{k+1}+4X d_k+4d_{k-1}}{X(k+2)(k+1)},\qquad d_{-1}=0,
$$

by the differential equation. Errors in the initial data propagate as solutions of the same homogeneous equation. On the disk of radius .5 around $X$ their state amplification is bounded by $3e$ as in (7), also bounding the effect of those errors on values at distance $1/8$. The extra decimal rounding in the 35 recurrence steps is negligible since the absolute multipliers have sum below 8 at each step and the computed coefficients have magnitude below 60. For the Taylor tail the same disk has $|D|\le500$ by the initial state bound. Cauchy's formula bounds the degree-36 truncation error, including the first derivative, by $500\sum_{k\ge37}8k\thinspace 4^{-k}<10^{-15}$ on the radius $1/8$. These estimates justify the check of the initial data for the energy bound in Lemma 1 without invoking that lemma for the initial data. At the center itself only the defining series is needed.

In [profiles.cpp](profiles.cpp), for $X\ge .625$, the nearest center is selected by binary scaling, with local offset at most $.125+10^{-13}$. The checker tests that the sums of absolute Taylor terms and absolute derivative terms at radius .125 are below 31 and 61 per component. Horner evaluation and conversion to double therefore incur error below $4\cdot10^{-12}$ per component, since the paths use at most 100 rounding factors, including the repeated offset. For smaller $X$, the 16-term expansion after the constant has tail below $10^{-26}$ by the factorial denominators. The rounded input $\log X$ is supplied as a sum of the logarithms of the two factors using the 50-digit calculations in grid.py. Its absolute error is below $3\cdot10^{-14}$. On this range $|\log X|<22$, and the unsigned series with multipliers $1,k,H_k,kH_k$ are each below 2 by direct summation. At most 200 roundings in any path, followed by the final formulas using $\log X$, cost less than $4\cdot10^{-11}$ per component.

The rounded argument differs from the true one by at most $5\cdot10^{-16}X$ from the decimal-to-binary conversion and product. The bounds on $D,D'$ and $D''=D'/X-4D$ show this changes either output by less than $3\cdot10^{-11}$. In what follows allow absolute error $2\cdot10^{-10}$ for each component of the wave or its derivative.

### 5.3 Final error accounting and reproduction

Write $\varepsilon=2\cdot10^{-10}$ for the wave error. At real quadrature nodes the following simple forward-error bounds suffice. The first pair of arrays in profiles.cpp contains the components of $D(ah)h/(1+h)$, the third array contains $f_h(a)$, the fourth contains $\psi_b'(t)$ and the last two contain the components of the last fraction in (9). The arrays are generated on the same grid for either parameter.

With $l=h(1+t)$ and $K=2t/l\le1/h$, the formula in the code for the fourth array evaluates

$$
\frac{\Im\big((bD'(bt)+K D(bt))\overline{D(b)}\big)}{\kappa b^2 l}.
$$

The absolute error divided by $\sqrt b$ is at most $20\varepsilon/h^2$. Indeed the two products in the derivative numerator before multiplying by $b$ contribute at most $2(2+3.6)\sqrt b\thinspace \varepsilon$ plus quadratic error, using $|D(b)|\le2\sqrt b$ and $|D'(bt)|\le3.6\sqrt b$. The products in the value numerator contribute at most $2(2+3)\sqrt b\thinspace \varepsilon$ plus quadratic error. Divide by $\kappa b^{5/2}l$ using $b\ge.75$. The remaining arithmetic, including rounding in $K,l$, has at most 40 operations on a path. Applying the rounding bound to the unsigned expression uses less than one further unit of $\varepsilon/h^2$.
The first pair of arrays after dividing by $\sqrt a$ has magnitude below $3h$ and error below $4h\varepsilon$ in complex norm. The third array has error below $\varepsilon$. The last fraction of (9) divided by $\sqrt b$ has magnitude at most $3.6 b+3/h$ and error below $100\varepsilon/h$. These follow by the same product bounds, using $b\le258$. Also $|\psi_b'|/\sqrt b\le 2\sqrt b$.

Thus the absolute sample error of (9) divided by $\sqrt{ab}$ is bounded by $10^4\varepsilon+500\varepsilon/h$, including the final factor $D(a)$ on the second product and allowing for all quadratic errors. The discrete sum of $.01/h$ is below $1.65\cdot10^5$ by the geometric series, since $1/h=1+e^{-s}$. The total error from these sources is below .018. Summing the arrays by double-precision dot products adds less than .0001. Indeed on replacing all summands by absolute values, $|\psi_b'|/\sqrt b\le2\sqrt b$ and $|f_h(a)|\le h^2$ bound the weighted sums by $10^5$ in normalized units, and fewer than $10^5$ roundings per term suffice. The numerical error of $F$ is below $10^{-7}$ in those units. In total the sampled $F+dS$ has normalized error below $.001+2.8(.007+.018+.0001)<.08$, within the .15 allowance in Section 4.2. This treats the computed samples as interpolation data. The rounding in the tests of those data uses only second differences, magnitudes and arithmetic with denominators bounded away from zero. Their normalized input magnitudes are at most $3\cdot10^5$ by the same unsigned sum bound. Even allowing $10^{-4}$ error in each reported projection margin suffices.

For reproduction use Python 3.10 or newer, assertions enabled, NumPy with ordinary IEEE binary64 products and a C++17 compiler invoked as clang++. Run in this directory with [verify.py](verify.py), [cardinal.py](cardinal.py), [grid.py](grid.py), [table.py](table.py), and [profiles.cpp](profiles.cpp) present.

~~~sh
VECLIB_MAXIMUM_THREADS=1 python3 -B verify.py
~~~

The Python driver builds a temporary shared library to evaluate the profiles. The thread limit is optional on macOS. I ran the check with Python 3.13.5 and NumPy 2.5.5. It reported ten grid pairs. The smallest computed margin was $1.74683$ on pair $(3,3)$ for $d=2.8$. The script asserts that every margin exceeds 1.7. The optional sanity.py compares selected values against mpmath without entering the proof. No sampled points are taken as a substitute for interpolation on the cells.

## 6. Scope of the consequence

By Sections 3–5, $W$ in (2) cannot vanish at a solution of the other limiting equations for any $0\le d\le d_\ast$. Hence the limiting system is empty. By [the limiting argument](../limit/limit.md), at most finitely many $m$ can admit a triple along the deformation. For all larger $m$, [the first-singularity argument](../../../deformation.md) yields positive definiteness up to and including $\lambda$. The conclusion is asymptotic at $\theta=0$ and odd half degrees. It gives no numerical threshold. The nearby-anisotropy conclusion of the earlier work then applies separately at each such half degree with its own existential neighborhood. The open tasks are an effective threshold with coverage of every lower order, or a direct argument for all orders, and the remaining cases of the original conjecture.
