# Certificate for all weights on the radial rectangle

Argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/review.md) passed after corrections. No Lean or Rocq verification.

**Claim.** On $1\le B\le A\le256$, $0\le t\le1$, for $(r,s)=(1,t)$ or $(t,1)$, the expression $\Lambda(t)F+tS$ in [radial equation (1)](radial.md#1-ordering-the-two-arguments) is nonzero.

The calculation uses the [isotropic wave, Taylor table and spatial interpolation estimates](../axis/interior/bessel/exclusion.md). The new feature is interpolation in the weight. The denominators can be small when a weight is near one and one argument of integration approaches the endpoint. Instead of bounding high derivatives in the weight, we compute the error of a chord of a rational function explicitly. This gives an integrable bound right up to weight one.

## 1. Interpolating the weight

For an interval $[u,v]\subset[0,1]$ with $u<v$, choose a constant $m_v\le\Lambda(v)\le\Lambda(t)$ for $t\in[u,v]$. In [the verifier](verify.py), `safe` bounds the subtracted integral in [equation (2)](odd.md#1-rows-of-the-kernels) by upper sums on 2048 equal intervals. In $2vh/[(1+h)^2(1-v(1-h)^2)]$, evaluate $h/(1-v(1-h)^2)$ on the right and $(1+h)^{-2}$ on the left, since the former increases and the latter decreases. The right endpoints and $v$ are dyadic with at most 11 and 20 fractional bits, respectively, so $1-v(1-h)^2$ is exact. The subtraction of $10^{-8}$ from the resulting lower bound more than covers 3000 binary64 roundings of a nonnegative sum below 2. The returned constant itself is used at both endpoints.

Put

$$
M_j(X)=j+(1-j)X,\qquad
R_t(A,B)=\sqrt{AB}\thinspace M_r(A)M_s(B),\qquad
Z_t=m_v F+tS.
$$

The pure term $F$ is affine in $t$ in either order. We will prove that for each spatial cell there is a single complex number $\eta$ of modulus at most $1.00002$ such that, at both $t=u,v$,

$$
\Re(\eta Z_t),\ \Re(\eta F) > .10 R_t(A,B)
\tag{1}
$$

on the cell. It suffices to bound the defect of replacing $tS$ by its chord by $.06 R_v(A,B)$. Indeed $R_t$ is affine, $R_t\ge R_v$, and $(\Lambda(t)-m_v)F$ has nonnegative projection.

For a function of $t$ call its chord minus its value at $t$ the defect. For $0\le q<1$ set $L_x=1-xq$ and

$$
\Phi=\frac{(t-u)(v-t)}{L_u L_t L_v},\qquad
\Xi(q)=\frac{(v-u)^2}{L_u L_v(\sqrt{L_u}+\sqrt{L_v})^2}.
$$

Then $0\le\Phi\le\Xi(q)$ by maximizing the numerator divided by $L_t$. The defects of $t/L_t$ and $t^2/L_t$ are $q\Phi$ and $\Phi$, respectively, by subtraction. Their derivatives in $q$ give the corresponding identities with squared denominators.

Throughout this section $h+l=1$, $J=1-h^2$, $K=1-l^2$. We use $|D(Xh)|\le2\sqrt X$, $|D'(Xh)|\le3.6\sqrt{Xh}$, and

$$
|f_h(A)|\le h^2,\qquad B|f_h(A)|\le A|f_h(A)|\le .8h .
$$

The latter follows by combining the first bound with $.66\sqrt h/A^{3/2}$ and maximizing over $A$. All these estimates apply for the actual radii $A\ge B\ge1$.

### Case 1. The larger argument has the variable weight

Take $(r,s)=(t,1)$, $q=h^2$ and write $V(l)=D(Bl)/K$. The defect integrand is exactly

$$
\Phi\left[h^2 D(Ah)\psi'_1(l)
+\left(D(A)-J\thinspace  A D'(A)/2\right) f_h(A)V'(l)\right].
$$

Write $c=2+1.8J\min(256,1/(1-v))$, using 256 at $v=1$. After division by $R_v$ a majorant is

$$
\Xi(h^2)\left[
h^2\min\left(6l^{1/4}/\sqrt K,\thinspace 8.4\sqrt l/K\right)
+2.88c\thinspace h\sqrt l/K+
4l(2h^2+J\min(1.44h,460.8h^2))/K^2\right].
\tag{2}
$$

Indeed $|\psi'_1|\le\min(2B,4.2\sqrt l/K)$ by [the isotropic bounds](../axis/interior/bessel/exclusion.md#3-bounds-at-infinity), so its ratio to $\sqrt B$ is also bounded by the geometric mean after division. When differentiating $D(Bl)$ use $A/M_v(A)\le\min(256,1/(1-v))$. When differentiating $1/K$ use $1.8A|f_h(A)|\le\min(1.44h,460.8h^2)$, since $A\le256$ and $|f_h(A)|\le h^2$. The quadratic bound compensates for $K^{-2}$ near $h=0$.

### Case 2. The smaller argument has the variable weight

Now $(r,s)=(1,t)$, $q=l^2$. Let $e=w_0-\psi_1$, using the functions of the smaller argument in [the radial proof](radial.md#1-ordering-the-two-arguments). Then

$$
\psi_t=\psi_1+\frac{1-t}{L_t}e,\qquad
e(1)=e'(1)=0 .
$$

The defect of $t(1-t)/L_t$ is $-K\Phi$. Its derivative in $q$ has magnitude at most $2\Phi$ because $0\le K(u/L_u+t/L_t+v/L_v)\le3$. Hence the defect of $t\psi_t'$ has magnitude at most $\Phi(K|e'|+4l|e|)$. The defect of $t(D(Bl)/L_t)'$ has magnitude at most

$$
\Phi\left(l^2 B|D'(Bl)|+p\thinspace |D(Bl)|\right),
\qquad p=2l\left(1+l^2(u/L_u+2v/L_v)\right)
$$

by differentiating $q\Phi$.

Use $E=1$ for $v\le1/2$, $E=\min(16,1/(2\sqrt{v(1-v)}))$ otherwise, including $E=16$ at one. This bounds $\sqrt B/M_v(B)$ for $1\le B\le256$. By the energies in the [radial proof](radial.md#2-large-radii), $|w_0|,|\psi_1|\le1$, both derivatives have magnitude at most $2B$, and $|w_0'|\le2.2B\sqrt l$ by the wave formula. Consequently $|e|\le\min(2,4.2Bh)$ and $|e'|\le\min(4.2B,4.2\sqrt l/K+2.2B\sqrt l)$. After division by $R_v$, a majorant in this case is

$$
\frac{\Xi(l^2)}J\left[
2\left(\min((4.2+2.2 K E)\sqrt l,4.2 E K)+4l\min(2,4.2h E)\right)
+5.76hl^2\sqrt l+4h^2p
\right].
\tag{3}
$$

### Checking the integrals

[secant.py](secant.py) bounds the integrals of (2) and (3). Split $[2^{-128},1/2]$ at each power of two and each of those intervals into 64 equal subintervals. Reflect the partition into the other half. Use upper and lower endpoints of $h,l$ separately in products of positive factors, with $J=l(1+h)$ and $K=h(1+l)$. In $\Xi$ use lower endpoints of $1-q$ via $L_x=(1-x)+x(1-q)$. The grid uses the exact widths in the smaller coordinate even near one.

On the retained intervals only, the code uses $1.44h$ as an upper bound on the last minimum in (2). This looser estimate would give a nonintegrable term at zero. For the omitted tails use the quadratic branch there.

In detail, $\Xi(q)\le1/(1-q)$ since $v-u\le L_u$. Both majorants are bounded by $10^5(h^{-1/2}+l^{-3/4})$. For (2) use $K\ge h$, $J\ge l$, $c\le463$ and the first branch of the first minimum. The three terms are then bounded by $6l^{-3/4}$, $1334l^{-1/2}$ and $4(2+460.8)$, respectively. For (3) use $p\le 2l(1+3/K)$, $E\le16$, the second branch of the first minimum when $h\le1/2$ and the first otherwise. The two tails together cost less than $.0001$. All operations in the retained upper sums use nonnegative values, apart from exact dyadic differences or subtraction from one of a number at most $1/2$. The grid spacings, $u,v$ and their difference are exact. No term approaches binary64 overflow or underflow. Even $10^5$ successive relative errors of $2^{-52}$ have effect below $10^{-9}$, covered by multiplying the sum by $1.000001$.

The routine `generate` uses dyadic weight anchors on a mesh of $2^{-20}$. Its search is only a proposal. It checks the two upper sums on every chosen interval, their combined maximum including the allowances is below $.06$, and the intervals cover $[0,1]$.

## 2. The two spatial variables

At each weight endpoint test $Z_t$ and $F$ on the four [isotropic spatial grids](../axis/interior/bessel/exclusion.md#41-interpolation-error), with intervals $[1,2],[2,4],[4,8],[8,256]$, respective steps $1/64,1/32,1/16,1/8$ and fifteen extra nodes on each side. On each cell use tensor interpolation at 32 successive nodes in each coordinate, centered on that cell. We justify the same absolute error $.004$ for the present functions.

**Analytic bound.** Extend one spatial variable $x$ at a time to $|z-x|\le\rho=44\Delta$, where $\Delta$ is its grid spacing. Then $|z|>.078$, $|z|<264$, $\rho\le5.5$. Continue real and imaginary parts separately in wave products involving a conjugate, as in [the isotropic derivative estimate (7)](../axis/interior/bessel/exclusion.md#41-interpolation-error). With $0<l\le1$, each of $D,D_R,D_I$ obeys

$$
|D(zl)|\le600e^{2\rho l},\qquad
|D'(zl)|\le\min(1200,2\cdot10^5\sqrt l)e^{2\rho l}.
$$

Also $|f_l(z)|\le l^2 e^{2\rho l}$, $|H_s(z)|\le1.6\cdot10^5 e^{2\rho}$. For complex $B=z$ the isotropic estimate gives $|\psi'_1|\le4\cdot10^9\sqrt l\thinspace e^{4\rho}$. The two terms in the determinant defining $w'_0$ give the bound $8\cdot10^7\sqrt l\thinspace  e^{4\rho}$ using the cancellation of $z^2$ from differentiating $D(zl)$ and multiplying by $zD'(z)/2$. In the identity $\psi_s=\psi_1+(1-s)e/K_s$, the contribution of differentiating $w_0,\psi_1$ is a convex combination. The remaining one has magnitude bounded by

$$
\frac{2sl(1-s)}{K_s^2}\thinspace 4.1\cdot10^9(1-l)e^{4\rho}
\le 2.05\cdot10^9\sqrt l\thinspace e^{4\rho}
$$

because $e(1)=0$ and $K_s^2\ge4s(1-s)K$. Thus $|\psi_s'|\le7\cdot10^9\sqrt l\thinspace e^{4\rho}$. For real $B\in[.75,258]$ one can use $10^3\sqrt l$ instead. For $l\ge1/2$ use $2B$, and for smaller $l$ differentiate $w_s/K_s$ using $|\psi_s|\le1$. The wave formula and $|H_s(B)|\le2\sqrt B M_s(B)$ give $|w_s'|\le(7.2/\kappa)\max(B,1)\sqrt l<2.3\max(B,1)\sqrt l$ throughout the padded range.

These estimates give $|Z_t|,|F|\le10^{23}$ on each disk. In detail, use $J_r\ge l$ and $K_s\ge h$ in the integrals. For $B$ complex, $|D(Ah)|\le32$, $|H_r(A)|\le7600$ and the two integrands for $S$ are bounded respectively by

$$
\frac{32\cdot7\cdot10^9}{\sqrt l}e^{4\rho},
\qquad
\frac{7600(264\cdot2\cdot10^5+1200)}{\sqrt l}e^{2\rho}.
$$

For $A$ complex the corresponding bounds are $6\cdot10^5 e^{2\rho}/\sqrt l$ and $1.6\cdot10^5(1.6\cdot10^4)e^{4\rho}/\sqrt l$ by the real wave bounds at $B$. The integrable majorants also justify analyticity. The interpolation remainder in one variable is bounded by $10^{23}(16!)^2/44^{32}<.0012$, by the Cauchy derivative estimate and product of node distances. The operator norm of the central interpolation is below 2 by the [exact cardinal calculation](../axis/interior/bessel/cardinal.py), so the two errors together are below $.004$.

**Projection and interpolation.** The routine `margin` uses the computed normalized phases of $F$ at two opposite spatial corners and the two weight endpoints to select a common direction $\eta$. The only accuracy requirement on this choice is the explicit modulus check. Regard its stored components as fixed real numbers. We now work with the stored complex sample values for either $Z_t$ or $F$. At the four spatial corners, bound their projection $\Re(\eta\thinspace \cdot)$ divided by $R_t$ from below. A positive bound also works for the bilinear interpolant after division by $R_t$ at the lower left corner, since $R_t$ increases in both variables.

To pass from bilinear to tensor interpolation let $M,N,P$ be maxima of absolute second differences in the two directions and the mixed second difference, divided by $R_t$ at each central sample. By the [cardinal estimate](../axis/interior/bessel/exclusion.md#42-from-samples-to-full-cells), verified again by the program, it suffices to subtract

$$
1.6\thinspace [.35(M+N)+.35^2P].
$$

Indeed the linear interpolation error relative to the central polynomial is at most $.35$ times the unscaled second difference bound in either direction. Expand the product of the two interpolation operators as in that reference. Every stencil point has each coordinate at most $1.25$ times the corresponding lower left coordinate. Thus $R_t$ can increase by at most $1.25^2$ because one of $r,s$ is one. Even after multiplication by $|\eta|$ this factor is below $1.6$. All grid pairs with possible $A\ge B$ are tested. The cell mask is $A_0+\Delta_A\ge B_0$ for lower left coordinates. The stencil mask $A\ge B-16(\Delta_A+\Delta_B)$ contains all needed sample centers.

The verifier requires the smallest resulting margin to exceed $.27$. The rounding in these final tests costs below $.0002$, since differences use at most 16 terms, magnitudes and normalizations of inputs of normalized size below $3\cdot10^5$ by Section 3, with positive scale factors and stencil ratios below 2 between neighboring samples. Section 3 bounds the true sample error by $.02 R_t$. The norm of tensor interpolation is below 4, giving a total loss in lower left units of at most $4\cdot1.6\cdot.02$ from the samples and $.0041$ from analytic interpolation. Since $R_t$ increases by a factor at most $(1+1/64)^2$ across one cell,

$$
.27-.0002-4\cdot1.6\cdot.02-.0041>.10(1+1/64)^2 .
$$

This proves (1) once the sample errors are checked.

## 3. The samples

In the integral for $S$, set $h=e^z/(1+e^z)$ and $l=1/(1+e^z)$. Write $W=J/J_r$, $V=K/K_s$. The integrand after this substitution is

$$
\Phi(z)=D(Ah)\frac h{1+h} W\psi_s'(l)
+H_r(A) f_h(A) \frac{WV}{(1+h)(1+l)}
\left(BD'(Bl)+\frac{2sl D(Bl)}{K_s}\right).
\tag{4}
$$

Use the trapezoidal sum with step $.01$ from $-10$ to 24 inclusive.

**Infinite quadrature.** In the strip $|\Im z|\le.11$ let $H,L$ be the real values of $h,l$ at $\Re z$. By [the isotropic strip estimates](../axis/interior/bessel/exclusion.md#51-quadrature), $H\le|h|\le1.002H$, $L\le|l|\le1.002L$, $|l-L|=|h-H|\le.111HL=\delta$. For either wave component and for $D$ itself,

$$
|D(Bl)|\le100e^{2B\delta},\qquad
|D'(Bl)|\le\min(200,2\cdot10^4\sqrt L)e^{2B\delta},
$$

and similarly for $A,h$. Also $|\psi_1'|\le10^7\sqrt L\thinspace e^{2B\delta}$ and $|f_h(A)|\le2H^2e^{2A\delta}$. The same argument on the segment joining $l$ to 1 gives the bound $10^7 e^{2B\delta}$ for $\psi'_1$ there. Indeed each point lies within $(1-\xi)\delta$ of the corresponding real point $(1-\xi)L+\xi$ for $0\le\xi\le1$, so the relative perturbation and the exponential in the wave estimate do not increase. Use the wave formula also for $w'_0$ to obtain a bound $10^6\sqrt L\thinspace e^{2B\delta}$ at $l$ and $10^6 e^{2B\delta}$ on this segment.

Since $|K_s|\ge .75(1-sL^2)$ and $|J_r|\ge.75(1-rH^2)$ by the same perturbation bound, $|W|,|V|\le2$. The identity for $\psi_s$ from Section 1 and $|w_0-\psi_1|\le 1.2\cdot10^7 |1-l| e^{2B\delta}$ now give $|\psi_s'|\le 5\cdot10^7\sqrt L\thinspace  e^{2B\delta}$. For the last term use $(1-s)s(1-L^2)/(1-sL^2)^2\le1/4$. Substitution into (4) gives the analytic bound

$$
|\Phi(z)|\le 10^{12}H\sqrt L\thinspace e^{2(A+B)\delta}
\le10^{12} H\sqrt L\thinspace e^{29}.
$$

Here $|H_r(A)|\le7600$ and $|1+h|,|1+l|\ge1$. The two strip integrals and the same periodization argument as in the [isotropic proof](../axis/interior/bessel/exclusion.md#51-quadrature) give absolute infinite trapezoidal error at most $4\cdot10^{12}e^{29}/(e^{22\pi}-1)<.00002$.

**Omitted real nodes.** From here onward divide errors by $R_t(A,B)$. Every node has $.75\le A,B\le258$, so $R_t\ge .75^2$. We have $|H_r(A)|/(\sqrt A M_r(A))\le2$ and $|D(Ah)|/(\sqrt A M_r(A))\le3.2$ by the wave estimates, with the analogous bounds in the second variable. Indeed for $X\ge.75$ the maximum of $|D(Xl)|/\sqrt X$ over $0\le l\le1$ is at most $2.2$ by splitting at $Xl=1/2$. For $z<-10$, $|D(Ah)|\le1.01$ by integration of $|D'|$, so the first term of (4) is at most $52h$, using $|\psi_s'|\le2B$. The second is at most $2h^2(930+3.2/h)<7h$. The discarded geometric sum therefore costs less than $.0028$.

For $z>24$, integrate the equation for $\psi_s$ in divergence form from 1 to obtain

$$
|\psi_s'(l)|\le\frac{4B^2l}{K_s^2}\int_l^1\frac{(1-sx^2)^2}{x}\thinspace dx
\le4.1 B^2 l\log(1/l).
$$

The endpoint derivative vanishes also for $s<1$. By the wave series $|D'(X)|\le6X(1+|\log X|)$ for $X\le258e^{-24}$. Hence both terms of (4) together cost less than $2\cdot10^5(z+2)e^{-z}$. Summing this decreasing bound from 24 costs less than $.00021$. The total of all quadrature and truncation errors is below $.0032$.

**Wave evaluation and arithmetic.** The [C++ adapter](wave_adapter.cpp) calls the unmodified isotropic wave evaluator. As in [the table proof](../axis/interior/bessel/exclusion.md#52-coefficient-construction-and-wave-evaluation), the grid and logarithms are calculated with 50 decimal digits. The Taylor data are calculated with 340 digits and the verifier repeats the table and cardinal checks. The arguments have relative error at most $5\cdot10^{-16}$ and the logarithm error is below $3\cdot10^{-14}$. The same bound $\epsilon=2\cdot10^{-10}$ per component of $D,D'$ applies. The small-argument branch now has $|\log X|<25$ instead of 22. In the estimate using unsigned series sums below 2 and 200 rounding factors this raises the $4\cdot10^{-11}$ allowance to $5\cdot10^{-11}$ before input error, still within $\epsilon$.

Assume IEEE binary64 round to nearest and ordinary double-precision dot products, as in the isotropic verification. For clarity let $Y=BD'(Bl)+2slD(Bl)/K_s$. The profile in the code uses

$$
\psi_s'=\frac{\Im(Y\overline{H_s(B)})}{\kappa B^2 K_s}.
$$

Use $K_s\ge K=h(1+l)$ and $2sl/K_s\le1/h$. The ratios $W,V$ are formed with positive denominators, using $J=l(1+h)$ and $K=h(1+l)$ instead of subtraction near one. The following bounds include input and ordinary arithmetic errors.

* In units $\sqrt A M_r(A)$, $D(Ah)$ has error below $3\epsilon$ and $H_r(A)$ below $2\epsilon$. The same applies to $B$. The profile $f_h(A)=\Im D(Ah)/(\kappa A^2)$ has error below $\epsilon$.
* In units $\sqrt B M_s(B)$, $|Y|\le930+3.2/h$ and its error is below $35\epsilon/h$. Indeed its raw wave error is at most $1.42(B+1/h)\epsilon$. The other arithmetic uses fewer than 80 rounding factors and the same unsigned magnitude bound.
* In those same units the error in $\psi_s'$ is below $20\epsilon/h^2$. Before ordinary arithmetic, a bound on its numerator error in these units is
$[2\cdot1.42(B+1/h)+2(3.6B\sqrt B+2.2\sqrt B/h)]\epsilon$
apart from quadratic errors. Divide by $\kappa B^2 h$, with $B\ge.75$. The resulting coefficient is below $10/h^2$. Applying 100 rounding factors to the unsigned products costs less than one additional unit of $\epsilon/h^2$.

The true normalized value of $\psi_s'$ is bounded by $2\sqrt B/M_s(B)\le33$. Using the bounds just given in the two products of (4) gives normalized error at most $10^4\epsilon+500\epsilon/h$ per summand, allowing also for evaluating the ratios, for quadratic errors and for multiplication of the profiles. The sum of $.01/h$ over the grid is below $2.4\cdot10^4$, so this contributes less than $.0025$. Even the unsigned dot products with their weights are bounded in sum by $10^5$ in normalized units, using $3.2h\cdot33+2h^2(930+3.2/h)$ for (4) before weighting. With fewer than $10^5$ rounding factors per path, dot products and final assembly add less than $.0001$. The normalized error in $F$ is below $10^{-7}$. Together with the analytic losses this proves the stated $.02$ bound for both sample arrays.

## 4. Reproduction

Use Python 3.10 or newer with NumPy, assertions enabled, IEEE binary64 arithmetic and a C++17 compiler invoked as `clang++`. The checker needs the existing [isotropic directory](../axis/interior/bessel/) for `profiles.cpp`, `table.py` and `cardinal.py`. In the directory containing [verify.py](verify.py), [secant.py](secant.py) and [wave_adapter.cpp](wave_adapter.cpp), run

~~~sh
VECLIB_MAXIMUM_THREADS=1 python3 -B verify.py ../axis/interior/bessel
~~~

The thread limit is optional on macOS. The recorded run used Python 3.13.5, NumPy 2.5.5 and the existing isotropic directory supplied by absolute path. It used 36 weight anchors in each order and printed

~~~text
PASS 70 interval tests, smallest margin 0.283525
~~~

Thus both projected quantities in (1) stay positive after all losses. The chord estimate in Section 1 then proves the claim.
