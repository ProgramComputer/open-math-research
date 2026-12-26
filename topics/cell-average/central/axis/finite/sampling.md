# A finite polynomial sampling criterion

This is a sufficient test derived from [the real projection](projection.md). It has not been run over an interval of degrees. Its purpose is to give a bounded cost per finite degree once a feasible uniform threshold is known. The uniform threshold remains open.

## Polynomial evaluation without logarithms

Use the notation of the projection. Let $t=X^2$, $s=1-t$. In Lemma 1 of that proof write the top row of the transfer from $2i$ to $2m$ as $(\theta_i,X\sqrt{s}\thinspace J_i)$. The rows can all be computed by

$$
\begin{aligned}
\theta_m&=1,\quad J_m=0,\qquad
p_i=(2i-1)/(2i),\quad
r_i=\begin{cases}(2i-2)/(2i-1)& i>1,\\
1&i=1,\end{cases}\\
\theta_{i-1}&=(t-p_i s)\theta_i+(1+p_i)ts J_i,\\
J_{i-1}&=r_i[-(1+p_i)\theta_i+(p_i t-s)J_i],\\
D_i&=\frac{\theta_i-(z-C_i)s J_i/\max(1,2i)}{z-B_{i-1}} .
\end{aligned}
$$

These are two adjacent transfers at a time. They retain their values at $X=0,1$ by polynomial continuity. Thus no logarithm, square root, or limiting division by $X$ is needed. With Python 3.10 or later and assertions enabled run

~~~sh
python3 -B projection-check.py
~~~

The [exact comparison](projection-check.py) uses an independent direct recurrence for the two Legendre solutions and checks 115 sets of coefficients at rational inputs. This also checks the scalar upper bound used in the worked example below.

The double sum $K$ can be evaluated in linear time per point. For each $l$ take $r=m-l$ and sum the four terms in

$$
A_r
\left[
W_l(x)c_r(y) S_1
-W_l(x) H_r(y) S_2
-D_l(x)c_r(y) S_3
+D_l(x)H_r(y) S_4
\right]
$$

with $(S_1,S_2,S_3,S_4)$ the partial sums for $1\le i<l$ of

$$
R_i(D_i(x)\xi_j(y), D_i(x)W_j(y), W_i(x)\xi_j(y), W_i(x)W_j(y)).
$$

Compute the four partial sums incrementally. Multiply (1) in the projection note by the denominator $H(y)$, using the product $H(y)\widetilde W_i$ directly. Normalize the resulting test by $2m$ and denote it by $G$. This removes the denominator involving $x,y$ and keeps the value 1 at $\delta=0$, where $A_m=1$ is defined by continuity.

## A dimension bound independent of degree for the third variable

For $m\ge8$, let $0<d\le4$ with $\lambda-M\le d$. Parametrize the test using angles in $[0,\pi]$.

$$
x=\cos(\theta/2),\quad y=x\cos(\phi/2),\quad
\delta=\tfrac d2(1+\cos\psi).
$$

The first two trigonometric degrees of $G$ are at most $5m,3m$ by the projection proof. **For the last variable, degree 36 suffices up to a uniform error below $10^{-6}$.** This approximation is only used to justify a sampling inequality, so the approximating coefficients need never be computed.

Indeed extend $z$ into $|\delta-d/2|\le m$. Every gap $z-C_i$ for $i<m$ and $z-B_j$ for $j<m$ has magnitude at least $m$, and $2m^2\le|z|\le3m^2$. Use $R_i=2i A_i-2j A_j$, including the removable endpoint conventions. All expressions composing $G$ are analytic there. For fixed real $X\in[0,1]$, Lemma 1 gives $|\theta_i|\le1$, $|s J_i|\le 2m$ since $|\sin(2k\arccos X)|\le 2k X$. Hence $|D_i|\le 7m$ by $|(z-C_i)/(z-B_{i-1})|\le1+2i/m$. The following coarse bounds hold in that disk.

$$
\begin{aligned}
|A_i|&\le8m^2,\quad |R_i|\le32m^3,\quad
|W_i|\le3m,\quad |H_i|\le4,\quad |G_{rj}|\le25m^3,\\
|q|&\le72m^6,\quad |H(y)|\le400m^5,\quad
|H(y)\widetilde W_i|\le1800m^6,\\
|A|&\le700m^6,\quad |BH(y)|\le6\cdot10^4m^9,\quad |E|\le 200m^5,\\
|J|&\le2800m^8,\qquad |K|\le 2.7\cdot10^5m^{12}.
\end{aligned}
$$

For the first line use $|z-C_i|\ge M-C_{m-1}-m=3m-1\ge 23m/8$ for $i<m$, $|\delta|\le1.25m$, the gap estimates and $|c_i|\le C_i\le3m^2$ for real arguments. The second uses $|\alpha_i|\le4$ and the formula clearing the denominator. The last two lines follow by counting at most $m$ summands for a single sum and at most $m^2$ for a double sum in (1), with $|\gamma|\le 1/m$. Therefore $|G|\le10^8 m^{16}$.

Writing $\cos\psi=(w+1/w)/2$, the annulus $1/(m-1)\le|w|\le m-1$ lies in that disk since $(m-1)+1/(m-1)<m$. Cauchy's formula for Laurent coefficients bounds the tail beyond modes $\pm36$ by

$$
\frac{2\cdot10^8m^{16}(m-1)^{-37}}{1-1/(m-1)}<10^{-6}.
$$

Every retained coefficient is still a trigonometric polynomial in the first two angles with the same two degree bounds.

## A grid certificate

Write $n=(5m,3m,36)$. Take the product of equally spaced grids $j\pi/N_i$, $0\le j\le N_i$ for each angle. Set $\epsilon=10^{-6}$ and let

$$
R=\prod_{i=1}^3(1-\pi^2 n_i^2/(8N_i^2)).
$$

Require all three factors to be positive. Suppose verified pointwise bounds on the computed grid give $|G-c|\le r$. Then **$c>(r+\epsilon)/R+\epsilon$ implies positivity everywhere.**

For a real trigonometric polynomial $p$ of degree $n$ the derivative bound $\Vert p'\Vert _\infty\le n\Vert p\Vert _\infty$ follows by comparison with a sinusoid of degree $n$. If it failed at a point choose a sinusoid of amplitude slightly above $\Vert p\Vert _\infty$ with the same value there and derivative of the same sign and smaller magnitude. Its extrema force at least one zero of the difference in every intervening interval and the interval containing this point forces at least three, impossible by the degree. Apply the bound twice. At a point of maximum absolute value the first derivative vanishes. Taylor's inequality at the nearest grid point loses at most $\pi^2 n^2/(8N^2)$ times the supremum norm. Evenness extends the grid to the full circle. Apply the argument in each variable to the truncated polynomial minus $c$, paying for truncation before and after.

The important cost is that all modes of the third variable needed for this test are bounded independently of $m$. Taking $N_i$ fixed multiples of the degree bounds gives $O(m^2)$ points per degree and $O(m^3)$ arithmetic with the partial sums above. This cost still depends on the grid margins. A practical checker needs directed bounds for arithmetic errors at each point or a separate forward-error proof. The worked example below includes the arithmetic check at one order. No bound on the greatest $m$ that needs to be checked is available.

## A worked certificate at $m=9$

This is a test of the polynomial method through the full deformation, beyond the first eight orders of the earlier quotient computation. The code certifies the grid including its arithmetic errors, conditional only on the ordinary IEEE binary64 assumptions below. The passage from the grid to the continuum uses the preceding mathematical argument. The [independent agent-assisted review](review/projection-review.md) checked both components and certified the same grid again using integer intervals. Neither component has Lean or Rocq coverage.

For $m=9$ take $d=3$. Direct substitution in the scalar equation gives

$$
\sum_i r_i(M+3)=\frac{2134519580090816333}{2200327783907451408}<1 .
$$

By monotonicity this covers the whole required deformation. Choose $c=2.3125$, $r=1.966$, $(N_1,N_2,N_3)=(225,135,180)$. Since all three ratios $N_i/n_i$ are 5,

$$
\frac{1.966001}{(1-\pi^2/200)^3}+.000001 <2.29<c.
$$

For reproduction use a C++17 compiler with IEEE binary64 round-to-nearest, gradual underflow and no reassociation or contraction of floating-point operations. Leave assertions enabled and do not redefine the grid scale. In the directory containing [grid.cpp](grid.cpp) run

~~~sh
clang++ -std=c++17 -ffp-contract=off -O3 grid.cpp -o grid-run
./grid-run
~~~

The expected output begins with `PASS m=9 N=(225,135,180)`. My run reported maximum distance plus radius $1.93166316099$, grid range $[.380836839014,4.20077752566]$ before rounding the displayed endpoints, and maximum radius $2.380711\cdot10^{-7}$. There are 5,563,216 points. The only use of the printed diagnostics is to identify the run. The check itself requires every distance plus radius to be below 1.965, leaving a margin larger than .0009 in the final comparison with $r$.

Here are the implementation details.

**1.** A ball with entries $a,r$ represents the closed interval from $a-r$ to $a+r$. The four operations use the usual midpoint $t$ in binary64 and radius

$$
(s+4\cdot10^{-16}|t|)(1+10^{-12})+10^{-280}.
$$

In exact arithmetic before the midpoint rounding, $s$ is the sum of the radii for addition or subtraction. For multiplying balls $(a,r),(b,q)$ it is $r(|b|+q)+|a|q$. For division it is $(r+|a/b|q)/(b-q)$ with $b>2q$, as checked in the code. The formulas follow by expanding the product and by subtracting $a/b$ in the quotient. For midpoint rounding use $2^{-52}|t|+10^{-307}$ as an upper bound. In $s$ the code also uses the rounded $t$ in place of $a/b$. Fewer than 20 rounding factors enter any positive term of a radius, including this replacement and rounding the scale itself, with a single denominator subtraction costing at most two factors. Thus their combined lower relative factor exceeds $1-10^{-14}$. The factor $1+10^{-12}$ covers these losses, including rounding the final sum. The absolute padding covers underflow. For detail, every division here has midpoint denominator greater than $1/2$ by construction, and midpoints and radii in one operation are less than $10^{20}$ in magnitude as also checked by the evaluator. A subnormal error in forming a radius therefore contributes less than $10^{-285}$ even if multiplied by a remaining operand. The padding more than covers the sum of these errors.
**2.** The only transcendental input is the grid cosine. The starting ball for $\pi$ uses the displayed binary64 decimal with radius $10^{-15}$. This inclusion follows for example from the first 14 terms in each alternating series in $16\arctan(1/5)-4\arctan(1/239)$, bounding the remainders by the next terms. After reflection the cosine argument lies in $[0,\pi/2]$. The degree-30 even Taylor polynomial has remainder bounded by $1.571^{32}/32!<10^{-26}$, included explicitly.
**3.** The code constructs $x,y,\delta$ from the grid. The `Geometry` constructor computes the two-step transfer and the ordinary Legendre recurrence, accumulating $c_i$ and $P_{2i-1}'$ via their Legendre expansions. The `Coef` constructor uses $R_i=2iA_i-2(m-i)A_{m-i}$. In `point`, the letters `W` and `V` are $W_i(x),W_i(y)$, and `X` is $\xi_i(y)$. The values `T` and `Xend` use the exchange identity at $(x,y)$ and $(1,y)$. The expression `h*B0-T*B1` is the product $H(y)B$ after clearing the denominator. The partial sums above give $K$.
**4.** If the comparison succeeds on every point, the preceding sampling inequality proves $G>0$ throughout the box. By projection this excludes the interior triples. The independently reviewed [axis argument](../axis.md) excludes the remaining triples. The [deformation](../../deformation.md) then implies positive definiteness through $z=\lambda$. This gives the square-ratio result at equal weights for $n=17$, namely $k=34,35$.

This single example demonstrates the proof method. Costs and conditioning at much larger degrees need separate evaluation. Raw interval propagation in the ordinary Legendre recurrence can grow exponentially with degree, so a larger check should use a norm-preserving transfer with a separate vector error bound.
