# A lower bound for the real radial test

Supporting argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). The computation uses the bounded-error model in [sample accuracy](accuracy.md). [Independent agent-assisted review](review.md) passed. No formal verification.

**Proposition 1.** Use the notation of [the radial comparison, Section 1](../limitgap/README.md#1-the-radial-integral). For every $1\le A,B\le513$ and $0<t\le1$, in either indicated order,

$$
tI>-.20 .
$$

We bound the extension before imposing the common-node equations. It matters that the **row** angle $a$ is at least the **column** angle $b$. We use different formulas on the two sides of the diagonal.

Combining this estimate with the comparison at the secular root gives

$$
\frac{Y_N}{1+\rho}\ge 1-.267-.20/.358>0
\qquad (N\ge2^{20}).
$$

Here $\Lambda(t)\ge\Lambda(1)=2/3-(4/9)\log 2>.358$. The [localization](../sharpen/README.md) gives $1<N\sin(A/N),N\sin(B/N)<512$ at a possible triple. The angles divided by $N$ lie in the first quadrant and $N\sin(513/N)>512$. Thus the scaled angles lie inside the rectangle. At a triple we would have $Y_N=0$, a contradiction. This argument leaves the intervening finite orders unchecked.

## 1. Why sample in the logarithm of the odds?

The radial integral contains terms with $1-tl^2$ in their denominators. As $t$ approaches one, their variation in $t$ can concentrate at $l$ near one. Also, a terminal vector changes direction when $1-t$ is comparable to the reciprocal angle. Put

$$
\lambda=(1-t)/t,\qquad p=\log\lambda .
$$

This keeps the singularities a fixed distance from the real axis in $p$. We interpolate in $p$ and the two angles. We use a strip estimate for $p$ and separate disk estimates for the angles. On the resulting grid we only need lower bounds on the samples and upper bounds on some second differences. The grid tests cover all cells intersecting $a\ge b$, including samples on the other side of the diagonal. We keep the indicated formula unchanged across each stencil.

Write $x=h$, $y=l=1-x$, $J=1-x^2$, $K=1-y^2$ and $D=xJ_1(ax)/a$. Write $(H_V,Q_V)=T_c V$ for the two components of the backward transfer at angle $c$. Use $R$ in the row, $C,E$ in the column as in the comparison. If $c$ is the angle carrying the variable weight and $w=\lambda c/2$, then

$$
U=\frac{1+\lambda}{1+w^2}(1,w),\qquad
E=\frac{J_0(b)-w J_1(b)}{1+w^2}(-w,1)
\quad\text{in the first order}.
$$

In the second order $E=(0,J_0(b))$. In the first order $(R,C)=((1,0),U)$ and in the second $(R,C)=(U,(1,0))$. Put $P=K$ in the first order, $P=J$ in the second and let $L=K+\lambda$ in the first, $L=K$ in the second. Then

$$
t I=\int_0^1
\frac{2y}{JK}\frac{P}{P+\lambda}
\left[H_R(x)\frac{Z_E(y)}b+D Z_C(y)\right]\thinspace  dx,\qquad
Z_V(y)=b Q_V(y)/y+2H_V(y)/L .
\tag{1}
$$

For $Z_E$ the large terms cancel. The identity

$$
Z_E(y)/b=b\int_y^1\frac{L(v)}{L(y)}H_E(v)\frac{dv}{v}
\tag{2}
$$

uses $L(v)=1-v^2+\lambda$ or $1-v^2$, respectively. It follows by differentiating $L Z_E$ and using the terminal data. In particular it holds for the complex parameters used below.

## 2. Analytic bounds

Allow the real angles on all stencils, from $49/64$ through $521$. In estimates one parameter at a time may be complex. Use the Euclidean norm also for complex vectors.

**Lemma 2.** The integral in (1) is holomorphic with the following bounds.

* For $|\Im p|\le11/8$ its modulus is below $10^8$.
* If one real angle $c$ varies in a complex disk of radius $r\le \min(16,2c/3)$, the bound is $10^8 e^r$ for a row angle and $10^8 e^{2r}$ for a column angle.

**Proof.** For $v$ in $(0,1]$,

$$
\Vert T_c(v)\Vert \le e^{|\Im c|(1-v)} .
$$

Indeed the diagonal part of the transfer equation has nonnegative real quadratic form and the real rotation is skew-symmetric. Differentiate the squared norm and integrate backwards. The cosine integral for $J_0$, obtained by integrating the exponential series term by term, gives $|J_0(z)|, |J_1(z)|\le e^{|\Im z|}$ by differentiation. The regular solution gives $D=\int_0^x u J_0(au)\thinspace du$, so $|D|\le x^2 e^{x|\Im a|}/2$.

In all cases $\Re\lambda\ge0$, $|P/(P+\lambda)|\le1$, $|L(v)/L(y)|\le1$ for $v\ge y$ and $|1/L(y)|\le 1/K$. Projecting the summands on their common bisector gives $|1+w^2|\ge (1+|w|^2)\cos(\arg w)$. For complex $p$ the cosine exceeds $1/6$. For the angle disks it exceeds $.74$ since the absolute sine of the varied argument is at most $2/3$. In the former case $|c|\ge49/64$, in the latter $|c|\ge49/192$. Using $(1+|\lambda|)/\sqrt{1+|w|^2}\le\sqrt{1+4/|c|^2}$ gives $\Vert R\Vert ,\Vert C\Vert \le30$, $\Vert E\Vert \le10 e^{|\Im b|}$.

Write $M=-\log y$. Equation (2) bounds $|Z_E/b|$ by $5500 M e^{2|\Im b|}$. Integrating $(Q_C(v)/v)'=-bH_C(v)/v$ bounds $|Z_C|$ by

$$
30\left(550(1+550 M)+2/x\right)e^{|\Im b|}.
$$

Insert the bounds in (1), use $2y/(JK)\le 2/x$ and $\int_0^1 M\thinspace dx/x=\pi^2/6<2$. The bound is below $10^8 e^{|\Im a|+2|\Im b|}$. These integrable majorants also prove holomorphy by integration since the solutions at each positive argument depend holomorphically on the angle. $\square$

**Lemma 3.** For real angles in the stencil range, replacing $p<-54$ by $-54$ changes (1) by less than $.004$. This includes $t=1$ by continuity. For $p\ge27$ the absolute value is below $.001$.

**Proof.** For large $p$ the factor $P/(P+\lambda)$ saves $e^{-27}$ in the preceding estimates. For the other end, first omit $x<\eta$ or $y<\eta$, where $\eta=e^{-24}$. For real data $\Vert U\Vert \le3$ and $\Vert E\Vert \le1$ by $J_0^2+J_1^2\le1$ (differentiate using the regular system). Thus the absolute integrand is at most

$$
\frac2x\left(3\cdot522 M+\frac{3x^2}2(522(1+522M)+2/x)\right).
$$

On the left use $M\le2x$ and on the right integrate $M$ exactly, obtaining less than $.001$ for the two tails combined. In the remaining interval the integral is holomorphic in $|\lambda|\le\eta/2$ and bounded there by $10^8$. Indeed the two ratios involving $P,L$ cost at most 2 and 3, respectively, and $1/|L|\le2/K$. Here $\Vert U\Vert ,\Vert E\Vert <2$ by the size of $\lambda$. Use the same integration as in Lemma 2. Hence the change between any $\lambda\in[0,e^{-54}]$ and $e^{-54}$ there costs at most $2\cdot10^8(2e^{-30})/(1-2e^{-30})$ by Cauchy's estimate on the Taylor coefficients. Restoring the tails at both parameters proves the lemma. $\square$

## 3. Interpolation on overlapping stencils

Use a uniform grid in each coordinate within each block. The row mesh begins at $1/64$ on $[1,2]$, doubles with each doubling of the angle and stays at $1/2$ from 32 to 513. The column mesh stops growing at $1/4$ from 16 on. In $p$ use step $1/8$ on $[-54,27]$. In each block extend every mesh 15 steps on both sides. For an interval between consecutive nodes interpolate at the 32 nodes from $-15$ through 16 in units of the mesh from the left endpoint.

**Lemma 4.** On any central interval the interpolation error in either angle is below $10^{-6}$ and in $p$ below $.001$.

**Proof.** In either angle take a circle of radius 32 mesh steps about any point between the extreme stencil nodes. This fits Lemma 2 since the smallest stencil angle is at least 49 steps. Cauchy's derivative estimate and the real interpolation remainder bound the error by

$$
10^8 e^{16}\frac{(16!)^2}{32^{32}}<10^{-6}.
$$

Indeed the product of the distances to the nodes in mesh units is at most $(16!)^2$ by bounding the 16 distances on either side separately.

In $p$ use the rescaled variable with origin at the interval midpoint. Put $\omega(z)=\prod_{j=0}^{15}(z^2-(j+1/2)^2)$. The error at $|u|\le1/2$ is the contour integral divided by $2\pi i$ of the rescaled function times $\omega(u)/((z-u)\omega(z))$ around the rectangle with vertices $\pm32\pm11 i$. This follows by residues, or by continuity at a node. Its length is 172 and $|z-u|\ge11$. On either horizontal side the 32 horizontal distances to the nodes, sorted in increasing order, are at least $0,1/2,\ldots,31/2$ since the nodes are one unit apart. On either vertical side each distance to a node is at least $16.5$. Thus

$$
\left|\frac{\omega(u)}{\omega(z)}\right|
\le \frac{\prod_{j=0}^{15}(j+1/2)^2}
{\min\left(16.5^{32},\prod_{i=0}^{31}\sqrt{121+i^2/4}\right)}<4\cdot10^{-12}.
$$

Lemma 2 gives the asserted error after multiplication by $10^8\cdot172/(22\pi)$. $\square$

**Lemma 5.** On the central interval the norm of each interpolation operator is below 2. Its difference from ordinary linear interpolation is bounded by $.35$ times the largest absolute second difference of the data in the stencil.

This is the [cardinal estimate](../../axis/interior/bessel/exclusion.md#42-from-samples-to-full-cells). For convenience, write the data as an affine sequence plus the sum over interior nodes $i$ of the second difference at $i$ times the sequence $\max(j-i,0)$ at nodes $j$. The difference of the two interpolations kills the affine part. Expand the interpolants of the remaining sequences and the cardinal polynomials in the Bernstein basis of degree 31. Nonnegativity and partition of unity bound the norm by the maximum row sum of the absolute cardinal coefficients. They bound the second-difference constant by the sum over $i$ of the maximum absolute Bernstein coefficient for each difference of interpolations. The [rational calculation](../../axis/interior/bessel/cardinal.py) gives the stated bounds.

## 4. The test on the samples

The [calculation](certify.py) uses the following five nonnegative bounds in each order.

* $d$ bounds the negative part at every angular cell corner and every sampled weight. Each covered cell intersects $a\ge b$.
* $M,N$ bound the absolute second differences in the row and column directions on the angular stencils. $B_2$ bounds the absolute mixed second difference (two differences in each direction).
* $W$ bounds the absolute second differences in $p$ throughout the same angular stencils.

If the angular meshes are $u,v$, each corner of such a cell has $a+u+v\ge b$. Every point in its stencil has $a+16(u+v)\ge b$. The tests use these inequalities as masks. They skip a pair of blocks only if the top row angle lies below the bottom column angle before extension.

By Lemma 5, applied in $p$ first, we can replace the polynomial in $p$ by its linear interpolant at a cost of at most $.35 W$ before the two angular interpolations. Those two operators multiply this bound by at most four. At each central weight expand each angular interpolation into the sum of linear interpolation and its correction. The linear part in both angles is a convex combination of the four corner values. The correction in one direction costs at most $.35$ times the appropriate second-difference bound, and the product of the two corrections costs at most $.35^2 B_2$ by applying Lemma 5 twice. Thus the interpolated value on the computed samples is at least the negative of

$$
d+.35(M+N)+.35^2 B_2+1.4W .
\tag{3}
$$

We require (3) below $.15$ in both orders. The [sample error bound](accuracy.md) is $.004$, including the stated arithmetic assumptions. Thus replacing the samples by exact ones costs at most $.032$ by the three norm bounds. The last arithmetic in (3) costs less than $.0001$. The samples have modulus below 100 by the running assertion, the differences involve at most 16 signed terms with repetition, and maxima use comparisons. The error of tensor interpolation on the exact data is below $.0041$ by Lemmas 4 and 5, expanding the error in the two angles first and then the logarithmic variable. Including Lemma 3, the total lower bound is

$$
-(.15+.032+.0001+.0041+.004)>-.20.
$$

This proves Proposition 1 subject to the reported sample checks. $\square$
