# Accuracy of the radial samples

The goal here is an absolute error below $.004$ for each computed integral in the [interpolation argument](radial.md). First we bound the error of a quadrature rule applied to the exact functions. Then we prove error bounds for the entries of the two matrix products, using contractive differential equations. Finally we propagate these errors through the arithmetic.

## 1. A quadrature independent of the weight

Use [equations (1) and (2)](radial.md#1-why-sample-in-the-logarithm-of-the-odds) with real sampled parameters. Put $x=e^z/(1+e^z)$, $y=1/(1+e^z)$, so $dx=xy\thinspace dz$. The transformed integrand is

$$
F(z)=\frac{2y}{(1+x)(1+y)}\frac{P}{P+\lambda}
\left[H_R(x) Z_E(y)/b+D Z_C(y)\right].
$$

The trapezoidal nodes are $z=j/100$ for $-1500\le j\le2600$, including both ends with full weights.

**Lemma 1.** The quadrature error on exact values is below $.0012$.

**Proof.** Take $|\Im z|\le .11$, and write $X,Y$ for $x,y$ at $\Re z$. Then $|x|,|y|$ are at most $1.002$ times $X,Y$, respectively, since the denominator after dividing by $1+e^{\Re z}$ has modulus at least $\cos(.055)$. Also $|x-X|=|y-Y|\le .111 XY=\delta$ by direct subtraction. In particular $|K-(1-Y^2)|\le .224(1-Y^2)$ and likewise for $J$. These inequalities keep all denominators nonzero and $\Re P>0$.

Continue the backward transfer from a real argument $Y$ to $y$ along the segment. The additional norm factor is at most $\exp(b\delta+\delta/(.889 Y))\le1.14 e^{b\delta}$ by the differential equation. This estimate also holds at corresponding points on the segment from $y$ to 1, since their distances to the real points are smaller and the real points are larger. The same estimate with $a$ holds in the row. On the column segment $|L(v)/L(y)|<2$, since its real counterpart is at most one and the relative perturbations are below $.224$. Hence (2) and integration of $(Q_C(v)/v)'=-bH_C(v)/v$ give, writing $M=-\log Y$,

$$
|Z_E/b|\le 4bM e^{b\delta},\qquad
|Z_C|\le (2000(1+1044 M)+10/X)e^{b\delta}.
$$

Here the integral of $|dv/v|$ is below $1.2 M$, by comparing the length element with that on the real segment. Use $\Vert R\Vert ,\Vert C\Vert \le3$, $\Vert E\Vert \le1$ as before, $|D|\le .51 X^2 e^{a\delta}$ by its integral, and $(a+b)\delta<29$. We get a holomorphic function bounded by $10^8 e^{29}Y(X+M)$ on the strip.

The integral of $Y(X+M)$ on either boundary is $1+\pi^2/6<3$ by changing variables to $X$. Periodize $F$ with period $.01$, multiplying the sum by $.01$. The decay just proved gives uniform convergence on a fundamental rectangle. The constant coefficient is the desired integral. By shifting the contour to the appropriate boundary, the coefficient at any nonzero integer $j$ is bounded by $3\cdot10^8 e^{29-22\pi |j|}$. Thus the error of the infinite sum at zero is at most $6\cdot10^8 e^{29}/(e^{22\pi}-1)<10^{-8}$.

On the real line use the majorant from Lemma 3 of the interpolation argument multiplied by $xy$. It gives $|F(z)|\le3150e^z$ for $z<-15$, using $M\le x/y$. For $z>26$ it gives $|F(z)|\le10^6 (z+2)e^{-z}$ since $M\le z+1$. These two discarded sums with weight $.01$ are at most the corresponding integrals from the last retained node, in total at most $3150 e^{-15}+29\cdot10^6 e^{-26}<.00112$. This proves Lemma 1. $\square$

## 2. Evaluating transfers in fixed point

[The C++ evaluator](state.cpp) evolves both columns of each transfer backwards. It evolves $(J_0(cv),J_1(cv))$ forwards, so that both computations have contractive exact evolution. This keeps the global error within the sum of the local errors. The code uses integers with unit $u=2^{-60}$. Write $\sigma=1$ for the backward problem and $\sigma=-1$ for the forward one. From a positive rounded argument $v$ to $v+\Delta$, use the variable $\xi$ running from zero to one. Put $d=c\Delta$, $r=\Delta/v$. Then

$$
A'=\sigma d B,\qquad
B'=\sigma\left(\frac{r B}{1+r\xi}-d A\right).
$$

For the Taylor coefficients at zero this gives, with $A_{-1}=0$,

$$
\begin{aligned}
(j+1)A_{j+1}&=\sigma d B_j,\\
(j+1)B_{j+1}&=(\sigma-j)r B_j-\sigma d(A_j+r A_{j-1}).
\end{aligned}
$$

The calculator sums through degree 32. It uses the logistic points for indices $-2700$ through $2700$ and appends the exact endpoint 1. It uses the symmetry $y(j)=x(-j)$ for the other coordinate.

**Lemma 2.** The terminal $J_0,J_1$ entries and both transfer columns have error at most $2\cdot10^{-12}$ per component. The entries for $D$ have error at most $3\cdot10^{-12}$.

**Proof.** The logistic points are calculated with 60 significant decimal digits and rounded to within one unit $u$. The stored values of $d,r$ have errors below $u$ relative to the exact parameters for the rounded endpoints, in **absolute** units. The frequency is an exact multiple of $1/64$. Step comparisons in the code give $|d|\le1.321$, $|r|\le.0111$ including these errors. In fact $\max|\Delta|\le.0025+2u$ by the logistic derivative, and consecutive logistic values have ratio between $e^{-.01}$ and $e^{.01}$. Even the smallest value exceeds $10^{-12}$. Thus we can use $1.32,.011$ also for the exact bounds.

In one step start at the computed initial vector, of norm at most $1.43$ by the running tests. On $|\xi|\le8$ the exact solution has norm at most $1.43\exp(8(1.32+.011/(1-.088)))$. By Cauchy's estimate the degree-32 remainder at one is below $2\cdot10^{-25}$.

Measure each coefficient error in units of $u$, using a common bound $e_j$ for both components. Set $e_{-1}=e_0=0$. The following recurrence suffices for $1\le i\le32$:

$$
e_i=(.011+1.32/i)e_{i-1}+(.015/i)e_{i-2}+4+14/i.
$$

Indeed the exact update propagates previous errors with the two indicated coefficients. Each computed coefficient is below 3 in absolute value by the assertions. In the numerator the term $(\sigma-j)r B_j$ costs at most $3i+1$ from parameter error and rounding. The single product $dA_j$ costs at most 4, the nested product $d(r A_{j-1})$ at most $1.32\cdot4+.011\cdot3+1<7$. Division costs one additional unit.

The sum of the $e_i$ is below 236 by substitution. To check integer ranges, products before shifts have magnitude below $5\cdot2^{120}$, including the product with $\sigma-j$. The numerator after shifts has magnitude below $5.2\cdot2^{60}$. To bound partial sums of coefficients use the scalar majorant

$$
1.43\exp(1.32\thinspace z)\thinspace (1-.011 z)^{-1}.
$$

It majorizes the series of norms by the differential equation with absolute coefficients, and its value at one is below 6. Thus all partial sums fit, including coefficient errors. These bounds apply inductively with the checked initial and coefficient bounds. Signed 64-bit accumulators and signed 128-bit products suffice.

The forward initial vector $(1,cv/2)$ with its second component truncated costs less than $10^{-17}$ at $v<4\cdot10^{-12}$ by the alternating series. The backward initial data are exact. At most 5401 contractive steps give total error below $1.6\cdot10^{-12}$ using $\sqrt2(236u+2\cdot10^{-25})$ per step. Moving from a rounded node to the exact one changes each component by less than $2\cdot10^{-14}$. For the regular solution use the cosine integral and its derivatives. For a transfer use $|Q(v)/v|\le1+522\log(1/v)$ and the differential system. Binary64 conversion and forming $D=xJ_1(ax)/a$ now give the claim, since $a\ge49/64$. $\square$

## 3. Propagation through the sampled formula

Assume ordinary IEEE binary64 arithmetic with rounding to nearest, including fused multiply-add if used, and dot products evaluated by summing the indicated products in any order, without low-precision substitution or fast matrix multiplication identities. Use correctly rounded decimal exponentials as supplied by Python's `Decimal`. We state the arithmetic assumptions because the calculation is not an integer-only proof. Exponents outside the normal range near zero can equivalently be allowed an absolute error $10^{-300}$ per operation, negligible in the estimates below.

Write

$$
g=\frac{.02}{(1+x)(1+y)}\frac{P}{P+\lambda},\qquad d_0=\frac{2y}{L}.
$$

Multiplying out the [two factorizations](panels.py) gives the trapezoidal sum

$$
\sum_j g\left[H_R(x)(Q_E(y)+d_0 H_E(y)/b)
+D(b Q_C(y)+d_0 H_C(y))\right].
\tag{3}
$$

This moves $y$ inside the column factors and avoids division by the smallest values of $y$. With $g\le.02$ and $d_0\le 2e^{-z}$,

$$
\sum g<83,\qquad
\sum g d_0\le .04 e^{15}/(1-e^{-.01})<1.32\cdot10^7.
\tag{4}
$$

For now consider just the input errors from Lemma 2. Each matrix row of the transfer has norm error below $3\cdot10^{-12}$. The terminal $E$ has error at most $3\cdot10^{-12}$ since the map taking $(J_0,J_1)$ to $E$ has operator norm at most one. Hence each $H_R,H_C,Q_C$ has error at most $10^{-11}$, each $H_E,Q_E$ at most $7\cdot10^{-12}$. Since $|D|\le1/2$, the resulting absolute error is below

$$
\sum_j g\left[4\cdot10^{-11}(1+1.31 d_0)+1.6\cdot10^{-11}(522+d_0)\right]<.001
$$

by (4), including products of errors.

To bound the remaining arithmetic, keep the rounded profiles fixed. The logistic coordinates and positive $\lambda$ have relative errors below $5\cdot10^{-16}$ since they are formed separately in decimal before binary conversion. All denominators in `factors` use sums and products of positive quantities. Bound rounding in the signed numerators by expanding into products of individual entries and summing absolute values. Under this expansion a bound for the sum of absolute products at each node, including $g$, is

$$
g\left[8(1+1.31d_0)+4(522+d_0)\right].
$$

Indeed replacing signed terminal entries and transfer rows by absolute values preserves their Euclidean norms. In the first order even $(|p|+w|q|)/\sqrt{1+w^2}\le1.001$ for the rounded terminal Bessel entries $p,q$. This justifies the bound in the presence of cancellation.

Each product accumulates at most 5000 rounding factors of size $1+\epsilon$ or their reciprocals with $|\epsilon|\le2^{-53}$. For example, count five for each input conversion, at most 20 for $K,J,1+w^2$ individually, 50 for each of $g,d_0,U$ and the positive normalization of $E$, then fewer than 100 for remaining numerator factors before the dot products. A rounded positive sum inherits the larger relative error of its inputs before its own rounding. Each dot product contributes at most 4102 factors. Thus the error is below $10^{-12}$ times the displayed absolute sum over the nodes, less than $.0002$ by (4). Combining this with Lemma 1 and the profile errors gives an absolute error below $.004$, as used in the interpolation argument.

**Alternative evaluation.** In [the direct implementation](plain.cpp), each output element accumulates the two products as one dot product of length $2\cdot4101=8202$. The [wrapper](plain.py) pads the left and right row counts to multiples of eight and sixteen respectively, and transposes the right factor in groups of sixteen. Each worker has its own output rows. Thus in this variant use 8203 rounding factors for the product and 9000 overall. Since $9000/(2^{53}-9000)<10^{-12}$, the bound is unchanged.
