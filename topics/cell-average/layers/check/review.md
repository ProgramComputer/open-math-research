# Independent check of the first extension layer

**Agent-assisted mathematical review, 26 December 2026. Pass for Theorem 1.** For every $n=2m-1\ge3$ at equal weights, the product form on the filtration of the quotient through degree $n+1$ is positive definite. The new graded piece has dimension $n-2$. I found no substantive sign, range or hypothesis error. I checked the argument against the original definitions and recomputed the finite polynomial certificates by integer interpolation. No Lean or Rocq verification is claimed.

[Cui, Ding and Wu, Conjecture 3.2, v1, printed p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) asks for equality of the nonnegative-polynomial and square infima and attainment by a nonzero square. It includes both total-degree and tensor-product spaces over all directional weights. The layer theorem concerns the total-degree reduction for $\theta=0$, $n=\lfloor k/2\rfloor$ odd. The full quotient reaches degree $2n-2$. The first extension therefore exhausts it at $n=3$ only. For larger odd $n$ this argument alone establishes neither positivity on all quotient classes nor the conjecture. This review does not evaluate separate spatial or continuation certificates.

## 1. Original functional and quotient

I used the odd isotropic criterion in [central/criterion.md](https://github.com/ProgramComputer/open-math-research/blob/dac375077650172407369497a8f5880f9906147d/topics/cell-average/central/criterion.md) and the [layer recurrence](https://github.com/ProgramComputer/open-math-research/blob/dac375077650172407369497a8f5880f9906147d/topics/cell-average/layers/layers.md). Under $x,y$ equal to twice the original coordinates, the normalized moments on even powers are $I(x^j)=2^j/(j+1)$ and $E(x^j)=2^j$. Both vanish on odd powers. Thus the residual on two even powers is

$$
L(x^i y^j)=\frac{2^{i+j}(z-i-j-2)}{z(i+1)(j+1)}.
$$

Here $z$ is the maximum boundary-to-area ratio on squares. The original minimum on squares is $1/z$.

For $z>C_n$ the Legendre endpoint reproducer for $I-E/z$ in degree $i$ and parity $i\bmod 2$ is $zP_{i+1}'(x/2)/H_i$. Successive differences in the same parity through $i=n$ have leading coefficient $G_i=(2i+1)L_i z/H_i$ and value $(2i+1)z^2/(H_iH_{i-2})$ at $2$. This gives precisely $Q_i$ and $D_i$ after monic normalization. For degree $n+1$, use the polynomial

$$
\frac{H_{n-1}P_{n+1}(x/2)+P_n'(x/2)}{L_{n+1}H_{n-1}}.
$$

It is monic and orthogonal to every lower degree, with value $z/(L_{n+1}H_{n-1})$ at $2$. Changing the moment of degree $2n+2$ alters only its squared norm in this basis. There is no need to divide by $H_{n+1}$.

The product corner reproducer in odd-even parity evaluated at $(2,2)$ gives the sum

$$
\frac{q(2,2)}{z^2}=\sum_{i=1}^m
\frac{(4i-1)z C_{2(m-i)}}{H_{2i-1} H_{2i-3} H_{2(m-i)}}.
$$

It decreases strictly from infinity to zero on $z>C_n$. Equality to one gives a single null vector in odd-even parity by the rank-one correction. Exchange gives the even-odd vector. The even-even and odd-odd squares have strictly smaller boundary quotient. Shift the first even index up by one in the former block and the second odd index up by one in the latter. The orthonormal Legendre boundary matrix has nonnegative entries and every shifted diagonal grows strictly. Applying the comparison to the componentwise absolute values proves strictness. Thus $L$ is strictly positive on squares through $n-1$ and positive definite through $n$ modulo $q,q^\ast$.

An optional simplification avoids importing any separate estimate at infinity. The unit-disk argument of Lemma 4 uses only the representation of $F$ up to that point. The upper spectral bound in Section 6.1 uses only the scalar equation above. Hence both may be proved before constructing $T$. The leading form of $q$ is

$$
G_0G_n\thinspace x y^{2d} g(x^2/y^2).
$$

It cannot vanish if $|x|\ge|y|$ and $x\ne0$. At $y=0$ the pure term gives the claim. Exchange covers the complementary region, proving coprimality. Cancellation of highest terms in an ideal combination can now be removed by subtracting multiples of $(q^\ast,-q)$, so the associated graded quotient is the homogeneous complete intersection. Its last degree is $2n-2$. The low-degree annihilation and the uniqueness of the functional on representatives give $T$, with both coordinate-reflection symmetries and exchange.

## 2. First moments and the two kernels

Testing against the given multipliers of degree $n+2$ kills the auxiliary product part for $j<m$ because each multiplier index is at most $n+1$ and the pair cannot coincide with any index of $q$. At $j=m$, moving $x$ onto a term of $q$ gives degree at most $n+1$ in that coordinate. This is exactly where the zero norm in the auxiliary extension is needed. The corner contribution is negative and the moment difference is positive in equation (1), with $Q_1=2$. The leading $x$-index in each product is $2m+2(j-i)$, including the last test. Exchange explains the absolute value in the Toeplitz indices.

In parity $(p,p)$ the relevant lower indices have degree at most $n-1$. There is no singular lower matrix in this elimination. Write $a$ for the top endpoint column and $c$ for the lower one. If $D_0$ temporarily denotes the diagonal lower product Gram, then the correction after taking the Schur complement is $-aa^{\mathsf T}/(z^2-c^{\mathsf T}D_0^{-1}c)$, with positive denominator. The top product of two first indices gives the offset $i+j-(m-p)$, so the Hankel term is $+M_rJ_r$. In even-even parity the leading columns of $yq^\ast,xq$ give $f,J_rf$ up to the common scale. In odd-odd parity use $xq^\ast,yq$. Coprimality excludes a linear syzygy since $n\ge3$. Each parity loses two dimensions. Together the ranks are $(m-1)+(m-2)=n-2$. This is the first new metric of the recurrence, with $k=n-2$ before its update.

## 3. Moment representation and interpolation

The factorization $2H_s=(n+e-s)(n+e+s+3)$ pairs the first factor with its complement when multiplying $G_sG_{n-s}$. The same calculation for $Q_{s+1}Q_{n-s+1}$ uses $H_{s-1}$. In the two rows of the table the nonconstant factors reduce respectively to

$$
\frac{\Gamma(s+3/2)}{\Gamma(s+1)(s+e)(n+e+s+3)},\qquad
\frac{\Gamma(s+2)}{\Gamma(s+3/2)(s+1+e)(n+e+s+2)}.
$$

The table expresses them as products of positive moments since $e<1/2$. At $m=2$ the trial $\delta=3/2$ yields exactly $1660/1683<1$. At $m\ge3$ the trial $31/10$ lies below the shift for $e=1/2$. Each beta density is atomless. Multiplication by independent positive variables in $(0,1]$ preserves that property, and no zero occurs. Thus the diagonal of the double integral is null and its ordered split gives (3) with no endpoint mass.

For the unit-circle formula, multiplying $g$ by $(1-t^2z)(1-t^2/z)$ cancels all interior coefficients and gives exactly the four stated numerators. Before division by this common positive denominator,

$$
B-D=(1-t)(t^2-t^{2d+2}),\quad
C-D=(1-t^2)(t-t^{2d+2}),\quad
A-B-C+D=(1-t^2)(1-t)(1+t^{2d+2}).
$$

All are positive on $0<t<1$. It follows that $(A-B)^2+2AB(1-\cos\theta)$ exceeds the corresponding expression with $C,D$. At $\theta=0$ one uses the polynomial itself, so no integrability at the excluded endpoint is assumed. The homotopy keeps the degree fixed and all roots off the circle, giving $d$ interior roots. The argument derivative is positive even in the presence of repeated roots. Real symmetry gives half the winding on the upper semicircle. There are exactly $d+1$ interpolation points and the signs of $R_j$ and $P'(c_j)$ agree.

For the lower bound on $R$, $A-B\ge2(B-D)$ follows from $1+t\ge2t^2$ and $1-t^{2d+3}\ge1-t^{2d}$. Direct subtraction gives the stated $uX$, with $X\ge(B+D)/2$ by $2(1+t^2)\ge(1+t)^2$. The resulting squared-modulus difference is

$$
2u(A-Bc)X+u^2X^2-(B^2-D^2)\sin^2\theta\ge0.
$$

Here $\sin^2\theta\le2u$. A real $R<-K$ would give a strictly larger squared modulus than allowed, since $C-Dc>0$.

For (6) use $B_k=(T_{k+1}-T_{k-1})/2$ and its divided difference. With $\Phi_r(T_{d-i})=r^i$ the first piece is $(1-r^2)(f(r)-r^dR)/|1-rz|^2$. The sine terms all have the same $r^{d+1}$ factor before summing to zero. The missing $i=d$ term cancels between $f(r)$ and $r^dR$. The other piece is $sr^d\Phi_{1/r}$ and the prefactor at $1/r$ has the opposite sign, giving exactly (6). The alternating finite geometric sums for $f(s^2)-s^{2d+1}f(s^{-2})$ give the two fractions in the text. Expanding their difference from the required lower bound gives the four positive summands in Section 3.

Interpolation therefore gives positive cosine weights and uniquely recovers all $t_0,\ldots,t_d$ by invertibility of the cosine evaluation matrix. Extending that representation predicts the last right-hand side $\sum_j \rho_jR_j\cos\theta_j=v_{d-1}$. The actual increment in $t_m$ is $v_0-v_{d-1}\ge0$, since $f_0=1$. The extra quadratic form is $2(v_0-v_{d-1})u_0^2$ on symmetric vectors. For $d=1$ the increment is zero, but the only degree-two vanishing polynomial up to scale is antisymmetric. The strict conclusion holds at that endpoint too.

## 4. Folding, contraction and signs

Reversal gives $s_{n-i}=s_i$. The upper index in the sum for $N_{ij}$ is $\min(i+j,2m-3-i-j)$, always between $|i-j|$ and $m-2$. In the $r=d$ system, pairing $h$ with $d-h$ yields the coefficient $g_{2h}$. In the $r=m$ system, it is essential to use row $m-h$ minus row $h$. The coefficient for the endpoint is $t_{m-h}-t_h=a_{2h-1}$ and each interior pair indexed by $l$ contributes $g_{2l-1}(t_{|h-l|}-t_{m-h-l})$. These are exactly (7), with no $t_m$ left in the rows used.

For $i<j$ the numerator integrand of (8) factors as $t^{-i}(t^j-t^{n-1-j})(1-t^{2i+1})$, increasing with $i$. The denominator decreases. For $i\ge j$ the Laurent sum is decreasing in $t$ by pairing opposite powers. The density multiplier increases in $t$ because the hyperbolic sine ratio decreases in $x=-\log t$. The negative powers cause no integrability issue since $i\ge j$. The opposite monotonicities give the claimed comparison of averages. In the matrix step one must use $c_h\le b_h/g_0$ for every contributing $h$, including both parities. Then $(Bc)_i/c_i$ is bounded by the corresponding sum (9). This verifies the weighted contraction and the strict positivity of every $a_i$.

On the symmetric part a negative rank-one update of a positive form with a known null vector has exactly that kernel and no negative direction. In orthonormal antisymmetric pairs the off-diagonal entries of $M_r$ are positive except for the endpoint pairs at $r=m$, where they are $-a_{2j-1}$. The sign of $f-J_rf$ changes precisely across these endpoint pairs. Diagonal congruence of $D-M_r$ therefore gives strictly negative off-diagonal entries with zero row sums. The corresponding sum of weighted squared differences has a one-dimensional kernel, including a single paired coordinate. This completes the matrix argument conditional only on (9).

## 5. Scalar estimates and independent arithmetic

The last spectral term at $\delta=31/10$ is less than $z/((z-1)\delta)<1$. The remaining terms divided by one minus this last term give $P/Q$ as written. The telescoping function has endpoints zero and one. Its increment strictly majorizes the summand, verified below. Also $\delta>1$ follows from the trial $P_{n+1}'(x/2)$ with quotient $C_n+1$. Its area pairing with $P_1(x/2)P_2(y/2)$ is zero, and their second boundary pairing is nonzero because $P_{n+1}'$ contains $3P_1$. The trial is therefore not an eigenvector.

The Wallis comparison has the sign claimed after multiplying the consecutive difference by $(2i+2)^2/L_i^2$. Its lower bound is used only at $n,n+1\ge5$. The ratio $G_i/Q_{i+1}$ contains $L_iL_{i+1}$, with $L_{i+1}/L_i=(2i+1)/(2i+2)$. Thus the two upper bounds contribute $\pi^{-2}$, and the bound on $V_0$ contributes a single $\pi$. The net upper bound uses $1/\pi<50/157$. For the subtracted term the ratio before squaring is

$$
\frac{zH_{n-1}L_{n+1}}{2H_{2v}H_{n-2v-2}L_{2v+2}L_{n-2v}}.
$$

This gives exactly $L'/M'$ as a lower bound on its square. The rational minorant for the square root follows from $(\sqrt w-r)^2\ge0$. Its subtraction leaves a positive factor since $2r<1$. The denominators are positive by (3), $1\le v\le m-2$ and $H_i>0$ through $n$.

I ran the supplied SymPy checker and read the exploratory script. The latter tests the unpartitioned zero-shift polynomial with several offsets. It shows 21 negative coefficients at the first offset. This is consistent with the proof, which partitions the domain. The substitutions $(X+Y,Y),(X+Y,2X+Y),(X,2X+Y)$ cover the entire nonnegative quadrant and make every nonzero coefficient positive.

The separate [integer check](coefficients.py) evaluates both cleared comparisons from their defining rational expressions. It reconstructs power coefficients by integer forward differences on rectangular grids, without importing SymPy or the original scripts. For the spectral expression the degree bound is $6+2+6+3+20=37$, from the barrier numerator, the second barrier denominator factor, the ordinary term denominator, the last term denominator and $m^{20}$. For the second comparison use degrees in $(x,y)$ jointly and $u$ separately. Each scaled $H$ is bounded by $(2,1)$, with $H_n$ bounded by $(0,1)$. The numerator and denominator of the first rational factor have degrees at most $(31,10)$, the radical correction costs at most $(10,4)$ and the final comparison costs $(3,0)$. Thus grids through $(44,44,14)$ suffice. The integer check uses $r=12/25$, changing the cleared comparison by a positive constant factor only. I obtained 692 positive coefficients for the spectral expression, 11,284 for the terms with positive shift degree and 851, 861 and 816 for the three regions.

Finally, for even $m$ the reciprocal sums are zero and $1-1/(m-1)$. For odd $m$ and even $v$ they are bounded by pairing $1/(2j)$ with $1/(2j+1)$. In the remaining parity the alternating harmonic remainder is at least $1/(2m)$. For example, $\log 2<347/500$ follows by summing the first two terms of $2\sum_{j\ge0}3^{-2j-1}/(2j+1)$ and bounding the tail by a geometric series with denominator factor $5$. The final numerator $3m^2-35m+1250$ is strictly positive. Both sums are empty at $m=2$.

## 6. Reproduction and readability

I used Python 3.13.5, SymPy 1.14.0 for the original scripts and mpmath 1.3.0 for the independent numerical check. Run from this review directory with assertions enabled. The first command uses only the standard library. The last two commands assume the reviewed draft is in the parent directory.

```sh
python3 -B coefficients.py
python3 -B moments.py
python3 -B ../first_checks.py
python3 -B ../frpoly.py
```

The [numerical reconstruction](moments.py) uses 120 decimal digits. It solves the monomial area and boundary eigenproblem, constructs the missing even moments from both sets of ideal relations without assuming exchange, and eliminates lower monomials directly. For $n=3,5,7,9,11,13,15$ the moment equations, two Schur complements and both null columns agreed to absolute tolerance $10^{-60}$. The new ranks were $1,3,5,7,9,11,13$. These are regression checks. The uniform proof uses the analytic argument and exact integer comparisons above.

The draft gives adequate motivation for the exchange split and for interpolation. Before wider circulation I recommend writing “maximum boundary-to-area ratio on squares” for $z$, replacing $D_n(x/2)$ in Section 6.2 by $P_{n+1}'(x/2)$ to avoid collision with the norm $D_n$, and displaying one paired odd-row subtraction as in Section 4 above. The shift in the final Toeplitz entry is easier to follow if stated explicitly as $v_0-v_{d-1}$. These are clarity improvements.

Reviewed SHA-256 digests follow.

```text
c62f9d01bdfd6da9d9b958f516556cf83f84b1fad901dc68f4f09ec3fdc406a7  first.md
35c961eceacb34179b18f55d8a10c3e9880e221bcb477142b50f2d157fea635c  first_checks.py
9439a672ec3e62e2f08fea6160094da7ffc0d512517f8f0889efafeb716b5733  frpoly.py
```
