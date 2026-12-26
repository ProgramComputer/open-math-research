# Independent review of the odd cutoff

Agent-assisted mathematical and readability review, 26 December 2026 UTC.

**Verdict.** [Theorem 1](../README.md) passes after the endpoint correction below, subject to the [arithmetic assumptions](../../../explicit/integral/accuracy.md) of the earlier real radial certificate. It gives an explicit cutoff for one parity of the half degree. The finite gap remains. There is no Lean or Rocq verification.

## Scope and dependencies

I checked [Cui, Ding and Wu, arXiv:2212.05045v1, Section 3.6, Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16) and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The authors ask for equality of infima and attainment by a nonzero square. Their conjecture covers both tensor and ordinary total degree. The new result concerns ordinary total degree $k=2N-2,2N-1$ for even $N\ge2^{28}$. In each case the allowed square root has degree at most $N-1$.

On exchanging axes to put the larger weight first, the ratio of the smaller to the larger weight is $t=(1-|\theta|)/(1+|\theta|)$. Positivity of the residual in [the continuation theorem](../../../path.md) bounds the original objective below by $1/((1+|\theta|)z)$. The zero-denominator convention respects this bound. A maximizer of the square quotient realizes equality. The continuation requires exclusion of interior triples only for $0<t<1$. It supplies the rule at zero and the limiting inequality at one. Reflection covers the additional odd total degree.

I used the earlier reviewed continuation, [exchange identities](../../exchange.md), [angular localization](../../angular/uniform.md), transfer bounds and [radial certificate](../../../explicit/integral/radial.md) as inputs. I checked their applicability here. I did not rerun the radial sampling computation.

## Endpoint objection and resolution

The first draft of [the remainder estimate](../remainder.md) bounded the reciprocal endpoint denominator by $1.01$. In the reversed order $w_Y=1$, its second reciprocal factor alone is $z/(N+\delta)$, which grows like $N/2$. The previous arithmetic check of the cost $17\epsilon$ therefore did not justify that estimate.

The revision cancels $1-w_Y B_{m-1}/z=w_Y(N+D_Y)/z$ against the factor in $d/H$. I checked the cancellation in both orders. The degree-zero transfer retains norm at most $\nu_X$ even with its special final diagonal entry. Thus

$$
\frac{|D_0|}{A_\ast}\le
\frac{1.001}{w_X\nu_X}\left(\frac{w_X}{z}+\frac ux\right)
\le 2.4 b\epsilon.
$$

Now use $|f_y|\le\nu_Y$, $d/H\le1.01(N+D_Y)/\nu_Y^2$, $\Gamma z\le3$ and $1/(w_Y\nu_Y)\le2.24$. This gives the revised $17000\epsilon$ bound, uniformly as one weight tends to zero. The new total remains below $.021$.

## Other checks of the argument

1. **Localization and slope.** With $N=2m$ the angular radii give the stated upper bounds via the cubic sine estimate. I expanded the three shifted denominators and both sums in [the coefficient comparison](../coordinates.md). The ratio estimates apply at interior indices $1\le r<m$. The derivative of the product used for integration by parts is $(\sigma_2-\sigma_1)/t$. Both endpoint limits vanish. Integrating either unshifted summand therefore gives $1-\Lambda(t)$. The variation bound, the omitted length and the upper bounds for the two harmonic sums give $(14+6L)\epsilon$. Substitution gives both terminal errors, including the relative estimate for $V_m/t$. The absolute inner sum in the exchange identity is at most $16\cdot1.01^2\cdot2N$. The resulting $.001$ comparison separates the small-angle lower bound $.749$ from the large-angle bound $.73$. In the only remaining small-angle region the original first row is strictly positive.

2. **Determinant and terminal states.** I rederived [the grouping](../projection.md) by separating second index zero, then first index $m$, then the interior. The two node equations remove different terms in the first group. The Wronskian identities use each tilt as a fixed scalar. In particular they allow a tilt on the plain axis. The sign of $-xJ_i/u$ agrees with the backward rotation. The auxiliary column difference has factor $(4p-1)/(2p(2p-1))=(1+1/(4p-2))/p$, including $p=m$. The discrete initial vectors converge to the two rows of the [radial table](../../../explicit/limitgap/README.md#1-the-radial-integral) in the stated order. The enlarged angle range and index $k=2$ allow the same step comparison since $1+1/12+.501(8193/N)(1+L)<1.1$.

3. **Mixed sums.** I checked [the grid estimates](../mixed.md) with cells filling $[\epsilon,1-\epsilon]$. The bound $2.51$ accounts for the worst $B^+$ shift and the numerator shift. Comparing the corrected column first to $(K/P_-)Y$ preserves cancellation. Near $h=0$ the recurrence replaces the singular error by $60\sqrt b\thinspace \epsilon$. At $p=m$ this comparison uses an absolute difference of denominators, so it remains valid if $K(1)=0$. I checked both omitted intervals, the derivative terms in the midpoint error and the final scaling by $\delta$ and the two normalizations.

4. **Interior remainder.** I checked the derivative estimate at even indices, the logarithmic estimate for the transferred second component and the split at $bh=3$. In the first half of the double sum $k>j$ permits $1/h_k\le1/h$. Reversing the pair in the other half leaves $k<j$. The bounds on the two resulting inner sums follow with constants $57.6/U$ and $222$, within the stated allowances. Expanding the weighted sums gives the coefficients $9+2.4\cdot18<53$ and $2.4\cdot9<22$ in $D_1$ and $9+9=18$ in $D_2$.

5. **Exterior integral.** In [the integration by parts](../exterior.md), differentiating the column and differentiating the kernel each contribute $-w_X l/K$ to the coefficient of $Y$. The boundary at zero vanishes by $Y=O(h)$ and $Q_R=O(\sqrt h)$. I checked the split at $1/a$ in the second summand, the four costs for the first summand, and the monotone majorants in all seven intervals. In the unbounded final interval, $b\le a$ is used before decreasing $a$ to $513$. The resulting bound $.32$ leaves a positive margin even with both comparison errors.

## Reproduction

Use Python 3 with assertions enabled. I used Python 3.13.5 and the standard library. From this review directory run

~~~sh
python3 -B ../check.py
python3 -B ../exact.py
python3 -B moments.py
~~~

After the correction the first script gave costs below $.010057$ and $.016550$ for the mixed sums and remainder. The largest exterior bound was below $.302866$. The second script passed 120 rational checks.

The independent [moment check](moments.py) passed 96 cases. It forms the ordinary Legendre polynomials by their three-term recurrence. It evaluates the projected crossed numerator by polynomial multiplication and the moments $1/(2j+1)-w_Z/z$ of the endpoint-modified functional on each squared variable. It compares this result with the grouped determinant, keeping the residuals from both node equations and from the two corner values. The points were chosen independently of these equations. The check uses $m=2,3,5,8$, both orders, three coordinate pairs and $t=10^{-12},4/13,1-10^{-12},1$. Recovering the constant moment in this test divides by a Legendre value checked to be nonzero at the samples. The general argument makes no such division. These tests check algebra at sample points. The uniform conclusion relies on the analytic estimates.

## Readability

The overview explains why both tilts are needed and why the earlier extension can fail. The revised endpoint paragraph makes the cancellation explicit. For a reader following the proof across files, the most important conventions are the replacement of the earlier $N$ by $M-N$ and the reversal of the original axes when $A>B$. Both are stated. I recommended specifying the interior index restriction next to the ratio bounds in the coefficient comparison. The reconstruction above explains why the last step requires no endpoint ratio. I found no remaining mathematical obstacle to using this as a supporting result.
