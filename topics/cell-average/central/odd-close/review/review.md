# Independent review of odd half degrees near equal weights

Open agent-assisted review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the [proposition](../near.md) after the correction to (8).** I found no remaining gap. The conclusion uses the numerical assumptions in the [equal-weight exclusion](../../axis/interior/bessel/exclusion.md). There is no Lean or Rocq verification.

## Scope

I checked Shumo Cui, Shengrong Ding and Kailiang Wu, [arXiv:2212.05045v1, Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16), [Theorem 3.29 and Conjecture 3.2, pp. 19–20](https://arxiv.org/pdf/2212.05045v1#page=19). Their boundary denominator after exchanging axes is $(1+|\theta|)(X+tY)(p)$. Positivity of the residual functional on nonnegative polynomials gives the lower bound $1/((1+|\theta|)z)$ for their ratio. A zero denominator gives $+\infty$ in their convention. The nonzero maximizing polynomial has a square attaining the bound.

The proposition excludes sequences of interior triples with $m\to\infty$ and $0<t<1$ tending to one, at any relative rate. The [fixed anisotropy result](../../aniso-odd/odd.md) and its [separate review](../../aniso-odd/review/review.md) exclude the complementary subsequences bounded away from one, including those with $t\to0$. Thus for all sufficiently large $m$ the [continuation](../../path.md) gives a positive simple interior rule for $0\le t<1$ and a nonnegative limiting rule at $t=1$. Reflection supplies the odd test degree. This proves the square claim in total degrees $4m-2,4m-1$ uniformly in $\theta$. The threshold is ineffective. Other half degrees and the remaining finite orders need their own arguments.

## Two rows and two scales

- The two pure masses at the corner follow from the final odd kernel times the constant even kernel. For $h=i/m$ the remaining endpoint density in the limit is $2/((1+h)(2-h)^2)$. Its integral is $1/3+(4/9)\log 2$. The majorant $O(m/i^2)$ for either row times $C_i/(2m^2)$ gives $O(1/m)$, uniformly up to weight one. In the second normalization replacing $M$ by $z$ in the numerator costs $t\delta/(d(z-1))=O(m^{-2})$ since $d\ge\delta$. This verifies (1) without a lower bound on $\lambda'$ independent of $m$.
- The original second coordinate cannot vanish because $L>0$ and $P_{2m}(0)\ne0$. Its lower bound on the radius follows from the horizontal side estimate in [Lemma 2](../../path.md#3-the-two-remaining-sides). In the first variable the preceding odd endpoint kernel has scaled mass $O(1/m)$, so the last increment still has limiting mass $\Lambda>1/5$. The [five-vector inequality](../../criterion.md#3-geometry-and-quotient) and the derivative bound $O(m^2)$ on the original normalized polynomials keep the first radius positive too.
- The two mixed prefactors are the original scaling factors times $t$. The gap $z-r_yB_{m-i}$ is $d_y+r_y(2i-1)(2m-i+1)$, comparable to $m(i+D_y)$ for large $m$. This gives (2), including summability of $D_y/(i+D_y)^2$. In the [ordinary row estimates](../../axis/interior/corner.md#3-bounds-and-oscillation) the signed mass is used only on the constant part of a row. The remaining estimates use $O(1/i)$ variation in each row and middle-interval differences of orders $m^{-2}$ and $m^{-4}$ for $\alpha_i$ and $\alpha_i/(z-r_y B_{m-i})$. Both follow from gaps of order $m^2$ with consecutive changes $O(m)$ there. The factor $r_y$ is constant across indices.
- For (3), $C_i/z\lesssim(i/m)^2$ fits the small-index bound $(iu)^{3/2}$ and the large-index bound $\sqrt{iu}$ since $mu$ stays above zero. Splitting the sum at $1/u$ gives $O(u)$ with weight $i^{-2}$. Splitting at $D_y$ with weight $(i+D_y)^{-2}$ gives $O(\sqrt{u/D_y})$. Their minimum is $O(uF)$, with $uFD_y/\sqrt a\le\sqrt{D_y/m}=o(1)$.
- The two bounded columns in (4) have determinant $-u^2 c_m Z_{2m}-P_{2m}T_{2m}=1$. Their coefficients are 1 and $J_x-1\ge0$. This gives the lower bound even if the modified coordinate approaches zero. At bounded $b$, the ordinary test in (5) has the required $O_\epsilon(1/m)$ middle differences by the first-solution recurrence, and its exceptional contribution is $O(a^{-3/2})$. Thus $J_y\eta_y=o(a^{-1/2})$. At diverging $b$ the first exceptional error in the other test is $O(b^{-3/2}+1/(ab))$ by (5). The second error tends to zero in both cases by (3). These facts justify (6).

## Determinant and correction

For the two polynomial rows $Q,G$ at a common zero, subtracting the determinant with both orders reversed gives

$$
G(X,Y)\Delta_{xy}Q-Q(X,Y)\Delta_{xy}G,
$$

where $\Delta_{xy}$ is the mixed divided difference. The multipliers have degrees at most $2m-3$ and $2m-2$, respectively. Hence the **full residual functional** kills the difference. The product and corner parts need to use the same order.

For a coordinate with weight $h$ the transfer on $P_{2m}e_j$ is $-u^2Z_{2m}e_j(x)-xh e_j(1)$ before dividing by $x$. The integral of $P_{2m}\Delta_x e_j$ vanishes by degree, including at $j=m$. For $Xc_i e_j$ the extra mean vanishes by oddness. This proves the modified entries in (7). At the endpoints the averages supply the coordinate factor canceled by division, even if that coordinate tends to zero. In the swapped order the remaining endpoint expression before multiplying by $-\alpha\beta$ is $Q(1,1)G(x,1)-G(1,1)Q(x,1)$, using the swapped names for both polynomials and coordinates.

**Correction.** The initial draft of (8) used $m$ for $e_m(1)$. The derivative at 1 is $P_{2m-1}'(1)=N$, so the value is $N/(2m)=m-1/2$. Applying $P_{2m-1}'=yP_{2m}'-2mP_{2m}$ and the corresponding identity for $Z$ gives the Wronskian term $-y$. Thus the corrected expression is

$$
\sum_k S_k D_{k,m}
=\frac{1-b_yN}{2m}\left(\sum_k S_k C_k+L_y\right).
$$

I checked the amended formula. It preserves the bound $O(D_y)$.

I also checked the rest of the split in Section 5.

- For the negative part at $k=m$ the common zero cancels the $H_y$ term. Even in the corrected rows the absolute endpoint sum below the top is $O(m^2)$ by summing $C_i O(1/i+m/i^2)$. The first test gives the same bound for the possibly singular $p_m(x)$. The positive part at $j<m,k=m$ supplies the main product by the ordinary row estimates.
- For $j,k<m$, the ordinary row contraction gives $O((1+\log(2+a))/\sqrt a)=o(1)$. The exceptional column costs $O(J_x v/u)$ since $1-r_xN/z$ is bounded and $|T_{2m-1}(x)|\lesssim\sqrt a$. Both errors are negligible on the scale in (6).
- For $j=m,k<m$, the two errors from $C_k$ after the front factor are bounded by $O(uFD_y/\sqrt a)$ and this times $1/a$. The other summand costs $O(1/\sqrt{ab})$ and $O(u/(v\sqrt a))$. The latter divided by $\sqrt{ab}$ is $O(b^{-3/2})$. For bounded $b$ the multiplier in the oscillatory estimate is $v^2 c_k(y)$ times the bounded factor $T_{2m-1}(y)/(2b)$, giving the required improvement. This exhausts (7).

## Radial limit

I checked the hypotheses of [the limiting calculation](../../axis/interior/limit/limit.md) after undoing the exceptional columns. Both radii converge along a subsequence to finite positive numbers. The second coordinate then tends to 1, and the additional top terms tend to zero because $L=o(m^2)$ and the shifted top solutions are bounded. The shifts are constants under differentiation. The pure negative row must be canceled before passing to the limit, leaving $O((1+\log m)/m^2)$.

On each remaining row with $h=i/m$ the majorant is $O(m^{-1}h^{-1/2})$ with at most one additional factor $(1-h)^{-1/2}$ on the row carrying $K_l$. For a middle row, the part of the weighted mean with $l<\epsilon m$ costs $O(\epsilon^{3/2})$ using $w_l\sqrt{m/(l+1)}$. Thus both row operations have the same limits with coefficient $\delta_\ast=1/\Lambda$. The paired branches match by the Wronskian. The integrated pair is symmetric with continuous first derivatives, so the antisymmetry cancellation on truncated squares has no diagonal term. The integrated boundary bound $O(r(1-r)(1+|\log r|)(1+|\log(1-r)|))$ still tends to zero at both ends.

Finally $\alpha\beta(2m^2)^2\to1$, both normalized corner values tend to $\delta_\ast$, and the mixed endpoint contributions cancel by symmetry of $I$. This gives the sign $\delta_\ast(c-1)$. The limiting system is symmetric at $f(a)=f(b)=c$, so the radii can be reordered. Its coefficient is exactly the allowed upper endpoint of the exclusion.

## Reproduction

Use Python 3.10 or newer with assertions enabled. From this directory run

~~~sh
python3 -B identities.py
~~~

[The checker](identities.py) uses standard-library fractions and monomial moments. It computes the ordinary polynomials from Rodrigues coefficients and takes the initial second solution at a freely chosen rational value. For $m=2,3,4,5,7,9$ it checks four sets of unequal weights and points, including an original first coordinate of zero and a second coordinate of $10^{-5}$. With $z=M+15/4$ it checks both reproducing identities and retains the path residual away from the spectral root. Then it changes lower ordinary entries to force a common rational zero and checks (7), (8) and the endpoint part in both orders. These finite tests check identities only.

I obtained `PASS 24 rational kernel and reversal checks, 48 ordered determinant checks` under Python 3.13.5. For the imported [radial certificate](../../axis/interior/bessel/exclusion.md#53-final-error-accounting-and-reproduction) I used NumPy 2.5.5 and Apple clang 21.0.0 on arm64 macOS with the stated binary64 assumptions. To repeat the checks from this directory run

~~~sh
(cd ../../axis/interior/bessel && VECLIB_MAXIMUM_THREADS=1 python3 -B verify.py)
python3 -B ../../axis/interior/bessel-review/constants.py
~~~

I used absolute paths and a temporary link to the same C++ source. The ten grid pairs passed with minimum printed margin $1.74683$. The scalar checker reported three passes.
