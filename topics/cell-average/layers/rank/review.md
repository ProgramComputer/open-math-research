# Independent review of the two initial rank lemmas

**Verdict, 26 December 2026.** Both proofs pass. I checked the argument and the exact symbolic domains, reran both supplied programs and verified the inequalities separately by integer interpolation. The effective even bend is covered for every even $n\ge4$ and $0<t\le1$. The conclusion is full row rank of $R_{n-1}$ and hence strict positivity of the initial square block $J_{n-1}$. Positivity in the later layers remains a separate question. This is an agent-assisted review of a partial theorem. No Lean or Rocq coverage is claimed.

The review concerns [Cui, Ding and Wu, Conjecture 3.2, §3.7, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) for total degree, with $n$ the half-degree. I used [the auxiliary constructions at commit 303c0f0](https://github.com/ProgramComputer/open-math-research/tree/303c0f09fed20b76ef65767b204218252996aa1f/topics/cell-average/central). These are the reviewed local inputs.

| File | SHA-256 |
|---|---|
| `evenrank.md` | `cbbb06d1630d8d2d11804eefd677f3d772e6c3e64b3b8555558735b6bfd391dc` |
| `evenrank.py` | `cff3066a02b81b0e1ac5aa2d55a4b763d8c52f56d715a39987ffd296303dc9c9` |
| `oddrank.md` | `c1db46b5ca19f8409c1aff242269369cc5c542eda12fff2dbf2c0e0e782b3bef` |
| `oddrank_uniform.py` | `9a9afb667b46ba5d9c6059094719e4fc429592cfe53e3f8c28d4f83d5fd94f84` |
| `layers.md` | `0a65ccfd820cd039157f56fb8d83926140c075237779ca05df0ad37365bf6e21` |

## 1. Converting the original kernel

Write $p_k=2^{-k}\binom{2k}k$. With $u$ a reciprocal endpoint parameter, the endpoint-normalized univariate orthogonal polynomial $F_k(1/u,\cdot)$ has leading coefficient $p_k(u-c_{k-2})/u$. Its reciprocal squared norm through $k\le n$ is $(2k+1)u^2/((u-c_k)(u-c_{k-2}))$. These formulas apply because the trial polynomial $D_n(x)$ gives $z\ge c_n+t$, so both reciprocal parameters exceed $c_n$. In a fixed parity the sum of these reciprocal norms through $k$ is $u c_k/(u-c_k)$ by telescoping. The degree $(n+1)$ polynomial is needed only through its coefficients.

For first exponent $k$ and second exponent $n-k$, the product reproducer divided by $uv$ therefore has endpoint contribution and highest homogeneous coefficient

$$
\frac{(2k+1)u c_{n-k}}{(u-c_k)(u-c_{k-2})(v-c_{n-k})},
\qquad
\frac{(2k+1)(2n-2k+1)p_kp_{n-k}}{(u-c_k)(v-c_{n-k})},
$$

respectively. The endpoint contribution includes all allowed second exponents up to $n-k$. Only the largest contributes to the highest part. The normalized kernel gives $q$ in the maximizing parity by the annihilation equations and $q(1,1)=1$.

For even $n$, setting $k=2i$, $u=z$, $v=z/t$ gives the secular sum and, after division by the pure coefficient, $d_i$. In particular $p_{2i}=4^i\binom{4i}{2i}/16^i$ and all factors $4^i4^j=4^m$ cancel. For odd $n$, setting $k=2i-1$ gives $I_i$. Multiplication by the odd variable and division by the leading coefficient of $F_{2m}(1/u,\cdot)$ gives $W_j$, using $(4i-1)p_{2i-1}=2i p_{2i}$. Subtraction gives $T$ because

$$
(4m-1)(u-N)-2m(u-C_{m-1})=(2m-1)(u-M).
$$

In the reversed odd orientation, the residual square form on the other parity block is positive semidefinite. Applying it to its product reproducer $R$ gives $R(1,1)g\ge0$ and $R(1,1)>0$. At equal weights exchange gives $g=0$. For $t<1$ the expression for $A$ in that orientation agrees exactly with the auxiliary polynomial of `central/path.md`.

## 2. Even half-degree

For the last endpoint in the secular sum the required comparison is equivalent to $\delta(z-t)\ge (4m+1)t$, which follows from $\delta\ge t$ and $z-t\ge M\ge4m+1$. The first endpoint uses $M\le z-t$. Each interior term is increasing in $t$ and decreasing in $z$ by factoring out $z/(z-C_i)$. The coefficient comparison also follows from

$$
\frac{t(z-t)}{z-tC_j}=t+\frac{(C_j-1)t^2}{z-tC_j}.
$$

All interior denominators remain positive at $z=M,t=1$. The Wallis bounds in equation (2) of [the effective horizontal argument](https://github.com/ProgramComputer/open-math-research/blob/303c0f09fed20b76ef65767b204218252996aa1f/topics/cell-average/central/effective-even/horizontal.md) at index $2i$ give the stated bounds on $A_i^2$. The comparison $8/\pi<51/20$ follows already from $\pi>157/50$. Thus the proposed $U$ is an upper bound for $S_{ij}^2$.

Both coefficient tests on $D$ pass. The two domains cover all positive integer pairs by symmetry, including $(1,1)$. Summing $S_{ij}<D$ and restoring the averaged $I$ terms gives the strict upper bound

$$
\frac{m-1}{m}\left(1-\frac{5}{4m}\right)
+\frac{9}{4m}\left(1-\frac1m\right)=1-\frac1{m^2}.
$$

Consequently $\sum_{0<i<m}d_i < (\delta/t)(1-\sum I_{ij})\le1+d_0$. For $t<1$ the ratio $h_i$ decreases, hence $d_i-d_0d_{m-i}\ge0$. Their interior sum is strictly below $1-d_0^2$. The leading coefficient of the transformed polynomial dominates on and outside the unit circle. A unit-circle zero of $f$ would also annihilate its reciprocal because the coefficients are real. Thus Rouché's strict comparison applies on that circle. It gives all $m$ roots inside. The polynomial stays monic at $t=1$, so continuity gives the closed disk bound there.

The scaled top form of $B_e(r,1)$ is exactly

$$
z-tc_{n-1}-(1-e)\alpha(z-c_{n-2})r^n
-e\beta(1-3b)(z-c_{n-4})r^{n-2}.
$$

The inequality in the note uses $0<1-3b<1$. Since $\beta<\alpha$, the largest possible extra loss before multiplication by $e$ is bounded by the expression at $M$. Subtracting that bound from $n^2/(2n+1)$ has numerator $n^3-3n^2-2n-3$ over $(2n-3)(2n+1)$. At $n=4+x$ the numerator is $x^3+9x^2+22x+5$. The unmodified separation margin is $n\delta/(2n+1)+(1-t)c_{n-1}$. Thus $0\le e<1$ and $ne\le\delta$ suffice, including $e=0$. This implies the advertised $e\le t/n$ range.

The effective bend in equation (1) of the horizontal argument uses $\zeta=z-C_{m-1}=z-c_{n-2}$. Its formula matches Section 3 exactly. The factor $z(z+1)/((z-6)(z-1))$ decreases above 6 as a product of two positive decreasing ratios, with value $40/21$ at 15. Together with $K>4$ this gives $e<(5/7)\delta/(2n+1+\delta)$, hence $ne<\delta$. This check uses no large-degree estimate. The $n=256$ example also passes when evaluated from the unreduced product kernel. At $t=1$ the factor $(z-t)(1+a)/((1-6b)(z-1))$ exceeds one, and $\delta/(2n+1+\delta)$ increases with $\delta$. These facts justify using $11/2$ for the strict lower bound on $ne$.

The even proposition starts at $n=4$. If a single statement for every half-degree in the layer test is desired, the omitted $n=2,e=0$ follows immediately. The normalized leading polynomial is $r^2+d_0$ with $0<d_0\le1$, strictly below one for $t<1$. The auxiliary row has the positive unmodified margin just computed.

## 3. Odd half-degree

In the range of smaller $u$ the variable part of $W_j/W_0$ for $j>0$ is

$$
\frac{u-M}{u-C_i}\frac{v-1}{v-B_j}.
$$

This increases in $u$ and decreases in $v$. The bound $D\ge W_0$ is used only for the actual pair. In the range of larger $u$ each of $I_i,W_j,T$ is decreasing in both parameters, using $u/(u-C_i)$ or $u/(u-N)$ as appropriate. No denominator vanishes at the comparison pair. In particular $M-B_j\ge M-N=2m>0$.

The first two factors of $W_2/W_1$ multiply to $9/10$ at $i=1$ and exceed one for $i\ge2$, by clearing denominators. The next factor is at least $(4m-1)/(8m-6)$, so even at $m=3$ their product is at least $(9/10)(11/18)>1/2$. The last factor exceeds one. For $|s|\le1$, completing the square in $2W_2(\Re s)^2+W_1\Re s-W_2$ gives the stated real-part estimate. When $m=2$ there is no second harmonic and no discount on the first.

The Wallis comparison follows by the ratio $L_{i+1}/L_i=(4i+1)(4i+3)/((4i+2)(4i+4))$. Both difference polynomials agree with direct expansion. The one for $17/64$ is negative from index 2, sufficient because the lower bound is needed only for $L_m$ with $m\ge2$. These estimates give exactly the stated $V$.

Summing the budget gives $((m-1)+2\sum b_h-(2\sum b_h-1))/m=1$, where the sum stops at $m-1$. In the supplied code the slice `f[:k+l]` has the correct endpoint because the zero-th entry is zero. On a free strip or quadrant all nonzero entries are already included. The discount in `plus(W(i,j),W(j,i),...)` multiplies the second summand exactly for $k=1,l>1$. These are the only reduced regions where a discounted term occurs. At $(1,1)$ the multiplier is one. The factor $T$ in the program includes division by $m-1$, and the factor named $H$ is precisely the rational coefficient in $W_j/W_0$. Positivity is proved before squaring, so taking square roots preserves the strict bounds. The 21 and six symmetry-reduced regions are exhaustive.

In the forward orientation, $|r|\ge1$ allows division by $X^{2m}$ at $(X,Y)=(r,1)$, giving $|s|\le1$. In the reversed orientation take $(X,Y)=(1,r)$ for $|r|\le1$. The extra coordinate factor at equal weights is then 1. These substitutions give the claimed strict disk separations with no missing zero at $r=0$.

## 4. Rank consequences

The point with $y=0$ cannot be common since $q_n(1,0)>0$. Thus there is no common projective zero over the complex numbers. The leading forms are coprime. By the top pairing argument of Section 2 of the layer note, each nonzero annihilating row gives $R_{n-1}$ of row rank $n$. For $d_B=n+1$ the degree $n$ projected Gram induces a positive definite form after removing its one-dimensional kernel, so $J_{n-1}>0$. The rectangular preceding embedding still gives a singular $J_n$ of rank $n$. For $d_B=n$ the preceding $J_{n-1}$ and initial $J_{n-2}$ are both positive definite. None of these conclusions supplies positivity in the newly computed layers.

## 5. Exact verification

I ran the original programs using Python 3.13.5 with SymPy 1.14.0 and assertions enabled. From the directory containing the proposed notes, run

~~~sh
python3 -B evenrank.py
python3 -B oddrank_uniform.py
~~~

The even run passed both sign tests and the separate $n=256$ example. The odd run passed 21 regions for $G_0$ and six for $G_1$. SymPy works over exact rationals in these scripts. Its coefficient lists omit zero coefficients, so the explicit constant tests matter.

For an independent verification, [verify_rank.py](verify_rank.py) uses only the standard library. From its directory run

~~~sh
python3 -B verify_rank.py
~~~

It reports four lines beginning with `PASS`. It uses different common denominators, keeps both orders of every pair and interpolates the cleared integer polynomials from exact values. For each variable, Newton forward differences recover the ordinary coefficients multiplied by the factorial of the degree bound. This is an identity check because a polynomial of degree at most $d$ is determined by its values at $0,\ldots,d$. A nonnegative coefficient table and a strictly positive constant prove positivity throughout each shifted nonnegative quadrant or strip.

* In the even test $D=N/H$ has degree bounds 13 and 14. The numerator and denominator of $U$ have degree bounds 6 and 9. Thus 35 suffices for both cleared inequalities.
* For each odd test write the difference as $(N-P L_i L_j/L_m)/H$. For $G_0$ the bounds on the degrees of $N,P,H$ are $19,18,20$. For $G_1$ they are $9,9,10$. The denominator of $V$ has degree two and its numerator degree one, giving bounds 40 and 20. The code checks all 36 and nine ordered regions.
* The program also checks the side identities and the $n=256$ example. As a separate finite regression, it obtains monic univariate polynomials by direct orthogonal projection of powers, then checks the endpoint and leading coefficients in both orientations and at equal weights for $2\le n\le12$. These samples check the conversion formulas independently of the general algebra above.
