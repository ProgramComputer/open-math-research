# Independent review of the angular and quotient arguments

Agent-assisted review, 26 December 2026. **Pass for the stated partial results with the scalar estimate corrected below.** No Lean or Rocq verification. This review covers mathematical validity and computational coverage only.

## Scope and proof

I checked [Cui, Ding and Wu, v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) against [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16). If $M$ denotes the angular maximum for total degree, the original square infimum is $1/[(1+|\theta|)M]$. At $\theta=0$ the full claim for a fixed degree is equivalent to $L(p)\ge0$ for every nonnegative $p$ of that degree or lower. A zero denominator imposes no constraint. The exhibited square attains equality.

- [Angular proof](angular.md). The parity shift, dimension count, torus normalizations and signs of both quadratic forms check out. At $t=1$ the mixed terms vanish. Reflection in the angles preserves each trigonometric block for even $n$ and exchanges the two for odd $n$. This justifies the multiplicities and the exterior sign for the specified optimizer. At $t=0$ the definiteness argument still gives simplicity.
- [Quotient proof](criterion.md). The rank-one correction, scalar equation, harmonic kernel bound and support argument are valid. Strict leading dominance gives invertible elimination, and cancellation of leading terms gives the stated bound on multiplier degrees. This makes the quotient functional well defined. Its radical is an ideal, so simultaneous diagonalization works also for singular positive semidefinite forms. Cyclicity gives the exact node count in the definite case. The ideal and basis functional are invariant under each coordinate reflection, which extends exactness to degree $2n+1$.

## Correction to the large-degree estimate

The reviewed draft of Section 2 omitted a factor $1/m$ on the right before estimating $T_0,T_1$. The weaker bound alone does not imply the next display. Substituting $C_m$ for $\lambda$ in the decreasing factor gives the required stronger bound

$$
\frac{i(4j+1)(\lambda-1)}{m(\lambda-C_i)(\lambda-B_j)}
\le \frac{4mi(1+1/(2m))(1+1/(4j))}{(2i-1)(m+i)(2m-i)}
\le \frac1m\left(1+\frac1{2m}\right)\left(1+\frac1i\right)\left(1+\frac1{4j}\right).
$$

Here $(m+i)(2m-i)\ge2m^2$ and $2i/(2i-1)\le1+1/i$. The resulting decreasing majorant for $S$ is below $0.755$ at $m=100$. The finite cases are unaffected.

## Reproduction

With Python 3.13.5, assertions enabled, I ran these commands in this directory.

~~~sh
python3 -B infinity.py
python3 -B quotient.py
python3 -B audit_monomials.py
~~~

[The scalar check](infinity.py) and [the dyadic checker](quotient.py) passed. [My independent implementation](audit_monomials.py) recomputes the 99 finite bounds by recurrence. It uses the supplied bracket only as a guess. Directed decimal rounding certifies the change in inertia of the monomial matrix for $zC-X-Y$ at the two endpoints. The matrix increases strictly with $z$. I recovered the kernel by fixing the pure coefficient, initialized only the rectangular basis moments of $\lambda L$, and preferred the exchanged relation whenever possible.

Both checks gave 25, 49, 81, 121, 169 and 225 positive Gram pivots for $n=5,7,9,11,13,15$, respectively. This proves the twelve cases $k=2n,2n+1$ at $\theta=0$. Positivity for arbitrary odd half degree and the full conjecture remain open.
