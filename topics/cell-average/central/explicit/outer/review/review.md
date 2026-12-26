# Review of the two-radius exclusion

**Pass, 26 December 2026.** Independent agent-assisted mathematical and readability review. No Lean or Rocq verification.

I checked [Proposition 1](../outer.md) and [its checker](../outer.cpp) against the [modified rule](../../../bend/bend.md), [scaled equations](../../../even-axis/matrix.md#1-notation) and [Cui, Ding and Wu, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The conjecture asks whether a square attains the optimum for every degree and weight in each of two polynomial spaces. The proposition concerns the total-degree construction with even half-degree $n=2m$, $128\le m\le4729$, $0<t\le1$. Every simultaneous zero in the open positive quadrant of the square has both scaled radii in $(1,220)$. This leaves the inner region open and gives no new complete degree case by itself.

## Mathematical checks

I used the earlier [horizontal exclusion](../../phase/horizontal.md), [projection algebra](../../projection.md) and [transfer estimates](../../transfer.md) as inputs. I checked that the identities still apply at small $t$ and that the new estimates use $N\ge257$. The lower-radius test uses positivity when both radii are at most two. Otherwise the two sides of $F=g(r)/r$ are separated by the bounds in the proof if either radius is at most one.

One detail in extending the horizontal argument is the sign of $1-hv^2$. Its lower estimate for $X$ applies as written when this factor is nonpositive. Otherwise, with $y=u^2$, the bracket $1-y-n/(2n+1)$ is at least $-1/2$. Thus $X\ge1-ehv^2(1+\delta/N)+(1-1.501/2)y\delta/N>.987$. For either sign the absolute value of the bracket is below $.501$, giving $X<1.048$.

After division by $t$ the secular endpoints are $M/((z-1)d)$ and $z(4m+1)/((z-t)\zeta\delta)$. Since $\rho\ge\delta/d$, the interior estimate implies $t(1+\rho)/\delta>(1-.6515t)/(1+2/N^2)$. In replacing $t\rho$ by $tU$, the exact expression is $tU=\rho X/(1+x^2)$. The branch for small $t$ bounds $\rho$ directly. The other uses $v/r<\sqrt3$. Both fit the stated loss $3/N$ after division by $\delta$.

In [the first-order formula (6)](../../sharpen/README.md#2-leading-terms-above-the-horizontal-band), the factor $t$ controls the entire terminal norm of $J$. When $S<16$, combining the two coefficients of $\beta$ before taking absolute values is essential. The constant part of the difference costs at most $b+\ell D+v^2+ehv^2$, where $\ell=(z-t)/(z-1)$. The remaining part costs at most $1.501(b+(1+h/3)v^2)$. Their sum fits $6v^2+6/N^2$. [constants.py](constants.py) verifies the endpoint arithmetic including the four loss bounds, which round up to $.035819$, $.054530$, $.054543$ and $.007509$.

For the mixed sums I checked the two terminal dot products. The first vanishes. The second normalized absolute value is at most $19/(2\cdot257\cdot.987)<.05$, yielding the coefficient $.1$ on the cross term. The reciprocal column scaling is $S/N^2$. The derivative difference uses the actual coefficients before applying [the ratio bound](../../sharpen/mixed.md#3-exact-row-difference-and-summation). The two boundary values are at degrees $2$ and $2q+2$. In particular $q=m-1$ is allowed. The column sum includes the step from $m$ to $m-1$. The proof explains why the two estimates are useful in different radius ranges. I suggested displaying the secular endpoints to clarify the scaling at small weights.

## Reproduction

I used Apple Clang 21.0.0 with signed 128-bit integers and Python 3.13.5 with the standard library. Keep assertions enabled. Run from this directory.

~~~sh
clang++ -std=c++17 -O3 ../../phase/checks.cpp -o /tmp/horiz-peer-audit
/tmp/horiz-peer-audit
python3 -B ../../phase/scalar.py
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all ../outer.cpp -o /tmp/outer-independent-recheck
/tmp/outer-independent-recheck
python3 -B constants.py
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all independent.cpp -o /tmp/alt-mix-even-r2
/tmp/alt-mix-even-r2
~~~

The horizontal programs passed all 19 coefficient and Fourier checks and five scalar cases. The largest secular bound was $.651092969$. The original interval program reproduced 12,572 and 193,149 accepted intervals. Its largest bounds were $.279999762$ at $m=449$ and $.288999895$ at $m=3820$. I checked the exact mesh denominators, integer square-root corrections, transfer branch, and reuse of row data. Left endpoints never decrease within a degree. Each new degree resets the data at $S=1$. The transfer bound decreases across its branch point, so taking decreasing factors at the left endpoint is valid even for intervals crossing that point.

[Independent C++ check](independent.cpp) recomputes each secular summand as one rational number before rounding up. It uses a $2^{-40}$ arithmetic mesh and an independent covering of $[1,N]$ with endpoints on the $1/128$ grid. It rebuilds the column differences before summing in the opposite order, without caching row data. All comparisons use integers. The check depends on the same analytic inequalities.

Both sanitizer-enabled programs completed without any runtime sanitizer diagnostics. The independent checker verified all 4,602 values of $m$ and the full interval $1\le S\le N$ for each. Its two output rows are

~~~text
128..511  10608 intervals  max 307858455535/2^40  m=324  [357,476]/128
512..4729  168865 intervals  max 317758745188/2^40  m=1505  [13847,16154]/128
~~~
