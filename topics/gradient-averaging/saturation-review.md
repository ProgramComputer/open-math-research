# Independent review of the sharp-crossing interval

Agent-assisted mathematical review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. I reviewed the draft of [saturation.md](saturation.md) at SHA-256 `c4d24af650a64a1b88da36e6f8321021a009330909628135202fff5f0ce272fc` and [check_saturation.py](check_saturation.py) at `8de9ddea72b905644cd25dd9a90a6f59caf340e84698eb66a5b739771dd7e383`. I had no role in developing the argument. No Lean or Rocq verification.

**Verdict.** Pass for the stated partial result. The interval criterion works for every positive finite prefix and suffix in unrestricted dimension, including either empty schedule. For the prefix $(3/2,7/4,3/4)$ the claimed interval and the strict improvement hold, including at its smallest sharp crossing. The proof gives one choice of weights per schedule, uniform over all instances and dimensions. The suffix must attain the Huber bound for its own endpoint.

The [normalized model](summary.md) agrees with the objective-gap part of [Anonymous, v0.1.0-candidate, §15, Conjecture 1, p. 19](https://doi.org/10.5281/zenodo.25459872) after dividing that score by two. I compared the statement with the local text of the release. The comparison is with the actual worst endpoint gap. Proposition 2, p. 7, is a related sufficient condition using a positive multiple of a squared norm. At the critical crossing here the proof instead uses vanishing on the set of maximizers and compactness.

## The two implications

I rechecked the ingredients of [the junction characterization](junction.md#converse-at-the-junction-and-a-test-for-every-sharp-crossing) used here. Ordered comparisons with the zero site are $I_{i\star}=u_i$ and $I_{\star i}=v_i$. They add under orthogonal direct sums. Scaling a block by $M$ scales its values and all its comparisons by $M^2$.

* For the translated suffix estimate, finite comparisons are unchanged. Each new $I_{\star j}$ is $(1-\alpha)I_{\star j}+\alpha I_{nj}$. For $T>0$ a Huber block started at one has $u_j\ge T/P^2>0$ and attains the endpoint bound. Scaling it repairs all missing $I_{j\star}$ and subtracting its equality proves (1). For $T=0$ the translated comparison into the only site suffices by completing a square.
* Conversely, attach the constant-gradient prefix with $g=-z/b$ to arbitrary suffix data starting at $z$. The crossing block makes the two directions of every needed comparison strict for $T>0$, except those of the form $v_j$ at the junction, which already hold. The empty suffix is automatically sharp.
* For a prescribed prefix, minimizing $A(\alpha)=\Vert z-\alpha y\Vert^2+2P\alpha u$ gives $k=(z-\alpha y)/P$. The first-order conditions for moving toward $0,1$ are $-\alpha(u-k\cdot y)\ge0$ and $(1-\alpha)(u-k\cdot y)\ge0$. These give the two comparisons into the constant-gradient suffix that the crossing block cannot repair. The reverse comparisons for $T=0$ are convex combinations of existing comparisons. For $T>0$ the block contributes a strictly positive term with factor $2T-s\ge T$ at elapsed length $s$. The same $\alpha$ works on that block because its $y=u=0$. This proves the pointwise minimum bound. The unrestricted normalized prefix Gram set is compact and convex. The residual is affine in Gram entries and values, and continuous convex in $\alpha$. Minimax supplies one common $\alpha$ for (4).

For $q=D(1-\alpha)/b$, expansion of the residual of (4) after dividing by $b^2/D^2$ gives $W(q)$ plus $2D(1+q+Pq/b-DP/b^2)u$. This agrees with (6). The genuine scalar prefix with $u=y=\varepsilon>0$ forces the coefficient to be nonnegative. Conversely that sign suffices when $q$ passes the relaxed test.

The necessity of the relaxed test requires an extra step. Write $s_i=\sum_{j=i}^{n-1}h_j$. In the enlarged data, $u_i$ becomes $u_i+s_iM^2-u$, so the last value is zero and every earlier one eventually becomes positive. The new coordinate has constant gradient $M$ and lifted value $M\widehat y_i$, hence changes neither finite comparisons nor $v_i$. Interpolation applies to the combined data. Its additional contribution to $W(q)$ is exactly

$$
(DM-u/M)^2-q^2u^2/M^2-D^2M^2+2Du=(1-q^2)u^2/M^2.
$$

Dilation removes the start restriction *before* sending $M$ to infinity. Thus one obtains the relaxed bound even for a history with arbitrarily negative final $u$. The proof works also for $n=0$.

Each superlevel test is closed and convex in $q$ by concavity. A zero-gradient history bounds $q$ by one. If the resulting interval is $[q_-,q_+]$, then $D/b-\rho=(D+b)/(P+b)>0$. Hence intersection is equivalent to $q_-\le D/b$ and $\rho\le q_+$. The latter is $(1+q_+)b^2+q_+Pb\ge DP$, with a strictly increasing left side for $b>0$. At its positive equality root $q_+=\rho<D/b$, so the asserted range is nonempty, including when $q_-=q_+$. The case $q_-=0$ has no finite upper bound.

## Certificate and equality

I reran [the finite-pair checker](check_finite_gap.py) on Python 3.13.5. The scaled residuals $11650,-290$ confirm the example in [finite-gap.md](finite-gap.md). It violates the primitive test (Z). The equivalence with universal (P) uses [the separate translation argument](prefix-affine.md#4-an-exact-characterization-of-the-prefix-hypothesis).

I ran the supplied saturation checker with assertions enabled via `runpy.run_path('check_saturation.py')` under Python 3.12.16 and SymPy 1.14.0. To repeat the script from this directory, run `uv run --no-project --no-cache --with sympy==1.14.0 python -B check_saturation.py`. It printed `PASS. Positive flow, quadratic identity and matching relaxed equality.` I checked the sign logic. Each nonnegative integer power is nondecreasing on the positive isolating interval. The signed term bounds therefore enclose each numerator and denominator, and $s,e$ are positive where used as divisors. Also $p'(s)=s(184437s-334800)>0$ there. The root is about $3.9988480171$ and $q_{\star}$ about $0.8943807959$.

I separately expanded the identity with arbitrary $q$ and independent lifted values $u_i$. I reconstructed the iterates forward from $x_0=y+5g+h^{\mathsf T}\delta$ and used $f_i=u_i+g_i^2/2$ and the original comparisons $f_i-f_j-g_j(x_i-x_j)-(g_i-g_j)^2/2$ in one coordinate. With $\Delta=891s^2-720s-7840$, subtracting the proposed right side from the left **before** imposing the cubic gave exactly

$$
\frac{p(s)}{120\Delta}\left(\delta_0 y+\frac{\delta_1^2}{s}\right).
$$

Thus the symmetric matrix has the stated half-coefficient in the mixed entries. I also checked $(ez)'=-p(s)/(97200s^2)$. In the matching example the basis has positive squared lengths $1,se$. The checker verifies all 16 ordered comparisons. The only positive entries occur at $(0,2),(0,3),(2,1),(3,0)$, outside the support of $L$. With $V=\delta_2=0$ this gives $W(q)=q_{\star}^2-q^2$. Its $u_3=-2/5$ is allowed only in the relaxed test.

The positive determinant and $m>0$ force $V=\delta_2=0$ at equality. All $v_i$ vanish. The comparisons $I_{10},I_{13}$ give $\delta_0\cdot y_1=\delta_1\cdot y_1=0$, so $e>0$ forces $y\cdot y_1=0$. Also $I_{31}=0$ gives $\delta_1\cdot y=0$. The recurrence for $y_1$ therefore gives $u_3=g\cdot y=-2\Vert y\Vert^2/5$. A genuine maximizer must have $y=0$. For $q<q_{\star}$ the extra positive coefficient of $\Vert y\Vert^2$ already gives this.

## Uniform improvement and limits

The threshold relation implies $2b^2+Pb-5P\ge(1-q_{\star})b(b+P)>0$. Multiplication by $5+b$ gives the sign of the difference between the crossing and Huber values. The chosen $q=\max(0,\rho)$ belongs to the required intersection. At any endpoint maximizer every inequality in $2P f_N\le A(\alpha)\le(b/5)^2\Vert x_0\Vert^2\le(b/5)^2$ is tight. Equation (6) thus forces $W(q)=0$ and the preceding argument gives $y=0$.

Compactness now makes $\Vert y\Vert^2\le U$ uniform near the maximizing face. Take $C>0$ bounding $\Vert y\Vert^2/2$ on the **entire** normalized feasible set. Smoothness and convexity give a uniform reduction of at least $\min(\theta U/2,\eta/2)>0$ under the stated choice of $\theta$. When $T=0$, the weight at $x_4=x_N$ combines with the endpoint weight. No new query is needed.

As a transcription test I also evaluated the repair in exact rational arithmetic. I used the four prefixes $(),(1),(3/2,7/4,3/4),(1/3,3,2,7/4)$, start $(3,-2)$, diagonal Hessians from $\lbrace 1/3,1/2,3/4\rbrace\times\lbrace 1/4,1,2/3\rbrace$ and common downward value shifts $0,1/9,100$. The 108 final lifted values were positive in 50 cases, negative in 56 and zero in two. With $M=100$ all 1,998 ordered comparisons including the star passed. On the product grid $b\in\lbrace 1/5,2,5\rbrace$, $P\in\lbrace 1,7/3,4\rbrace$, $\alpha\in\lbrace 0,2/3,1\rbrace$ all 2,916 repair identities and 5,832 expansions of (6) passed.

The proof leaves open general prefixes at their smallest sharp crossing above the benchmark. It also leaves open schedules whose endpoint exceeds every single-crossing witness and the benchmark, including schedules for which this distinguished crossing fails to be sharp. The interval criterion classifies sharpness, without classifying averaging on that complement. No gradient-norm conclusion follows.
