# From common zeros to the closed square question

**Partial Lean verification of [Cui, Ding and Wu’s Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20).** Lean now checks six conditional routes to the original conclusion at **all** weights. None supplies all its input data for arbitrary degrees.

* [All total degrees](Obstruction.lean) reduces [the original statement](OriginalOCAD.lean) to absence of [one interior obstruction](ObstructionTest.lean). This uses [the small rules](SmallRules.lean) below degree four. See the [review](ob-review.md).
* [Interior test](Interior.lean) uses the [boundary theorem](../sides/README.md) to leave just the [nonzero residual condition](InteriorTest.lean) for $k\ge4$.
* [Spatial test](Spatial.lean) constructs [the two polynomials](spatial.md) for $k\ge4$ and reduces the problem to [two exclusions](SpatialTest.lean) when $0<u<1$. See the [optimizer and spatial review](spatial-review.md).
* [Polynomial family](Family.lean) derives the starting nodes from [orthogonality](start-rank.md#2-how-to-start-at-one-side). At simple nodes it proves [the leading rank test](start-rank.md#1-why-simple-nodes-suffice-for-rank) automatically.
* [Continuation](ContinueRule.lean) starts at $u=1$. It requires a continuous family with the stated degree and moment conditions, an initial configuration, and two exclusions for $0<u<1$. See the [hypotheses and proof](continuation.md#3-propagation-from-one-end).
* [Intersections](Intersections.lean) constructs the integration weights from the [pointwise tests](continuation.md#2-a-test-at-one-parameter). It needs no continuity in the parameter.
* [Open-weight reduction](Reduction.lean) accepts [even moments and a saturating square](OpenTest.lean) at each positive unequal weight. This last route also permits rules with a variable number of points.

ProgramComputer with OpenAI Codex, 26 December 2026. See the [verification record](verification.md), [independent statement comparison](statement-review.md), [open-weight review](reduction-review.md) and [path review](path-review.md).

## What the open-weight reduction asks for

Fix a total degree $k$ and put $n=\lfloor k/2\rfloor$. Write $C$ for area average on $[-1,1]^2$, $X,Y$ for the paired vertical and horizontal edge averages, and $B_u=(1+u)X+(1-u)Y$.

Suppose that for every $0<u<1$ we can choose a real number $a$, finitely many points $(x_l,y_l)$ in the square, nonnegative weights $w_l$ and a polynomial $q$ of degree at most $n$. The data may depend on $u$. Require $q(1,1)=1$ and

$$
C(q^2)=aB_u(q^2).
$$

For $i,j\ge0$ with $i+j\le n$, require

$$
\frac{1}{(2i+1)(2j+1)}
-a\left(\frac{1+u}{2j+1}+\frac{1-u}{2i+1}\right)
=\sum_l w_l x_l^{2i}y_l^{2j}.
$$

Then for every $-1\le\theta\le1$ the infimum of $C(p)/B_\theta(p)$ on the full cone of nonnegative polynomials of total degree at most $k$ is the infimum on the squares of degree at most $2n$. Both have a common nonzero square minimizer. The value at a zero denominator is $+\infty$. This is [the separately specified statement](OriginalOCAD.lean) at degree $k$.

## Why the missing weights follow

Average each node over its four coordinate reflections. This gives the residual $C-aB_u$ on the even moments, and both sides vanish if either exponent is odd. By linearity $C(p)\ge a B_u(p)$ on the entire nonnegative cone. For the given $q$, equality and nonnegativity of the traces give

$$
C(q^2)B_u(p)\le C(p)B_u(q^2). \tag{1}
$$

Exchange axes to get (1) for $-1<u<0$. The remaining issue is attainment at $0,1,-1$. Following the individual cubature points would require a fixed number of labels and convergence of the weights. We can avoid both requirements.

Rescale each $q$ to have coefficient absolute sum one. This preserves (1). As $u$ tends to the desired $\theta$, select a subsequence of the finitely many coefficients converging simultaneously. The limit $Q$ still has coefficient absolute sum one. Each side of (1) is a finite expression in those coefficients and the weight parameter, so (1) holds for $Q$ at $\theta$ and every fixed admissible $p$.

We prove $C(Q^2)>0$ below. Taking $p=1$ gives $B_\theta(Q^2)\ge2 C(Q^2)>0$. Division proves the claim for every finite quotient. Infinite quotients impose no further condition. This argument does not require the original corner normalization to survive the limit.

## Recovering a polynomial from its moments

The proof uses exact monomial integrals and finite sums. [The power estimate](Riemann.lean) bounds the unnormalized error of $N$ right-endpoint samples of $x^d$ on $[0,1]$ by one. Indeed on each interval, the secant slope of $x^{d+1}/(d+1)$ lies between the two endpoint powers, and the gaps telescope. By reflection and linearity each fixed polynomial has bounded unnormalized error, independently of $N$. A polynomial nonnegative on the interval therefore has nonnegative average. Apply this twice for the area and once for each trace.

If $C(Q^2)=0$, then $C(Q x^a y^b)=0$ for every $a,b$. To see this, put $m=C(Q x^a y^b)$ and expand the area average of $(Q-m x^a y^b)^2$. The result is at most $-m^2$, since $C(x^{2a}y^{2b})\le1$.

Why does this identify the coefficients? In one variable, shifting exponents by $2s+d$ with $d=0,1$ isolates each parity. On the retained indices the moment row is $1/(i+2s+d+1)$. If a finite linear combination vanishes for all large $s$, eliminate an index $i_0$ by comparing a fixed shift $u$ and later shifts $v$ of the same parity, including the added one. Use

$$
\frac{1}{v-u}\left(\frac{i_0+v}{i+v}-\frac{i_0+u}{i+u}\right)
=\frac{i-i_0}{(i+u)(i+v)}.
$$

The new coefficients acquire factors $(i-i_0)/(i+u)$, zero only at $i_0$. Induction recovers all other coefficients, and the original identity recovers the last one. The [formal elimination](CauchyRows.lean) allows repeated indices by working with the linear functional on monomial values. Apply [the two parity tests](ShiftMoments.lean) in each coordinate. Consequently every coefficient of $Q$ vanishes, contradicting its normalization.

[Return to the complete investigation](../README.md).
