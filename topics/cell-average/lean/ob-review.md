# Independent review of the obstruction for all total degrees

**Agent-assisted review, 26 December 2026. Pass for the conditional reduction.** I checked [SmallRules.lean](SmallRules.lean), the [separate target](ObstructionTest.lean) and [the proof](Obstruction.lean) against the original total-degree problem. I found no discrepancy in the degrees, weights, signs or quantifiers. The theorem is

$$
\neg\thinspace \mathrm{SingularValue}\ \Longrightarrow\ \mathrm{OriginalOCAD.Conjecture32P}.
$$

It leaves the exclusion of the stated interior obstruction unproved. The converse is not asserted. In particular, finding a tuple satisfying the obstruction would not by itself disprove the conjecture.

## What the conclusion covers

I compared [OriginalOCAD.lean](OriginalOCAD.lean) with Shumo Cui, Shengrong Ding and Kailiang Wu's [Conjecture 3.2, §3.7, printed p. 20 of arXiv:2212.05045v1](https://arxiv.org/pdf/2212.05045v1#page=20). The source includes both $P^k$ and $Q^k$. The Lean conclusion covers the entire ordinary total-degree part $P^k$, for every positive integer $k$ and real $\theta\in[-1,1]$. It makes no claim about the tensor-product part $Q^k$.

The domain is the closed reference square of [§3.3, p. 11](https://arxiv.org/pdf/2212.05045v1#page=11). For the paired edge means of [equation (3.20), p. 12](https://arxiv.org/pdf/2212.05045v1#page=12), the vertical pair $X$ fixes $x=\pm1$ and the horizontal pair $Y$ fixes $y=\pm1$. The denominator is $B_\theta=(1+\theta)X+(1-\theta)Y$. The normalized mean of the power with exponent $i$ on the interval is zero for odd $i$ and $1/(i+1)$ for even $i$. This agrees with the antiderivative formula in the independent statement and the moment table in the proof.

The finite monomial lists in the independent statement describe all polynomials of the required total degree. The predicate for admissible polynomials tests nonnegativity on the whole square. The two value sets retain $+\infty$ for a zero denominator, including the zero polynomial, as required by [Lemma 3.20, p. 16](https://arxiv.org/pdf/2212.05045v1#page=16). The constant $1$ has ratio $1/2$, so a common attained minimum must be finite. The conclusion requires a common real greatest lower bound attained by $q^2$, with $\deg q\le\lfloor k/2\rfloor$ and a point where $q$ has nonzero value. This includes criticality in the sense of [equation (3.47), p. 17](https://arxiv.org/pdf/2212.05045v1#page=17).

## Low degrees

I recomputed both certificates against the [definition of HasRule](OpenTest.lean). Write $C$ for the cell mean and $L=C-aB_u$. A node in the even-moment data denotes the average over its coordinate reflections. If either exponent is odd, both the corresponding moment of $L$ and the orbit average vanish. Thus the triangle of even moments through half degree $n$ controls all polynomials through total degree $2n+1$, including the cubic terms when $n=1$.

For $k=1$ the half degree is zero. Take $a=1/2$. The constant moment of $L$ vanishes because $B_u(1)=2$ independently of $u$. The empty rule is valid. The polynomial $q=1$ attains equality and is normalized at $(1,1)$.

For $k=2,3$ the half degree is one. For $0<u<1$ put $a=1/(4+2u)$. I obtain

$$
\begin{aligned}
L(1)&=1-2a=(2+2u)a,\\
L(x^2)&=\tfrac13-a\left((1+u)+(1-u)/3\right)=0,\\
L(y^2)&=\tfrac13-a\left((1+u)/3+(1-u)\right)=4ua/3.
\end{aligned}
$$

The two representatives $(0,0)$ and $(0,1)$ have weights $(2+2u/3)a$ and $4ua/3$. Their sum is $(2+2u)a$, both are positive and the coordinates obey the closed-square bounds. The second mass is shared equally between $(0,1)$ and $(0,-1)$ after reflection. The vanishing $x^2$ moment is the equality for $q=x$, with $q(1,1)=1$. The signs and the coordinate choice agree with the critical ratio in the authors' [Theorem 5.13, pp. 27–28](https://arxiv.org/pdf/2212.05045v1#page=27). The Lean proof uses its own two-orbit representation of these moments. Its lemma assumes only $0<u$, which suffices for the certificate arithmetic. The reduction uses it only for $0<u<1$.

The private lemma for a single term supplies the table functional for $x^i$ with degree bound $i$ in both cases. The disjunction in the proof covers exactly the three even test indices at half degree one. The [open-weight reduction](Reduction.lean) then supplies the original claim for all weights. In particular the low-degree branch does not require an obstruction hypothesis.

## Higher degrees and the single obstruction

For $k\ge4$ put $n=\lfloor k/2\rfloor\ge2$. I compared every field of the existential predicate in [ObstructionTest.lean](ObstructionTest.lean) with [InteriorNonvanishing](InteriorTest.lean). The tuple consists of this type of half degree, a positive unequal weight $0<u<1$, a normalized block optimizer $q$, and real coordinates $s,r$ in the **open** square. It requires both polynomials to vanish at $(s,r)$ and the residual of the divided-difference determinant to vanish there in the following sense.

The [block definition](BlockTest.lean) specifies $x$ parity $n\bmod 2$ and even $y$ parity, degree at most $n$, nonzero root polynomial, attainment of the block ratio, nonnegativity on the block and the full annihilation condition. The separate normalization is $q(1,1)=1$. The [second polynomial](SpatialTest.lean) is the prescribed one with $c=(1+u)a$, $d=(1-u)a$ and $a=\mathrm{blockRate}(n,u)$. Neither the rate nor the auxiliary polynomial is a free choice.

In [NodeTest.lean](NodeTest.lean) the first divided difference uses the $x$ coordinate at fixed variable $y$. The second uses the $y$ coordinate after fixing $x=s$. Writing $b$ for the second polynomial, the condition is

$$
(C-aB_u)\big((\mathrm{dx}_s q)(\mathrm{dy}_{s,r} b)
-(\mathrm{dx}_s b)(\mathrm{dy}_{s,r} q)\big)=0.
$$

The differences are polynomials, defined on the diagonal as well. This is a scalar obtained by applying the residual functional to the polynomial. It is distinct from a condition that the pointwise Jacobian vanish, and requires no division by a possibly zero Jacobian.

Assuming the global negation, the higher-degree proof takes arbitrary data from the interior test. A vanishing residual would give exactly the forbidden tuple with $n=k/2$. Hence the interior nonvanishing hypothesis holds at this half degree. The previously reviewed [via_interior](Interior.lean) then supplies every weight, including $0,\pm1$ and negative weights. In the lower-degree branch the negation of $2\le k/2$ leaves precisely $k/2=0$ or $1$. Thus no positive degree is omitted. The exported implication is global. Its contrapositive does not identify the weight of a possible failure with the parameter of the obstruction.

## Review boundary

This was an independent source and mathematical comparison. I relied on the earlier reviews of [reduction](reduction-review.md) and [via_interior](../sides/horizontal-review.md). I did not perform a separate build, export or kernel replay. Those checks belong to the verification record. The reviewed source digests are

```text
0251c4bc1c27567f027dd0ce455037d0987a976c8c39152d7206e2d5a682c454  SmallRules.lean
c96a1533fa372182e41b1d3224cddaf3834e9b4bc5b77f39fabfdc5806b658ed  ObstructionTest.lean
b19d253935c29abe262336ba8d04cb2cacf7d1c1fa4224e84f65ab4d0770934d  Obstruction.lean
33038337538a3fd7c0d4fbf09fbbafb3965bffa67cf9ff316a9cc8f755afd250  OriginalOCAD.lean
```

After review the coordinator removed one trailing empty line in each of the first three sources. Appending a newline restores each reviewed digest. The [source manifest](sources.sha256) records the files used for the final build.
