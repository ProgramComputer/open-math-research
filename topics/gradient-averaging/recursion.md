# A recursive upper bound for fixed averages under arbitrary positive steps

Research note for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). ProgramComputer with OpenAI Codex, 25 December 2026. [Independent agent-assisted review](junction-audit.md#checks-and-remaining-scope). No Lean or Rocq verification or priority claim.

The [junction theorem](junction.md) assumes the suffix endpoint attains the benchmark. To handle arbitrary schedules we keep a bound on a suffix **average** instead. We build the weights from right to left. At each stage the bound must allow a change of reference point so the next stage can use it.

## The estimate to preserve

A fixed average $Z$ of a run, with start $z$, has the required property with parameter $P\ge1$ if

$$
2P(f(Z)-w)\le\Vert z-Y\Vert^2
$$

whenever $Y,w$ are a convex combination of lifted data $(x_j-g_j,f_j-\Vert g_j\Vert^2/2)$ of arbitrary additional sites on the same function, possibly including the zero minimizer. The pair $(0,0)$ recovers the usual gap bound. The empty run has this property with $P=1$ by interpolation and a completed square. An endpoint sharp at the benchmark has the property with $P=1+2T$ by the translated-reference argument in [the junction proof](junction.md#a-suffix-bound-with-a-translated-reference-point). That argument permits any convex combination in place of $\alpha(y,u)$.

## Adding a step and a prefix

Suppose a prefix of total length $r$ satisfies [(P)](prefix-affine.md#setup-and-prior-results), followed by a step $a$ and a suffix with the property above. Put $D=1+r$, $b=a-1$. At the end of the prefix let $x$ be the iterate, $g$ its gradient, $y=x-g$ and $u=f(x)-\Vert g\Vert^2/2$.

The prefix potential also holds with the reference pair $(Y,w)$ in place of the minimizer, replacing the norms of $x_0,x$ by those of $x_0-Y,x-Y$ and $f(x)$ by $f(x)-w$. For $r>0$, apply the same orthogonal repair as for (1) of [the junction proof](junction.md#a-suffix-bound-with-a-translated-reference-point) with a scalar block of constant gradient one starting at $D+1$. Its last lifted value is one, so all return comparisons have strictly positive slack and the potential is exact. For $r=0$ the potential is an identity. Each finite-site comparison against the translated star follows from the convex combination of comparisons at the additional sites.

The lifted inequalities $u-w\le g\cdot(y-Y)$, $f(y)-w\le u-w$ and $2(f(y)-w)\le\Vert y-Y\Vert^2$ continue to hold by interpolation and smoothness. For the last one, smoothness at $x_i$ bounds $f(y_i+y-Y)$ by $u_i+\Vert y-Y\Vert^2/2$. Take the weighted sum and use convexity at the barycenter $y$.

Now apply the calculations (1)–(3) in [the junction proof](junction.md#a-suffix-bound-with-a-translated-reference-point) with the translated reference, using the suffix estimate at the convex combination $(1-\alpha)(Y,w)+\alpha(y,u)$. The output changes only on the crossing side. The new average also has the required property. In the last two rows below let $R=b/D$. The updated parameter $P'$ is as follows.

| Condition | $P'$ |
| --- | --- |
| $2b^2+Pb\le PD$ | $P+2(D+b)$ |
| $2b^2+Pb>PD$ and $R\le1$ | $P/R+2D$ |
| $R>1$ | $(P-1)/R^2+D+1+D/R$ |

In the first case retain $Z$. In the second and third cases use $(PZ+c' y)/(P+c')$, where $c'=R^2P'-P$. This follows from the crossing calculation with $c'=c$ for $R\le1$ and $c'=c+R^2-1$ for $R>1$, saving also the term $(R^2-1)\Vert y-Y\Vert^2$ there. In all cases $P'\ge1$ and the output weights are convex. The new worst gap is at most $1/(2P')$ at unit radius.

## Using the bound

One can therefore start at the right with the empty schedule and apply this rule to every positive schedule, even using empty prefixes at every stage. If the bound $1/(2P')$ is strictly below any attainable endpoint value, the average improves the endpoint guarantee. If the bound equals the full Huber benchmark, the output must be the endpoint, since the Huber example makes every other average strictly worse. In this case the endpoint is sharp. This recursion by itself need not decide the remaining cases.

For example, with $(h_0,h_1)=(2,2)$ the empty-prefix recursion gives $P=1,3,5$, hence $1/10$. In this example the quadratic witness alone already gives an endpoint gap of $1/2$. For the dimension-separation schedule $(9/5,19/10,6/5)$ the successive scores are $1$, $17/5$, $52/9$, and $83/9$. The bound $9/166$ beats the planar endpoint witness $119/2000$ in [the dimension-separation example](gap-example.md) but exceeds the scalar Huber value $5/108$.

More explicitly, $y_1=(9x_1+10x_2)/19$ and $y_0=(4x_0+5x_1)/9$. These scores use $Z_1=(85x_3+32y_1)/117$ and $Z_0=(325Z_1+7y_0)/332$. The [junction checker](check_junction.py) verifies these scores and weights. The two-point average in the other note has a separate proof.
