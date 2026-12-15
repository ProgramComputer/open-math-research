# A sample-free policy for weighted reusable matching

## Statement

In the [model of Bei, Tang and Wu, §2, pp. 5–6](https://arxiv.org/pdf/2610.01993v1#page=5), a request reveals its neighbors at each integer time. Each resource $v$ starts free, has one unit and pays $c_v\ge0$ per assignment. A use at $s$ reveals its positive integer duration $d$ after commitment and blocks later uses until $s+d$. Draws are independent with one law per resource. An oblivious adversary fixes the request sequence.

**Theorem.** There is one randomized online priority rule, independent of the duration laws, that earns in expectation at least $(1/2+\varepsilon/100)M$ for the universal $\varepsilon$ below. Here $M$ can be the value of **any** feasible solution of the following occupancy linear program. Let $z_{vt}$ vanish on incompatible pairs, be nonnegative and satisfy

$$
\sum_v z_{vt}\le1,\qquad
z_{vt}+\sum_{s\lt t}z_{vs}\Pr(D_v\gt t-s)\le1,\qquad
M=\sum_{vt}c_v z_{vt}.
$$

The expected assignment indicators of every nonanticipating benchmark are feasible. For the second inequality, being assigned at $t$ and still being busy from each earlier start are mutually exclusive events. The probability of each earlier busy event factors because the duration is drawn after commitment. The benchmark may know the laws and all requests. Conditioning on any private seed also allows randomized benchmarks. This proves the guarantee asked for in [§6, p. 23](https://arxiv.org/pdf/2610.01993v1#page=23).

## Policy

Set $J=1{,}999{,}999$, $K=100+2^J$, and $\varepsilon=1/K^2$. Independently for each resource draw a discount variable $g_v$ with the following law.

| Value | Probability |
|---|---|
| $0$ | $1/20$ |
| $1$ | $189/200$ |
| $2^j$ for $1\le j\lt J$ | $1/(200\cdot 2^j)$ |
| $2^J$ | $1/(100\cdot 2^J)$ |

Use the free compatible resource with maximum score $s_v=c_v(1-\varepsilon g_v)$, breaking ties by a fixed label order. Reject if none is available. Only the private discounts are randomized by the policy. We have $c_v/2\le s_v\le c_v$. Summing the geometric tail gives

$$
G=\mathbb E g_v\ge10000,\qquad
x\Pr(g_v\ge x)\le1\quad(x\ge0),\qquad
x\Pr(g_v\ge x)\le1/100\quad(x\gt2).
$$

Indeed the probability at or above $2^j$ is $1/(100\cdot 2^j)$ for $1\le j\le J$, and these levels contribute $(J+1)/200$ to the mean.

## Scan inequality

Write $v\prec u$ when $v$ precedes $u$ in the strict priority order. For fixed discounts let $A_{vt}$ be the probability of assigning $v$ at $t$, averaging only durations. Put $F_{ut}=1-\sum_{v\prec u} A_{vt}$. Assignments to a common initial segment of the order depend only on that segment's durations and order. This follows by induction on time. In particular, if only $u$ changes priority and $v$ precedes it in both orders, the assignment probability for $v$ is unchanged.

We use the residual scan idea of [Bei, Tang and Wu, Lemmas 3.1 and 4.1](https://arxiv.org/pdf/2610.01993v1#page=6). For any nonnegative vector $h$ dominated by either $z_{v\cdot}$ or $\mathbb E A_{v\cdot}$, with expectation over discounts, we claim

$$
\sum_t h_t F_{vt}\le \sum_t A_{vt}. \tag{1}
$$

Condition on all other resources' duration tables. The predecessors of $v$ leave a fixed subset of the original slots. Mask $h$ to this subset, retaining original arrival times. The masked vector still satisfies the occupancy inequalities by nonnegativity, since the averaged policy itself is feasible. The conditional greedy marginals fill the occupancy constraint with equality at every remaining compatible slot.

For a vector $x$, write $C_x(t)=\sum_{s\le t} x_s$ with zero before the start and write $\lambda_x(t)$ for its occupancy left side. Then $C_x(t)=\lambda_x(t)+\mathbb E C_x(t-D_v)$. At a remaining compatible slot this identity proves cumulative dominance of greedy over the masked vector by induction. Elsewhere the masked increment is zero. Average the final count inequality to obtain (1).

The table representation uses independent potential draws for each resource and time. A policy looks at a cell only upon assigning it. Conditional on any observed history, this gives exactly the next fresh draw in the successive-use model. Draws longer than the horizon are indistinguishable for the priority policy. The benchmark may use the exact value in later decisions, and the occupancy argument still applies.

## Accounting

All remaining expectations average the discounts. Let $W=\mathbb E\sum_{vt} c_v A_{vt}$ and $X=\mathbb E\sum_{vt}g_v c_v A_{vt}$. Call a triple $(u,t,v)$ early if $v\prec u$. Its mass at the realized priorities is $z_{ut}A_{vt}$. Let $L$ and $C$ be the expected sums over early triples of mass times $c_u$ and $c_v$, respectively. Put $B=W-C\ge0$. For any nonnegative weights on assignments, the total early charge using the actual assigned resource is at most the full weighted payment, since $\sum_u z_{ut}\le1$.

Select an early triple when both $s_v\lt c_u$ and $c_v(1-\varepsilon)\lt c_u$. Write $p_{utv}$ for the expectation of $A_{vt}$ times the indicator of this event, including the early condition. Set $p_{ut}=\sum_v p_{utv}\le1$ and $P=\sum_{ut} z_{ut}c_u p_{ut}$.

We first establish

$$
M-L\le W,\qquad
\varepsilon(X+2KB)\le W-L+\varepsilon M,\qquad
\varepsilon(0.94M-W-3P)\le W-L. \tag{2}
$$

The first follows from (1) with $h=z_{u\cdot}$ and weights $c_u$.

For the second fix $u,t$ and all discounts except $g_u$. If $v$ is early, it remains early at the largest possible $g_u$ and its assignment probability there is the same. These reference probabilities sum to at most one. When $c_u-s_v\gt0$, early priority requires $g_u\ge(c_u-s_v)/(\varepsilon c_u)$. The first tail bound therefore gives an expected early score deficit at most $\varepsilon c_u$ after summing over $v$. Nonpositive deficits need no bound. The total early score is consequently at least $L-\varepsilon M$. The remaining assignments have scores at least $2\varepsilon K$ times their rewards. The full score is $W-\varepsilon X$, proving the second inequality.

For the third, write $I_v$ for the indicator of $g_v=0$ and $S$ for selection on an early triple. On such a triple consider

$$
\varepsilon(c_u-3c_u S-c_v I_v)-(c_v-c_u).
$$

If unselected and $g_v=0$, then $c_v\ge c_u$. If unselected and $g_v\ge1$, then $c_v(1-\varepsilon)\ge c_u$. Both cases give a nonpositive expression. If selected, positivity requires $c_u-c_v\gt2\varepsilon c_u$. The expression is at most $c_u-c_v$, and early priority requires $g_u\ge(c_u-c_v)/(\varepsilon c_u)$. The second tail bound and the same reference probabilities bound the expected positive contribution by $\varepsilon c_u/100$. No division is needed when $c_u=0$.

The early charge for $c_v I_v$ is at most the full zero-discount payment. Applying (1) with weights $c_u(1-I_u)$ shows that the positive-discount payment is at least $0.95M-L$. Thus the zero-discount payment is at most $W+L-0.95M$. Summing the last displayed estimate, then using $C\le W$, gives the third inequality of (2).

## A second use of the scan

We now prove

$$
\frac{G}{40}(0.15P-0.01M)\le X+2KB. \tag{3}
$$

Let $H_{ut}=I_u F_{ut}$. If the owner $u$ is given discount zero, every selected resource lies strictly behind it. Each resource now preceding $u$ already preceded it and keeps its assignment probabilities. Hence, holding the other discounts fixed, the survival probability at zero dominates the total selected probability at every possible discount of $u$. Averaging gives $\mathbb E H_{ut}\ge p_{ut}/20$.

For any $v$ with $p_{utv}\gt0$, we have $u\ne v$, $c_v\ge c_u/2$ and $c_v(1-\varepsilon)\lt c_u$. Conditional on the other discounts, $H_{ut}$ is constant over all positive values of $g_v$. Indeed it vanishes unless $g_u=0$, in which case $v$ lies strictly behind $u$ for every such value. Since $\mathbb E[I_v H_{ut}]\le\mathbb E[I_v I_u]=1/400$, it follows that

$$
\mathbb E[g_v H_{ut}]\ge G(\mathbb E H_{ut}-1/400)
\ge G(p_{ut}-1/20)/20.
$$

For fixed priorities put $B_{ut}=\sum_{w\not\prec u}c_w A_{wt}$. The gap $F_{ut}-F_{vt}$ is at most the mass of resources preceding $v$ but not $u$. Each such resource pays at least $c_v/2$. Consequently

$$
(c_u/2)g_v H_{ut}\le I_u c_v g_v F_{vt}+2K B_{ut}.
$$

Multiply by $p_{utv}$ and sum over $v$. Use $p_{ut}\le1$ for the last term. Average, multiply by $z_{ut}$ and sum over $u,t$. The first term on the right contributes at most $X$ by (1), since for each $v$ the vector $h_t=\sum_u z_{ut}I_u p_{utv}$ is dominated by $\mathbb E A_{vt}$. The remaining term contributes at most $2KB$ because $\sum_{ut}z_{ut}\mathbb E B_{ut}\le B$. The lower bound on the left gives (3) using $p(p-1/20)\ge0.15p-0.01$, equivalent to $(p-0.1)^2\ge0$.

## Conclusion

Suppose $W\lt(1/2+\varepsilon/100)M$. By (2), $W-L\lt\varepsilon M/50$ and $W\le0.51M$. The last inequality in (2) gives $P\gt M/10$. Now (3) forces $X+2KB\gt1.25M$, while (2) gives $X+2KB\lt1.02M$. This is impossible.

The additive constant is positive but extremely small. The argument answers an information question and gives no measured improvement over greedy in a deployed scheduler.
