# Independent review of the local–global conjecture

**Agent-assisted review, 20 December 2026.** I independently reconstructed the argument from all thirteen Lean source files. I find no mathematical gap. `PowerOrder.resolution` settles the full strict equivalence of Conjecture 1 for power costs, including $0\lt p\lt1$ with the longer job preferred.

## Statement and ties

I checked the [journal record](https://doi.org/10.1007/s10951-015-0466-5) for Bansal, Dürr, Thang and Vásquez. The publisher provided only a preview. I used [arXiv v5, §3, p. 4](https://arxiv.org/pdf/1304.6188v5#page=4) for the conjecture, §§2–3 for the pairwise quantifiers and [§5, equation (2), p. 8](https://arxiv.org/pdf/1304.6188v5#page=8) for strictness. [Theorems 1–3, pp. 9–14](https://arxiv.org/pdf/1304.6188v5#page=9) establish which cases remained despite the reversed case summary on p. 4.

For $f(x)=x^p$, $p\gt0$, write $i=(a,u)$ and $j=(b,v)$ with positive durations and nonnegative weights. `Local` compares $ij$ strictly against $ji$ at every real start $t\ge0$. `Global` excludes every $AjBiC$ from optimality in every finite instance. A cheaper permutation is exactly the required witness. Equal job parameters cause no ambiguity because occurrences can be relabeled without changing costs. The claim neither forces a direct swap to succeed nor infers universal dominance from one fixed instance.

A finite-time tie matters. With $p=1/2$, $i=(16,2)$ and $j=(9,1)$, both orders cost $13$ at zero despite distinct durations, weights and Smith ratios. The weak endpoint test in Lemma 7 would accept this pair. Equation (2) and both formal predicates reject it.

## Reconstruction

For necessity at zero use just the pair. For $t\gt0$, prepend a job of length $t$ and weight equal to the cost of $ji$ starting at $t$ divided by $f(t+\min(a,b))-f(t)$. Any delay costs at least the whole pair budget. A cheaper order must retain that first job and reverse the pair. If §5 genericity is imposed on auxiliary jobs too, split $t$ into two distinct positive lengths avoiding $a,b$. Force them first and second by choosing weights backwards, each large enough that any delay costs more than the remaining suffix, avoiding finitely many weight and Smith ties. This optional restriction is a paper corollary. Lean permits arbitrary contexts.

For sufficiency, improving $jBi$ preserves the suffix start. Write $y=t+\mathrm{span}(B)$ and $\Delta_d(s)=f(s+d)-f(s)$. For $a\le b$, mix $iBj$ and $ijB$ with first coefficient $c=\min(1,u/v)$, taking $c=1$ if $v=0$. Local order or monotonicity bounds each middle cost. The endpoint saving equals the strict adjacent saving plus $(u-cv)(f(y+a+b)-f(t+a+b))$.

For $a\gt b$, $\Delta_a/\Delta_b$ decreases weakly for $p\ge1$ and increases weakly for $p\lt1$. I checked this from the logarithmic derivative of $\Delta_d$ at positive $s$ using the secant slope from $s/(s+d)$ to $1$. In the convex case taking the large-time limit of local comparisons gives $u\ge av/b$. Assuming optimality, moving each prefix ahead of $j$ costs a nonnegative amount. The normalized secant comparison in `transfer_convex` bounds each corresponding cost increment for $i$ below by the increment for $j$ times the ratio at that prefix end. Summation by parts uses the nonnegative prefix costs for $j$ and decreasing multipliers bounded below by one. The total for $i$ is therefore at least that for $j$. Strict adjacency at $y$ then makes $iBj$ cheaper.

For $0\lt p\lt1$ and nonempty $B$, mix $Bij$ and $iBj$ with first coefficient $c=1-\Delta_b(y)/\Delta_a(y)$. Ratio monotonicity bounds every middle contribution. For the endpoints let $L(x,z)$ be the log secant slope and $k=(1-p)/2$. Convexity of $f'$ gives $L_x\le L_z$. Clearing denominators in $L_z\le-k/z$ and $L_x+L_z\ge-k/x-k/z$ gives the same inequality, whose residual vanishes at $z=x$ and has derivative $(1+p)(f(z)+f'(z)(x-z)-f(x))\ge0$ by concavity. Thus

$$
L(t+a+r,y+a+r)-L(t+b,t+a+r)-L(y+r,y+a)
$$

has derivative at least $k/(y+a)-k/(y+a+r)\ge0$ for $0\le r\le b$. All arguments are positive even for $t=0$. Exponentiating the endpoint comparison gives `three_secants`. Multiplying by $u$ and combining with strict adjacency at $t$ gives strict endpoint savings, so one actual permutation improves. Empty $B$ needs only adjacency.

This review covered the mathematical argument and statement correspondence. I did not run a Lean build, audit the exported proof or replay a kernel.
