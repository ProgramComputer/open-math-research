# Two-stage random greedy rounding of a fractional matching

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Reviewed matching theorem.** [Agent-assisted blind review](blind-review.md) covers the rounding theorem and transfer. The [companion note](extension.md) gives two sufficient cover conditions with a [separate agent-assisted review](cover-review.md). Lean and Rocq coverage is ⬜ None. No priority claim.

## Statement and transfer

Let $H$ be a finite 3-uniform hypergraph. Give each triple $e$ weight $x_e\ge0$ such that $S_v=\sum_{e\ni v} x_e\le1$ at each vertex. Discard the zero-weight triples. Suppose the bipartite incidence graph on vertices and remaining triples has girth at least 540, equivalently Berge girth at least 270. Forests qualify. There is no degree bound. Then the maximum number of disjoint triples satisfies

$$
\nu(H)\ge(3/4+10^{-14})\sum_e x_e.
$$

For [Tuza's question](https://doi.org/10.1007/BF01787705), use graph edges as vertices of $H$ and triangles as triples. A matching in the support gives edge-disjoint triangles even in the presence of additional triangles. Suppose the $m\gt 0$ edges on triangles admit a fractional triangle decomposition, meaning $S_v=1$ there, with the stated support girth. Then $\nu\gt m/4$. Color the graph vertices by independent fair bits. Edges between colors contain no triangle, so some choice leaves at most $m/2$ active edges within colors. These meet all triangles, giving $\tau\lt 2\nu$. If $m=0$ both numbers vanish. More generally, a certified upper bound $\tau\le 1.5\sum_e x_e$ suffices. For instance, if an optimal fractional cover gives every active edge weight strictly below $1/2$, all active weights must be positive by the triangle inequalities. Any optimal fractional packing then saturates them by linear programming duality. Its positive support must still meet the girth hypothesis.

The cut argument allows additional triangles outside the selected support. Removing the girth requirement invalidates the rounding theorem. On $K_4$ give all four triangles weight $1/2$. The maximum packing is one. On $K_5$ give all ten triangles weight $1/3$. The maximum is two. Both satisfy Tuza at equality.

### Range and a nonintegral example

The rounding conclusion also applies to rank at most three with nonempty edges. Pad each short edge to size three using fresh private vertices. This preserves every matching, adds only leaves in the incidence graph and keeps the loads feasible. In applying this to a graph, a graph edge may be omitted from a triangle in the support only when no other supported triangle uses that graph edge. Otherwise the projection can destroy conflicts.

Here is an infinite test family for the hypergraph theorem alone. For each integer $g\ge270$ there is a finite simple nonbipartite cubic graph $J$ of girth at least $g$. To construct it, start with the ball of radius $g$ in the cubic tree with a proper edge coloring by three colors. On its vertices let three permutations swap endpoints along edges of the corresponding color and fix vertices lacking that color. In the finite permutation group they generate, no nonempty word of length below $g$ with consecutive colors distinct can be the identity. It moves the root along a simple path. The Cayley graph on these three involutions is therefore simple, cubic and of girth at least $g$. If it is bipartite, subdivide an edge in each of three disjoint copies and join the three subdivision vertices to a new vertex. Choose the edge on a cycle so its subdivision creates an odd cycle. The three new bridges do not create any cycle.

Take the edges of $J$ as hypergraph vertices and the three-edge stars as triples. Incidence girth is twice graph girth, and weights $1/2$ saturate every vertex. No integral matching saturates all vertices, since its selected stars would specify one side of a bipartition. This construction illustrates the rounding problem on hypergraphs. It does not assert that every such hypergraph is realized as triangles of a simple graph.

## Prescribed rates

Two mechanisms raise the packing estimate above three quarters. Some triples have spare clock mass and get an additional late arrival opportunity. For the others we use disjoint local exchanges, replacing one triple by two.

We first prescribe **acceptance** densities in the incidence tree, then compute the independent random clock distributions that realize them. A uniform target $z_e(t)=t x_e$ narrowly fails. With full loads, the clock mass required at $x=2/5$ is $(4^{4/5}-1)/2\gt 1$. We move some of the demand forward at intermediate weights while keeping cumulative load bounded at each vertex.

Set $T=3/4$, $L=\log 2$, $E(u)=\exp((2-3u)L)$ and

$$
B(u)=u\int_0^L\exp((2-3u)s)\thinspace ds,\qquad
F(x,h)=B(x+h)+E(x+h)B(x-2h).
$$

Set $C=-F_x/F_h$ at $(1/3,0)$ and $D=F_x/F_h$ at $(1/2,0)$. Define

$$
h(x)=\max\lbrace -x/5,\min(C(x-1/3),D(1/2-x))\rbrace
$$

for $0\le x\le0.7$, and $h(x)=0$ above $0.7$. For each triple write $x=x_e$ and let $z_e(0)=0$. Take derivative $a_e=x+h(x)$ until time $1/2$ and $a_e=x-2h(x)$ thereafter up to $T$. Thus $z_e(T)=3x/4$ and $0.7x\le a_e\le\min(1,1.4x)$.

The scalar checks below give

$$
0.1409\lt C\lt 0.141,\quad 0.1672\lt D\lt 0.1673,\qquad F(x,h(x))\le1.
$$

The last bound improves to $0.98$ if $x\lt 0.1$ or $x\gt 0.7$. We need the following cumulative load inequality for $R_v(t)=\sum_{e\ni v}z_e(t)$.

$$
R_v(t)\le t-0.8t(1-S_v).
$$

For weights summing to one the sum of their $h$ values is nonpositive. If one weight exceeds $0.7$, all other terms are nonpositive. Otherwise separate the small terms on the branch $-x/5$, of total weight $b$. With at least three other terms their $h$ sum is at most $-Cb$ by the first affine bound. With at most two it is at most $Db$ by the second. This proves the claim since $D\lt 1/5$. The cumulative perturbation is the sum of $h$ multiplied by $t$ or $2(T-t)$, both nonnegative. For weights summing to less than one complete the partition with small terms of total weight $1-S_v$ and subtract their cumulative contribution.

### Checking the scalar inequalities

Run [the checker](verify.py) with `python3 verify.py` with Python 3.10 or later and assertions enabled. Only the standard library is required. Expect tangent constants near $0.140925$ and $0.167246$, a successful clock check, a tail below $10^{-20}$, and four rows giving the numbers of edges, triangles, triangles per edge, maximum packing and minimum cover. The examples enumerate triples and branch on a chosen packing member or on a cover edge of one remaining triangle.

The two switches between affine formulas occur in $[0.13,0.14]$ and $[0.42,0.43]$, by the displayed bounds on $C,D$. On the middle branch the checker verifies strict concavity of $x\mapsto F(x,C(x-1/3))$ on $[0.13,0.43]$. On the next it checks strict concavity of $F(x,D(1/2-x))$ on $[0.42,0.7]$. By construction their derivatives vanish at $1/3$ and $1/2$ respectively, with exact value one by integration. The remaining ranges use direct enclosures. For reproducibility, the checker uses rational intervals, the first twelve terms of the arctanh series at $1/3$ with the geometric tail bound for $L$, and integrals of the degree-15 Taylor polynomial for $\exp(at)$ on $0\le t\le1$. The absolute error is at most $5(3/2)^{16}/16!$ since $|a|\le3/2$. The exponential moments increase in $a$, so endpoint enclosures suffice.

## Independent clocks

For $v\in e$ put

$$
A_v=(1-R_v)^{-1},\qquad p_{ve}(t)=\exp\left(-\int_0^t a_e(s)A_v(s)\thinspace ds\right),\qquad P_e=\prod_{v\in e}p_{ve}.
$$

Give triple $e$ an independent random time with density $f_e=a_e P_e\prod_{v\in e} A_v$ on $[0,T]$. Unspent mass means no arrival. We justify this probability law before using it.

Fix $e$ and interpolate the three loads from $R_v$ to $t$, writing $R_v^\lambda=(1-\lambda)R_v+\lambda t$. Use the same definitions at the interpolated loads and suppress $e,\lambda$ in the notation. Let $M(t)=\int_0^t f$ and set $W_v=P\prod_{w\in e\setminus\lbrace v\rbrace} A_w+M$. At time zero $W_v=1$. Differentiation in time gives

$$
W_v'=P\prod_{w\ne v} A_w\sum_{w\ne v}((R_w^\lambda)'-a_e)A_w\ge0,
$$

where the products and sums are within $e$. Differentiating the density integral with respect to $\lambda$ and changing integration order gives

$$
\partial_\lambda M(T)=
\sum_v\int_0^T a_e(t)\thinspace \partial_\lambda A_v(t)\thinspace [W_v(t)-M(T)]\thinspace dt .
$$

All derivatives here are piecewise bounded. At $\lambda=1$ substitute $s=-\log(1-t)$ to obtain $M(T)=F(x,h(x))\le1$. Since $\partial_\lambda A_v\ge0$, the last identity gives $\partial_{\lambda} M(T)\ge b(\lambda)(1-M(T))$ with $b=\sum_v\int a_e\partial_\lambda A_v\ge0$. Multiplying $M(T)-1$ by the positive integrating factor $\exp(\int_0^\lambda b)$ gives a nondecreasing function. Consequently $M(T)\le1$ throughout and $M(T)$ increases weakly with $\lambda$.

Call a triple *exceptional* if $x\lt 0.1$, $x\gt 0.7$ or some $S_v\le0.8$ on it. We claim its true law leaves at least $10^{-7}$ unspent. Only the slack case with $0.1\le x\le0.7$ needs work. For $\lambda\ge1/2$ we have $(R_w^\lambda)'-a_e\ge(1-a_e)/2$. On $[0,1/2]$, $a_e\le0.8$ and $P\ge(1-t)^3\ge1/8$, so $W_v(1/2)-1\ge1/80$. For the slack vertex, on $[1/2,T]$ we have $\partial_\lambda A_v=(t-R_v)A_v^2\ge0.08$. Thus on the upper half of the interpolation the derivative of $M(T)$ is at least $(1/4)(0.07)(0.08)/80$. This proves the claim.

## Greedy on the incidence tree

Accept each arriving triple if no previous accepted triple meets it. On the universal covering tree of the incidence graph, use independent clocks with the laws of the projected triples. A triple offers itself to a parent vertex when its clock rings and its other two vertices are still free in their respective branches. This offer ignores the status of the parent. For a branch from triple $e$ toward a parent vertex $v$, the probability that $e$ has made no available offer by time $t$ is $p_{ve}(t)$. Indeed the product of the incoming $p_{vf}$ at any vertex $v$ is $1-R_v$, by logarithmic differentiation. Omitting the parent triple $e$ therefore gives the free probability $q_{ve}=(1-R_v)/p_{ve}$ in that branch. The child branches at $e$ are independent, and

$$
f_e\prod_{w\in e\setminus\lbrace v\rbrace} q_{we}=a_e A_v p_{ve}=-p_{ve}'.
$$

These recursions determine the branch probabilities uniquely. Two candidate solutions in $[0,1]$ differ in supremum norm at time $t$ by at most the integral of their earlier supremum difference times a finite constant, since all degrees are bounded for the fixed input and densities are bounded. Iteration gives zero by the factorial denominator. The actual tree process exists by the decreasing-path estimate below. The candidate $q$ values are products of probabilities in $[0,1]$. Including all three branches gives acceptance density $f_e\prod_v q_{ve}=a_e$, as required. Each free branch probability at $T$ is at least $1/4$.

### A late bonus and a uniform tree comparison

Add density $x_e$ on $(T,T+10^{-7}]$ to each exceptional clock. This fits the unused mass. Its tree probability of acceptance there is at least $10^{-7}x_e/100$. Each of its three free branches loses at most $10^{-7}$ probability by the union bound on new arrivals. Thus each stays above $0.24$. This bonus counts in the final greedy matching.

All densities are bounded by $x_e b(t)$ with $b(t)=1.4(1-t)^{-3}$ before $T$ and one thereafter. Its integral is less than 11. A status query at a triple is determined by earlier neighboring triples recursively. Only triples whose clocks ring can transmit a dependency. The chance of a path of 128 distinct triples with strictly decreasing finite arrival times beginning at $e$ is at most

$$
x_e\thinspace 11^{128}3^{127}/128! \lt 10^{-20}x_e.
$$

Indeed the ordered integral gives the factorial, and at every step the sum of neighboring weights is at most three. At a vertex sum over incident triples to get the same bound without $x_e$. Arbitrarily long decreasing paths have probability zero by the same argument. Coupling the clocks in an incidence ball of radius 260 to their tree copies makes decisions identical unless such a path occurs. A prefix on 128 triples uses at most 254 incidence steps from a triple, or 255 from a vertex. The coupled balls are trees because $2\cdot260+1\lt 540$. The event that such a prefix exists is the same in both balls, so one tail estimate suffices per query. This yields total expected loss at most $10^{-20}\sum_e x_e$ from the tree guarantee. The argument also works after deleting triples while retaining their original clock laws on all survivors.

## Disjoint local improvements

For each nonexceptional center $e$, fix two of its vertices. At each, independently choose another incident triple $h$ with its unconditional probability $x_h$, allowing a null choice with the remaining probability. All these choices are independent of clocks and across centers. The chance of two choices is at least $0.1^2$ because $S_v\gt 0.8$ and $x_e\le0.7$. Call the chosen triples $h,j$. They are disjoint by girth, and their four vertices outside $e$ are distinct.

Put $\delta=10^{-9}$. Require the center clock to arrive before $\delta$ and all neighbors to be absent through time $\delta$. This has probability at least $0.6\delta x_e(1-6\delta)$ since the early density lies between $0.6x_e$ and $2x_e$ by the formulas. Under this event the greedy matching consists of $e$ and the greedy matching obtained by deleting all triples meeting $e$. The latter is independent of the required clock event.

Require the four outside vertices to be free in that remaining matching. In the covering tree these belong to four independent branches with their respective parent triples removed, so the probability is at least $0.24^4$. In the finite graph it is at least $0.24^4-4\cdot10^{-20}$ by the same decreasing-path estimate. Indeed, each outside vertex is at distance three from $e$. Prefixes of 128 triples fit inside radius $3+255=258$. The incidence ball of radius 264 about $e$ is still a tree since $2\cdot264+1\lt 540$. Deleting all triples touching $e$ there separates the four branches. We may therefore replace $e$ by $h,j$ with probability at least $1.9\cdot10^{-5}\delta x_e$ before accounting for other proposals.

Keep only successful proposals whose seven vertices do not intersect those of any other proposal with two choices and an early center clock. For any fixed vertex, the sum of the latter proposal probabilities over other centers is at most $14\delta$. Centers containing the vertex have total weight at most one. For either chosen triple slot, sum over triples through the vertex, of total weight at most one, and then over centers meeting such a triple, of total weight at most three. Multiply $1+3+3$ by the early clock factor $2\delta$. For a fixed center, condition on its choices and early clock alone. Independence of those data across centers bounds the loss by $2\delta x_e\cdot7\cdot14\delta$. Thus disjoint simultaneous replacements gain more than $1.8\cdot10^{-14}x_e$ in expectation per nonexceptional center. Each adds one triple and disturbs no other matched triple. Together with the exceptional bonus and the tree error this proves the stated inequality.

## Sources and limits

The target and primary-source screen are in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). [Gamarnik and Goldberg](https://arxiv.org/abs/0807.1277) study random greedy algorithms and finite girth errors in ordinary graphs. [Bal and Bennett](https://arxiv.org/abs/2307.15601) study matchings and independent sets of regular uniform hypergraphs at high girth. [Nie and Verstraete](https://arxiv.org/abs/2005.00064) study a related independent-set process. These motivate the tree coupling. No external quantitative estimate is assumed. [Chapuy et al.](https://arxiv.org/abs/1012.0372) explain why a universal $1.5$ bound on the ratio of the integral cover to the fractional optimum cannot be taken for granted.

Searches on 24 December 2026 included `Tuza triangle entropy packing coloring rainbow`, `random greedy matching hypergraph regular high girth exact greedy lower bound`, `girth fractional matching hypergraphs randomized rounding attenuation contention resolution`, `site:github.com Tuza fractional decomposition triangles packing girth`, `site:x.com Tuza packing triangles girth greedy fractional packing`, and `hypergraphs high girth fractional matching approximation 3-uniform integrality gap bounded rank 3 Berge small cycles 4/3 Füredi`. These were bounded index searches. The GitHub and X searches did not return a matching source. No priority conclusion follows.

The main unresolved question is how to handle short incidence cycles in the packing support while exploiting any savings in the cover. A second difficulty is that many tiny-weight or zero-weight edges of an optimal fractional cover can leave the packing far from a fractional decomposition. The [cover arguments](extension.md) give two ways to handle particular cases. The two difficulties are separate.
