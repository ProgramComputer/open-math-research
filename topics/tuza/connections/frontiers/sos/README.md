# A sharp obstruction to local triangle packing certificates

**Result, 24 December 2026.** [Independent agent-assisted review](review/README.md) passed. Lean or Rocq coverage is ⬜ None. This research note concerns [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). ProgramComputer conducted the investigation with OpenAI Codex assistance. See the [source screen](sources.md) and [finite checks](#finite-checks). No priority claim.

For a finite simple graph $G$, write $\tau(G)$ for the minimum number of edges meeting every triangle and $\nu(G)$ for the maximum number of pairwise edge-disjoint triangles. [Tuza](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$. A proof that used only the impossibility of small exchanges in one chosen packing $M$ might prove a stronger statement with $|M|$ in place of $\nu(G)$. This strengthening fails for every constant below three. The constructed graphs themselves satisfy Tuza's inequality.

## Statement

A fractional packing $x$ gives each triangle a nonnegative real weight with total weight at most one on each edge. Write $|x|$ for its total weight. Identify each integral packing with its indicator vector. For $r\ge1$, call $M$ strictly locally optimal at radius $r$ if every different fractional packing that lowers the weights of at most $r$ triangles of $M$ has total weight strictly less than $|M|$. We count coordinates changed on $M$, allowing arbitrarily many changes elsewhere.

**Proposition.** Fix $\varepsilon>0$ and an integer $t\ge1$. There are constants $D$ and $c>0$ and arbitrarily large finite connected $D$-regular $K_4$-free graphs $G$ with a packing $M$ such that

$$
(3-\varepsilon)|M|<\tau(G)<3|M|=2\nu(G).
$$

Each edge is in at least $t$ triangles. The graph whose vertices are the triangles, adjacent for a shared edge, is connected. The packing $M$ is strictly locally optimal at radius $\lfloor c\log |V(G)|\rfloor$. In fact, the conclusion holds for changes to that many entire blocks of $t^3$ members of $M$.

Every maximal packing yields a cover consisting of all its edges, so three is the sharp supremum over these local optima, even for any prescribed fixed radius. The logarithmic radius has a constant that depends on the construction. We do not claim the same for every logarithmic radius.

## Construction

The idea is to make the packed edges at each point support a difficult vertex cover problem. An alternative packing that gains from many points at once has to go around a long cycle. Copies of the points allow many triangles on each edge while preserving a unique old triangle through each old edge.

Choose a connected triangle-free graph $H$ with $\alpha(H)<(\varepsilon/3)|V(H)|$. We may take the independence ratio below $1/3$ as well. An elementary existence proof follows [Erdős](https://doi.org/10.4153/CJM-1959-003-9). In the random graph on $n$ vertices with edge probability $n^{-3/4}$, the expected triangle count is at most $n^{3/4}/6$, so with high probability there are fewer than $n/2$ triangles. For $s=\lceil n^{9/10}\rceil$ the probability of an independent $s$-set is at most

$$
2^n\exp\left(-n^{-3/4}\binom{s}{2}\right)=o(1).
$$

Delete one vertex per remaining triangle. Some component has independence ratio no larger than the ratio of the whole remaining graph, which tends to zero.

Take $L=H\mathbin{\square}K_2$, consisting of two copies joined at corresponding vertices. Write $q=|V(L)|$, $a=\alpha(L)$. Then $a/q\le\alpha(H)/|V(H)|$. The graph $L$ is connected and triangle-free. It has a perfect matching, and two disjoint maximum independent sets $S_0,S_1$. Indeed, swapping copies sends any independent set to a disjoint one. Put $S_2=S_0$. Only these properties of $L$ are used below.

Fix $r\ge6$. Take a finite connected lift $I$ of $K_{3,q}$ with girth greater than $2r$. A lift maps to its base graph and maps the neighbors of each vertex bijectively to the neighbors of its image. Call the nodes above the side of size three *points*, with types $0,1,2$, and the nodes above the other side *blocks*, with labels drawn from $V(L)$. Each point has one incident block of each label. Each block has one point of each type. Write $N$ for the common size of the fibers. The counts are $3N$ points and $qN$ blocks.

By [Hoory, Theorem 1.1, p. 2](https://arxiv.org/pdf/2401.01238v3#page=2), one can take $|V(I)|=O_q(\rho^{2r+1})$, where $\rho=\sqrt{2(q-1)}$ since the two levels of branching in the universal covering tree alternate between $2$ and $q-1$. The base is finite, connected, of minimum degree at least two and maximum degree greater than two. If necessary take a connected component, which is still a lift. The orders tend to infinity because of the girth and minimum degree. Consequently $3Nt^2$ grows unboundedly with $\log(3Nt^2)=O_{q,t}(r)$, as required.

One can also get the weaker exponential order bound needed here by a direct switching argument, in the spirit of the Erdős–Sachs bound for lifts. Start with $4q^{2r+2}$ disjoint copies of the base. If the shortest cycle has length $\ell\le 2r$, take an edge $xy$ of this cycle and a second edge $x'y'$ above the same base edge with both endpoints farther than $\ell$ from both $x$ and $y$. Such an edge exists since the indicated fiber edges form a matching and the two balls contain at most $2\sum_{i=0}^{\ell}q^i<4q^{2r+2}$ vertices. Replace these two edges by $xy',x'y$, with $x,x'$ in the same fiber. This preserves the lift property. A new cycle using one added edge would require an old path between the distant pairs of endpoints. For a cycle using both added edges, either such a path is still necessary or there are old paths joining $x$ to $y$ and $x'$ to $y'$, each of length at least $\ell-1$. Thus no new cycle of length at most $\ell$ is made. The number of shortest cycles strictly decreases until the girth rises. Iterating and taking one connected component gives the required bound on the logarithm without relying on the sharper estimate.

Give each point $v$ clones $v_{ij}$ for $i,j\in\mathbb Z/t\mathbb Z$. Use types cyclically modulo three. For a block with points $u,v,w$ of types $0,1,2$ respectively, make the triangles

$$
u_{ij}\thinspace{}v_{jk}\thinspace{}w_{ki}\qquad (i,j,k\in\mathbb Z/t\mathbb Z).
$$

Call their edges **old** and their union as a family of triangles $M$. An old edge from a point to the next type has the form $v_{ij}w_{jk}$. It determines its block, since two points cannot share two blocks, and all three indices. Thus each old edge is in exactly one member of $M$. In particular $|M|=qNt^3$.

For each point $v$ let $w_b$ be the point of the next type in the block labeled $b$ at $v$. These $q$ points are distinct. At $v$ add the **new** edges

$$
(w_{b})_{jk}\thinspace{}(w_{d})_{jh}\qquad (bd\in E(L),\ j,k,h\in\mathbb Z/t\mathbb Z).
$$

Call $v$ their root. For any $i$ the two endpoints make a triangle with $v_{ij}$, called a link triangle.

## All triangles and edges

A new edge projects to a pair of points in the same type connected by a path of length four in $I$ through its root and two blocks. This path is unique because two different simple paths of length four with the same endpoints would give a cycle of length at most eight. Thus the root and two block labels are unique.

A triangle whose three points have distinct types projects to three pairwise incident point pairs in $I$. Either all three pairs come from one block or the three distinct blocks give a six-cycle. In the first case the coordinates on the three edges force membership in $M$.

A triangle with exactly two types uses one new edge and two old ones. The old edges give a length-four path between the endpoints of the projected new edge. Its internal point is the root, by uniqueness. The coordinate equalities give exactly the listed link triangle.

For a triangle in one type, the three projected points are distinct. If two new edges have the same root, all three points belong to its successor set and the third path must use the same root. This contradicts triangle-freeness of $L$. If the three roots are distinct, the three length-four paths concatenate into a closed nonbacktracking walk of length twelve. Indeed, the blocks on the two sides of a junction cannot be equal, since a block has just one point of the preceding type. Such a walk contains a cycle of length at most twelve, which the girth forbids.

Hence all triangles are listed. Each new edge is in exactly $t$ triangles. An old edge from a root along label $b$ is in $1+t\deg_L(b)$ triangles. Each clone has $2qt$ old neighbors and $t\sum_b\deg_L(b)$ new neighbors by the uniqueness of the roots. This gives $D=2t(q+|E(L)|)$.

No four-clique can have three vertices of one type. In type counts $2,1,1$ the edge between the two singletons would lie in two old triangles. In counts $2,2$ each type would have to precede the other for the two new edges to have the required roots. This proves $K_4$-freeness.

The triangles are connected by edge sharing. Inside a block, change $i$ to $i'$ in $u_{ij}v_{jk}w_{ki}$ by using a link at $u$ to a neighboring label of this block. Hold the two successor clones fixed. The two link triangles through $u_{ij}$ and $u_{i'j}$ share their new edge, and each shares an old edge with its respective block triangle. Cycling the types allows changes to $j$ and $k$ too. At a point, any adjacent labels of $L$ have a link triangle meeting both blocks. Use connectivity of $L$ and $I$ to join all the blocks. Every link triangle meets an old one and every vertex occurs in a triangle, which also proves connectivity of $G$.

## The two exact optima

All triangles use at least two of the $3|M|$ old edges. Thus $\nu(G)\le3|M|/2$ even fractionally. For equality, at each point $v$ use a perfect matching of its labels in $L$. For each matched pair choose an order $b,d$ and take all triangles

$$
v_{ij}\thinspace{}(w_{b})_{jk}\thinspace{}(w_{d})_{j,k+i}.
$$

Every old edge occurs once. Within the matched pair the two successor clones determine $j,k,i$ by subtraction, so new edges are not repeated. Other roots and pairs give disjoint new edges by uniqueness. This gives equality.

Now consider any integral triangle cover $C$. Assign each old edge to its starting point in the cyclic direction and each new edge to its root. At a fixed point $v$, choose $i,j$ uniformly and independently, and choose independent uniform $k_b$ for each successor label $b$. Look at the spokes $v_{ij}(w_b)_{j k_b}$ and the new edges between those chosen successor clones. The selected spokes in $C$ give vertices of $L$ and the selected new edges give edges of $L$. For every edge of $L$, its triangle requires a selected endpoint or the selected edge itself. Replacing each selected edge by an endpoint gives a vertex cover of $L$, hence at least $q-a$ selections were needed. Every edge assigned to $v$ has probability $t^{-3}$ of inspection. Taking expectations and summing over all $3N$ points yields

$$
\tau(G)\ge3Nt^3(q-a).
$$

For equality, at each point of type $s$ take all old edges directed from that point along labels outside $S_s$. This covers every link triangle since $S_s$ is independent in $L$. The old triangles have the same block label at all three points, and $S_0\cap S_1=\varnothing$, so they too are covered. Therefore

$$
\tau(G)=3(1-a/q)|M|.
$$

The use of an integral cover is essential. Half weight on old edges and zero on new ones attains the fractional minimum $3|M|/2$.

## A linear certificate for all small changes

Let $x$ be any fractional packing distinct from $M$. Write

$$
d_B=t^3-\sum_{T\in M\text{ in block } B}x_T.
$$

All $x_T\le1$, so these deficits are nonnegative. At a point $v$ of a block $B$ the $t^3$ old edges leading to the next type in $B$ impose the linear inequality

$$
\sum_{T\text{ a link at }v\text{ using }B}x_T\le d_B.
$$

This follows by summing the capacities of exactly those edges. Every positive link uses two distinct blocks with positive deficit. If there are no such deficit blocks, the constraints force $x=M$. Let $U$ be the set of positive deficit blocks and suppose $1\le |U|\le r$.

The incidence graph between $U$ and its adjacent points is a forest because a cycle would have length at most $2|U|$. Root each tree at any one block. At a point $v$ in the tree, at most one block there is its parent. Charge each positive link at $v$ to either of its two blocks that is a child of $v$. Such a block exists. Each nonroot block receives charges only through its unique parent point, so the displayed capacity inequality bounds all its charges by $d_B$. A root receives none. Consequently

$$
|M|-|x|=\sum_B d_B-\sum_{T\text{ a link}}x_T\ \ge\ \sum_{B\text{ a tree root}}d_B.
$$

Averaging this inequality over the choices of a root in each component gives $|M|-|x|\ge\sum_{B\in U}d_B/|U|>0$. The certificate for any fixed candidate set of at most $r$ blocks uses only sums of linear capacity inequalities and nonnegativity, even if some of their deficits vanish. In particular it rules out ties, including fractional ones, for all the stated local changes.

## Proof complexity and scope

This is an actual separating assignment for any inference using only packing feasibility and the absence of bounded exchanges in that packing. For example, consider one particular polynomial encoding of maximum packing. Use one Boolean variable $x_T$ for each triangle and impose the packing inequalities. For every packing $Q$ let $N[Q]$ be all triangles that share an edge with some member of $Q$, including $Q$ itself. For each $R\subseteq N[Q]$ with $|R|<|Q|$ impose

$$
\prod_{T\in R}x_T\prod_{T\in N[Q]\setminus R}(1-x_T)=0.
$$

On Boolean packings these equations characterize global maxima. A violated equation says the selected members of $N[Q]$ are exactly $R$, so they can be replaced by $Q$. Conversely if a larger packing $Q$ exists then the selected members of $N[Q]$ have size below $|Q|$.

In a degree $r$ sum-of-squares proof, each product of a multiplier with an axiom must have degree at most $r$ before cancellation. Every product equation usable in this encoding then has $|N[Q]|\le r$. The actual indicator of $M$ satisfies each such equation by strict local optimality, while $\tau(G)>b|M|$ for any prescribed $b<3$ by a suitable choice of $\varepsilon$. Evaluation at this indicator is a pseudoexpectation of degree $r$ separating the desired inequality from these axioms. This is an encoding-specific lower bound from the width of the axioms alone. With all global inequalities $\sum_{T\in N[Q]}x_T\ge |Q|$ instead, the exhibited maximum packing gives an immediate linear proof for these examples. There is no lower bound here for that stronger encoding.

For unrestricted Tuza, a proof can still exploit comparisons to large competing packings, simultaneous maximum witnesses, or global hypotheses of a minimal counterexample. Indeed, in this construction all maximum packings use every old edge and avoid every member of $M$, by equality in the old-edge count. This rules out applying any claim requiring maximum packings to $M$. The [degree-two cover relaxation](moments.md) has integrality gap approaching two on this same family for a suitable choice of labels, even with consistent Boolean distributions on all triples of edges. The [odd-order variant](odd.md) addresses the weaker hope that each member separately extends to some maximum packing.

## Finite checks

Use Python 3.10 or newer with assertions enabled. No third-party libraries or downloads are required. Run

```sh
python3 -B verify.py
```

Expected output follows.

```text
t=1 vertices=24573 edges=1376088 triangles=1113976 M=131056 nu=196584 tau=270303 tau-2M=8191
t=2 vertices=98292 edges=11008704 triangles=16775168 M=1048448 nu=1572672 tau=2162424 tau-2M=65528
t=3 vertices=221157 edges=37154376 triangles=83155032 M=3538512 nu=5307768 tau=7298181 tau-2M=221157
```

The [checker](verify.py) uses a smaller cyclic lift with $N=8191$, $q=16$ and incidence girth at least eight, which suffices for $r=3$ once the complete triangle list is checked directly. Its labels are the four-bit vectors, joined for differences of Hamming weight one or four. The checker verifies triangle-freeness, exhibits a perfect matching and disjoint independent sets of size five, and excludes independent sets of size six. Connectivity follows by bit flips. Block $(j,x)$ uses the three points with residues $x,x+D_j,x+3D_j$ in types $0,1,2$ modulo $8191$. The labels with $D_j=0,1$ give connectivity. Distinct labels cannot share two points in a pair of blocks. A six-cycle would force $D_i+2D_j=3D_k$ with labels not all equal, which is excluded exhaustively.

The checker constructs edges and lists triangles by intersecting neighbor sets for one representative of each directed edge under simultaneous translation of point residues. This action preserves the whole graph, its proposed cover, and both displayed packings. It acts freely on directed edges, so multiplying the counts by $N$ recovers the full counts of directed edges and triangle incidences. The checker verifies the full classification, edge loads and cover hits. The proof above supplies optimality and the exchange certificate. The three finite runs do not verify the unbounded family. The optional [residue search](find.py) reproduces the list on its first output line with `python3 -B find.py`.

For local cross-checks of the [odd-label schedules](odd.md) and [moment formulas](moments.md), run

```sh
python3 -B auxiliary.py
```

Expected output follows.

```text
prescribed links 5456
sign triples by coordinate counts 6391
```

The [auxiliary checks](auxiliary.py) use a nine-cycle with chords $04,15$ and $t=1,3,5,7$. For one point and fixed second coordinate they prescribe each link at each shift, reconstruct all matchings and verify the exposed coordinates and disjointness. They also check the moment inequalities and the eight local probabilities using exact rational arithmetic for all sign triple counts in dimensions $10,14,20,26$, with $h=1,2,4,7$ respectively and $\lambda=1-4/\mathrm{dimension}$. These finite parameters test the formulas, without asserting the asymptotic gap at those sizes.
