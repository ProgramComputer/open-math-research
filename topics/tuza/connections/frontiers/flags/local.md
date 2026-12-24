# A one-edge excess invisible to bounded cover changes

**Proposed obstruction, 24 December 2026.** No Lean or Rocq verification. This concerns weakened hypotheses for finite flag tests. It gives no counterexample to Tuza's conjecture.

For every integer $q\ge1$ there is a finite simple $q$-vertex-connected graph $G$ in which every edge belongs to at least $q$ triangles, a genuine maximum triangle packing of size $k$, and a triangle cover $C$ of size $2k+1$ with the following properties.

1. Every edge of $G$ can be omitted by some maximum packing.
2. Every triangle cover $C'$ with $|C\setminus C'|\le q$ satisfies $|C'|\ge |C|$. In particular a search confined to any fixed number of vertices cannot improve $C$ when $q$ is large enough.
3. Every bipartition has at least $|C|$ noncrossing edges. Even an exact maximum-cut comparison cannot improve this cover.
4. The true minimum cover has size strictly less than $2k$.

Thus an exact certificate based on a marked maximum packing and a cover guarded only by bounded exchanges and comparison with all global cuts cannot establish the desired inequality for the two marked sizes. This example leaves important tests available. In particular the graph splits into independent triangle systems, so it cannot be an edge-minimal failure.

## Two kinds of blocks

First take $K_n$, where $n=2^j-2$ tends to infinity and $j\ge3$. Its packing number is $k_A=n(n-2)/6$. Indeed a packing uses even degree at each vertex, leaving at least one edge there. On the nonzero vectors of $\mathbb F_2^j$ the triples $\lbrace x,y,x+y\rbrace$ decompose all edges. Deleting one vertex leaves a perfect matching unused, attaining the bound. By symmetry any edge can be unused.

Fix $d=q+1$ and a cut of part sizes $d,n-d$. Buy all noncrossing edges. Its excess over twice the packing number is

$$
F=\binom n2-d(n-d)-2k_A=\frac{n(n+1)}6-d(n-d),
$$

which tends to infinity. Removing any purchased edge requires at least $d$ newly bought edges, since its endpoints form a triangle with every vertex of the other side and the pairs of crossing edges are disjoint across these vertices. This assumes $n\ge2d$, as we may. The true minimum costs at most the number of noncrossing edges in a balanced cut, which is $n(n-2)/4<2k_A$.

For the second kind choose an integer $b\ge q$ and an odd integer $r\ge16(b+1)$. Replace every vertex of a five-cycle by an independent set of size $r$, adding complete bipartite links on consecutive cells. Call the resulting triangle-free graph $H$. Add $b$ independent vertices, called centers, each adjacent to all $5r$ vertices of $H$. Every triangle uses one center. The packing number is

$$
k_B=b(5r-1)/2.
$$

The matching bound on each center gives the upper bound. To attain it, label each cell by $\mathbb Z/r$. For each $s=0,\ldots,b-1$ take the matchings of consecutive cells given by translation by $s$ on the first four links and $1-4s$ on the last link, in cyclic order. These form one Hamilton cycle for each $s$ since the net translation is one. The cycles share no edges since $r$ is odd and $b\le r$. Assign a matching of $(5r-1)/2$ edges from each cycle to its own center. Some spokes and some edges of $H$ remain unused. Symmetry acts transitively on each of these two edge types, so every specified edge can be unused.

The minimum cover costs $3br$. Buying the spokes to a three-cell vertex cover of the five-cycle suffices. For the lower bound, let $U_i$ be the vertices with unbought spokes to center $i$. The purchased edges of $H$ include each $E(H[U_i])$. For any $U\subseteq V(H)$,

$$
e(H[U])\ge r(|U|-2r).
$$

Indeed, uniformly choose one vertex per cell, independently. The induced five-cycle contains on average $|U|/r$ chosen vertices in $U$ and $e(H[U])/r^2$ chosen edges internal to $U$. On any induced subgraph of a five-cycle, deleting one endpoint from each edge leaves at most two vertices in an independent set. Thus the expected number of edges is at least the expected number of vertices minus two. In particular $e(H[U])\ge b(|U|-2r)$, also when the right side is negative. The cover cost is at least

$$
5br-\sum_i |U_i|+\frac1b\sum_i e(H[U_i])\ge 3br.
$$

Its shortfall below $2k_B$ is $b(2r-1)$. Finally every cut of $H$ has at least $r^2$ noncrossing edges, since a random five-cycle as above has at least one. Each edge of $H$ has $b$ triangles and each spoke has $2r$.

## Gluing and tuning the excess

Choose a fixed multiple $m$ of four with $m>\max(4,q)$, and take $m$ blocks of each kind. Use $b=q$ for $m-3$ second-kind blocks and $b=q+1$ for three. Select their odd cell sizes $r_i\ge\max(16(q+2),m)$ so that

$$
\sum_{i=1}^m b_i(2r_i-1)=mF-1.
\tag{1}
$$

This is possible for all sufficiently large $j$. Start with the same fixed large odd value of $r_i$ for each block. The sum on the left is $3$ modulo four since $\sum b_i=mq+3$. Divide the remaining difference by four. Increasing $r_i$ by two contributes $b_i$ to the divided sum. One block of size parameter $q+1$ can receive between zero and $q-1$ increments to achieve the correct residue modulo $q$. A block with parameter $q$ receives all remaining increments. Its $r_i$ grows proportionally to $F$ while the other sizes stay bounded.

For each pair consisting of one first-kind and one second-kind block, identify a vertex of one with a vertex of the other, using distinct vertices for all identifications within each block. This is possible by their sizes. Different blocks meet at most once. The graph remains simple and there are no mixed triangles. Two edges of a mixed triangle in one block would require a second shared vertex. Three different blocks would need to intersect pairwise, contrary to the bipartite incidence pattern. Hence both integer optima are additive, and omitting an arbitrary specified edge in a maximum packing remains possible.

Deleting fewer than $q$ vertices leaves every block connected and nonempty. In a second-kind block a center and a vertex of $H$ survive. At most $q-1$ edges of the incidence graph $K_{m,m}$ are lost by deleting shared vertices. The incidence graph remains connected. For instance any two vertices in the same part initially have $m$ edge-disjoint paths of length two, and at least one cross edge remains. This proves the claimed vertex connectivity.

Take the union of the stated covers. Equation (1) gives the required excess of one. Since the edge sets partition, removing at most $q$ purchased edges globally cannot improve any individual block. The second-kind block of growing size alone forces at least $r_i^2$ noncrossing edges for every global cut. This exceeds $|C|=O(F)$ for all sufficiently large $j$. All four assertions follow.

## Numerical instance

For $q=3$ one can take $m=8$, $d=4$, $n=126$ and $F=2179$. In order, take

$$
(b_i)=(3,3,3,3,3,4,4,4),\quad
(r_i)=(2259,81,81,81,81,81,81,83).
$$

The formulas give $k=42641$, $|C|=85283$ and at least $2259^2=5103081$ noncrossing edges in any cut. This checks the numerical parameters of the construction. The existence and optimality assertions use the proof above.
