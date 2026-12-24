# Choosing the independent sets before assigning vertices

**Refinement, 24 December 2026.** An agent-assisted contribution arising from the nonblind mathematical review of the fractional Tuza notes. The orchestrator separately checked the refinement below. No Lean or Rocq verification.

The graph, edge copies and fractional packing have the meaning given in [the Ramsey argument](../ramsey.md). Put $D=2\nu^{\ast}(G)-\tau(G)$ and $A(t)=a(\lceil t/2\rceil)$, with $a(b)$ the least independence number of a triangle-free simple graph of order $b$. Let $U_i$ be a finite family of nonempty vertex sets with weights $\lambda_i\ge 0$ such that

$$
\sum_{i:v\in U_i}\lambda_i\le 1
$$

at every vertex $v$. Write $t_i=\tau(G[U_i])$, $n_i=|U_i|$ and $d_i=2-\lambda_i$. Then for every finite loopless multigraph,

$$
4D\ge \sum_i \frac{\lambda_i}{d_i} A(t_i).
\tag{1}
$$

In particular $8D\ge\sum_i\lambda_i A(t_i)$. For simple graphs,

$$
4D\ge\sum_i\lambda_i\max\left\lbrace  \frac{A(t_i)}{d_i},\ \frac{t_i^2}{2n_i^2 d_i^2}\right\rbrace.
\tag{2}
$$

Thus $8D\ge\sum_i\lambda_i\max\lbrace  A(t_i),t_i^2/(4n_i^2)\rbrace$ on simple graphs. For disjoint sets of unit weight the factors $d_i$ are one. Zero-weight terms may be dropped. Empty sets may be omitted throughout.

## The global budget

Let $t=\tau(G)$ and $f:E(G)\to [0,1]$ be a minimum fractional triangle edge cover, of total weight $\nu^{\ast}(G)$ by finite linear programming duality. Each triangle has total weight at least one. For $0<z<1/4$ set

$$
L=\lbrace e:f(e)<z\rbrace,\qquad H=\lbrace e:f(e)>1-2z\rbrace,\qquad
M=E(G)\setminus (L\cup H),\qquad p=|H\cup M|-t.
$$

These are the same edge sets and excess as in [the local argument](../local-ramsey.md), since at least $t$ copies have weight at least $1/3$. Here is a direct derivation of the needed integral budget. Write $N(s)=|\lbrace e:f(e)\ge s\rbrace|$. For $0<s<1/3$, selecting every copy of weight at least $(1-s)/2$ and the noncrossing copies in $[s,(1-s)/2)$ at a cut crossing at least half those copies gives

$$
N(s)+N((1-s)/2)\ge 2t.
$$

Indeed every surviving triangle would have at least one noncrossing copy, of weight less than $s$, with its other two weights strictly below $(1-s)/2$. Their sum would be less than one. This is the cut comparison of [Liu and Zeng, v1, equation (3), p. 6](https://arxiv.org/pdf/2610.15539v1#page=6), valid for copies. Integrating it yields

$$
\int_0^{1/3}N(s)\thinspace{}ds + 2\int_{1/3}^{1/2}N(s)\thinspace{}ds\ge \frac{2t}3 .
$$

Since $D=2\int_0^1N(s)\thinspace{}ds-t$, subtraction gives

$$
D\ge \int_0^{1/3}(N(s)-t)\thinspace{}ds+2\int_{1/2}^1 N(s)\thinspace{}ds
\ge \int_0^{1/4}(p+|H|)\thinspace{}dz .
\tag{3}
$$

Here $N(s)\ge t$ up to $1/3$. The integral of $|H|$ equals $\frac12\int_{1/2}^1N(s)\thinspace{}ds$. Strict and weak inequalities differ only at finitely many points. All these integrals are sums of rectangle areas.

## Restoring copies

Fix $z$. In the graph on $L\cup M$ any triangle has at least two copies from $M$, since two weights below $z$ and one at most $1-2z$ sum to less than one. Put $c_i=|M[U_i]|$ and $h_i=|H[U_i]|$. Selecting $H\cup M$ covers all triangles and gives $t_i\le c_i+h_i$.

For each index choose a cut of $U_i$ crossing at least $\lceil c_i/2\rceil$ copies of $M[U_i]$, which exists by averaging. On its crossing copies take the simple graph joining two when they form a triangle with a copy in $L$. A triangle of this conflict graph would consist of three different underlying pairwise incident edges of a bipartite graph. They must meet at a common vertex. The three remaining endpoints would span a triangle in $L$, a contradiction. Choose an independent set $I_i$ of size at least $A(c_i)$ in this conflict graph. The cuts and independent sets are chosen separately in the full sets $U_i$, before the random assignment. No compatibility of the cuts is assumed.

Take independent exponential clocks of rates $\lambda_i$ for the positive weights, **one clock per index**, shared by all its vertices. At each vertex with total incident rate less than one add an independent private clock of the missing rate. Assign a vertex to the index whose clock rings first among its competitors, leaving it unassigned for a private win. The assigned sets $V_i\subseteq U_i$ are disjoint. A vertex in $U_i$ chooses $i$ with probability $\lambda_i$. Two vertices $u,v\in U_i$ both choose $i$ precisely when its clock wins against the union of their competitors. This union has total rate

$$
R_{uv}=2-\sum_{j:u,v\in U_j}\lambda_j\le 2-\lambda_i=d_i
$$

for $u\ne v$, since shared clocks count only once and private clocks are distinct. Ties have probability zero. The probability of a joint win is $\int_0^\infty\lambda_i e^{-R_{uv}s}\thinspace{}ds=\lambda_i/R_{uv}\ge\lambda_i/d_i$.

Restore the copies of $I_i$ with both endpoints in $V_i$ by removing them from the selected cover. Any missed triangle would have at least two restored copies from $M$. They share a vertex, so the disjointness of the $V_i$ puts the entire triangle in one $V_i$. A third restored copy would make three edges crossing the same cut. A third copy in $L$ would contradict independence of $I_i$. Thus this is a cover for every assignment. Expected savings are at most $p$, so

$$
p\ge \sum_i \frac{\lambda_i}{d_i}|I_i|\ge\sum_i \frac{\lambda_i}{d_i}A(c_i).
$$

Since $A(t_i)\le A(c_i)+h_i$ by adding isolated vertices when necessary, and $\sum_i\lambda_i h_i\le |H|$ by the vertex constraints, (3) proves (1).

## Allowing the density bound on simple graphs

Decide which term in (2) to use for each index before random assignment. For a density index apply [the simultaneous neighborhood estimate](../density.md) to $(L\cup M)[V_i]$, taking $L[V_i]$ as the triangle-independent set. Instead of restoring from $I_i$, replace the purchases inside this block from $M$ with that cover. This may buy some copies in $L$. The saving is at least $b_i^2/(2|V_i|^2)$ for $b_i=|M[V_i]|$, interpreted as zero if $V_i$ is empty. The global cover argument still works. Two restored copies in a missed triangle must belong to the same block, and inside a density block the chosen cover meets every triangle on $L\cup M$. The purchases in $H$ are unchanged.

The two-vertex calculation gives $\mathbb E b_i\ge\lambda_i c_i/d_i$, while $\mathbb E|V_i|^2\le n_i\mathbb E|V_i|=\lambda_i n_i^2$. By Cauchy–Schwarz applied to $b_i/|V_i|$ and $|V_i|$, the expected saving is at least $\lambda_i c_i^2/(2n_i^2d_i^2)$. For a simple graph $t_i\le n_i^2/4$ by averaging cuts. If $c_i<t_i$, then

$$
\frac{t_i^2-c_i^2}{2n_i^2}\le \frac{h_i(2t_i)}{2n_i^2}\le \frac{h_i}{4}.
$$

The difference is nonpositive otherwise. Thus replacing $c_i$ by $t_i$ in each chosen estimate costs at most $\lambda_i h_i$ also for density indices. The sum of these charges is at most $|H|$, so (3) proves (2).

## Separate mathematical check

The orchestrator checked the two estimates after the first review. Choose each independent set on the full block before sampling clocks. Restricting to the assigned subset preserves independence. For two endpoints in a block the rate of clocks meeting either endpoint is at most twice the unit rate minus the common block weight. This gives the stated joint probability bound. For disjoint assigned blocks two restored middle copies in a triangle meet at a vertex, so both belong to a single block. They force all three vertices into that block. This verifies the mixed choice of recovery rules as well. The result is a written fractional estimate only.
