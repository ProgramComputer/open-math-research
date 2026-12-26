# A limit of reductions whose packing uses only two centers

Obstruction for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No claim of formal verification or priority.

The [simultaneous matching theorem](simultaneous.md) compares two vertices whose links become bipartite after deletion of the other vertex. It leaves the case in which their two minimum covers cannot together cover their common neighborhood. The next example shows that a local packing and cover inequality at these two centers alone cannot settle that case. The graph itself has equal packing and covering numbers.

## 1. Statement and construction

For a collection $\mathcal P$ of edge-disjoint graph triangles, let $\mathcal D(\mathcal P)$ consist of every graph triangle sharing an edge with a member, including the members themselves. A reduction that deletes at least the packed edges must cover all of $\mathcal D(\mathcal P)$ to pay for the lost triangles separately. Allow the payments to use arbitrary edges of the graph.

**Theorem 1.** For every integer $m\ge7$ there is a finite simple graph with adjacent centers $x,z$ satisfying the following properties.

* The two reduced links are bipartite of order $2m$ and have edge-disjoint perfect matchings. Their four common vertices form an independent set.
* For every nonempty edge-disjoint packing $\mathcal P$ in which each member contains $x$ or $z$, every set of edges meeting $\mathcal D(\mathcal P)$ has size at least $2|\mathcal P|+1$. The additive constant is attained by some such packing.
* For the entire graph $\tau=\nu=2(m^2-4)+1$.

Take four vertices $t_{ij}$ with $i,j\in\lbrace0,1\rbrace$. Let $T$ be their set. In one balanced complete bipartite graph of side size $m$, put $t_{ij}$ on side $i$. In a second put $t_{ij}$ on side $j$. Use disjoint remaining vertices. Delete the edges within $T$ in both graphs, obtaining graphs $L,H$ respectively. Their edges will be called bases. Their union has $b=2(m^2-4)$ bases. Join $x$ to all of $V(L)$, join $z$ to all of $V(H)$ and add $xz$. Finally add $b$ independent vertices, each adjacent to every vertex of $V(L)\cup V(H)$ and to neither center. Add no further edges.

No triangle occurs in $L\cup H$ since a triangle would lie in one of the two bipartite graphs. Thus all graph triangles are on a base with an added vertex, on a base with its center, or of the form $xzt$ for $t\in T$. Cover by the bases and $xz$. Pack one triangle per base using distinct added vertices, and append any $xzt$. This proves the last assertion.

## 2. One reduced link

Both reduced links are copies of a graph $J$ with sides of size $m$, missing exactly the four edges of a fixed two-by-two subgraph. The four distinguished vertices are those of $T$. There is a perfect matching. Match the two distinguished vertices on each side to two ordinary vertices on the opposite side and pair the remaining ordinary vertices arbitrarily.

**Lemma 2.** In $J$ let $M$ be a matching of size $r$, and set $D=V(M)$ or $D=V(M)\cup\lbrace t\rbrace$ where $t\in T$ is missed by $M$. Write $a=0$ or $1$ respectively. Any vertex cover $C$ of the edges of $J-M$ touching $D$ satisfies $|C|\ge r+a$. In case of equality, either $r=0$ and $C=D$, or $r=m-a$ and $C$ is one whole bipartite side.

**Proof.** Assume $|C|\le r+a\le m$. If vertices of $D$ were omitted on both sides then $C$ would need at least $m-3$ vertices on each side, since every vertex loses at most two original neighbors and one matching edge. But $2(m-3)>m$ for $m\ge7$. Thus $C$ contains all of $D$ on at least one side, say the left.

When $r=0$ the assertion follows since a single vertex in $D$ has at least two neighbors. When $r>0$ we have $|D|=2r+a>r+a$, so some vertex of $D$ on the right is omitted. If any left vertex is omitted too, it is outside $D$. Thus each pair formed by an omitted left vertex and an omitted right vertex of $D$ is outside the matching and has to be a missing edge of $J$. There can then be at most two omitted left vertices and at most two omitted right vertices of $D$.

Since at least $r$ left vertices of $D$ were paid, at most $a$ right vertices were paid. Thus $r-a\le2$, and the at most two left omissions also imply $m-2\le r+a$. Together these give $m\le 4+2a\le6$, a contradiction. Hence all $m$ left vertices were paid, as claimed. $\square$

## 3. Every packing through the selected centers

Take any packing $\mathcal P$ as in the theorem. It consists of matchings $M_x,M_z$ on the respective bases and possibly one more triangle $xzt$. Write $a=1$ if the latter occurs and $a=0$ otherwise. Put $r_i=|M_i|$ for $i=x,z$. If $a=1$ then both matchings miss $t$. In particular

$$
|\mathcal P|=r_x+r_z+a\le2m.
$$

Suppose there is a set of at most $2|\mathcal P|$ payments meeting every triangle of $\mathcal D(\mathcal P)$. Each packed base must itself be paid. Otherwise its $b$ triangles through the added vertices would require distinct payments on their other edges, impossible since $b>4m$.

For the remaining lower bound we need consider only lost triangles through the centers. Each additional payment on an unpacked base can be replaced by the edge from its center to either endpoint without increasing cost. The base occurs in only one triangle through the centers. Payments elsewhere away from the centers can be ignored for this lower bound. We obtain vertex sets $C_x,C_z$ of paid spokes at the two centers, and a possible payment on $xz$. The lost triangles on bases outside $M_i$ require $C_i$ to cover the edges of the reduced link minus $M_i$ touching its matched vertices and also $t$ if $a=1$. Therefore Lemma 2 gives

$$
2|\mathcal P|\ge r_x+r_z+|C_x|+|C_z|+\mathbf 1_{xz\text{ paid}}\ge 2(r_x+r_z+a)=2|\mathcal P|.
$$

Both local bounds are exact and $xz$ is unpaid. When $a=1$ all triangles $xzt'$ have been lost. For $a=0$ some $r_i$ is positive and hence equals $m$ by equality in Lemma 2, so again all these triangles have been lost. Thus $C_x,C_z$ must cover $T$ between them.

But a whole side in $L$ and a whole side in $H$ miss the vertex of $T$ with both opposite indices. If either $r_i$ vanishes, that side contributes at most one vertex of $T$ and the other contributes at most two. This is the contradiction. Taking both matchings perfect and paying all their bases, one full side at each center and $xz$ gives the claimed sharpness. $\square$

The obstruction permits all choices of partial matchings and all payments for the lost triangles. It does not rule out using a packed triangle away from the two centers, exploiting the structure of a near-tight remainder, or paying jointly for old and new triangles.
