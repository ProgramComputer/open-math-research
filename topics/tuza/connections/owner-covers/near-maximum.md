# Realizing the blue edges as the support of a packing

26 December 2026 UTC. Proposed strengthening of the [alternating block obstruction](reservoir.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

## 1. How close to maximum can the chosen packing be?

The [coloring construction](reservoir.md) by itself does not specify a packing with blue support. We now obtain one by deleting a negligible number of edges. No contact is lost and the coloring obstruction persists. The chosen packing is maximal and has asymptotically maximum size. We also determine its shortfall on the smaller scale of the number of blocks.

**Theorem 1.** There are graphs with an edge-disjoint triangle packing $Q$ such that each triangle contains at least two edges of its support $B$, and the contacts, namely triangles with exactly two such edges, have edge-intersection graph $K$ equal to the disjoint union of $p$ copies of $K_4$. As $p$ tends to infinity along this family,

$$
2\tau(G)=|B|+(3/2+o(1))p,\qquad
3\nu(G)=|B|+(1+o(1))p,\qquad p=o(|B|).
$$

Thus $Q$ is maximal, has no private pages and satisfies $|Q|/\nu(G)\to1$. Nevertheless the bound $2\tau(G)\le |B|+\alpha(K)$ fails. The shortfall $\nu(G)-|Q|$ is asymptotic to $p/3$. A [different construction](exact-support.md) below resolves this obstruction question even at exact maximum size. The graphs still satisfy $\tau(G)/\nu(G)\to3/2$.

## 2. Packing after selecting some contacts

Use the [construction and notation of Sections 2 and 3](reservoir.md#2-size-choices-and-the-block-family). For the graph before our final deletions write $G_0,B_0$ in place of $G,B$. Its sets $V,X$ have sizes $n=h^{11}$ and $t=h^{10}$. Recall $d=h^4$ and $p\sim nd=h^{15}$. The triangle decomposition step will apply only inside $X$.

We may impose three additional requirements in [Lemma 3 of the construction](reservoir.md#3-adding-the-clique-and-its-links).

* Each $x\in X$ has at most $2n/d$ neighbors in $V$.
* Each $v\in V$ has at least $ct/(2d)$ neighbors in $X$, where $c$ is the positive constant of that lemma.
* Both ends of every blue block edge have a common neighbor in $X$.

For the first property use the upper tail bound on the number marked as in the construction. For the second and third, the corresponding retained counts are binomial in the independent trials indexed by $X$, with means at least $ct/d$ and $ct/d^2$, respectively. A binomial variable $Z$ with mean $m$ satisfies $\Pr(Z\le m/2)\le e^{m/2}\mathbb E e^{-Z}\le\exp(-(1/2-e^{-1})m)$. These means grow at least as fast as a positive constant times $h^2$. The number of requirements is polynomial in $h$, so all hold with probability tending to one.

**Lemma 2.** For any choice of at most one contact in each block of $G_0$, there is a packing containing all chosen contacts and covering all but $O(h^{14})$ blue edges. All further triangles used are entirely blue.

**Proof.** The chosen contacts are edge-disjoint. For each blue block edge they leave free, take a triangle through any common neighbor of its ends in $X$. For a given $x\in X$, the blue block edges within $N_x$ form a matching. Therefore no link is used twice.

At each $v\in V$ let $Y_v$ consist of its remaining link neighbors in $X$. At most $24d$ links at $v$ have been used by the preceding step. Since $t/d=h^6$, every $|Y_v|$ is bounded below by a positive constant times $t/d$ for large $h$.

We would like to use two links at $v$ together with the clique edge between their endpoints. Pair the members of $Y_v$ uniformly at random, leaving one unpaired if its size is odd. Do this independently over $v$. For each pair $x,y$ of distinct clique vertices the probability of using it at a given $v$ is at most $1/(|Y_v|-1)=O(d/t)$, and is zero unless $v$ is in $N_x\cap N_y$. There are at most $2n/d^2$ such vertices. The expected number of pairs of uses of the same clique edge is at most

$$
\binom t2\binom{\lfloor 2n/d^2\rfloor}{2} O((d/t)^2)
=O((n/d)^2)=O(h^{14}).
$$

Fix an outcome with at most this many collisions. Keep one use of each pair and discard any others. If a clique edge was used $j\ge1$ times, at most $\binom j2$ uses are discarded. The surviving pairings give disjoint triangles. At most $n+O(h^{14})$ links remain unused, including the unpaired ones.

The graph of unused clique edges has minimum degree at least $t-1-2n/d=t-o(t)$, since each use at $x$ takes one of the links at $x$. To apply a triangle decomposition theorem, we need even degrees and edge count divisible by three. Pair up the odd-degree vertices arbitrarily. For each pair delete a path of length two between them, using a fresh middle vertex. This is possible successively because each vertex is an endpoint at most once and a middle vertex at most once. Hence at each step the minimum degree is still $t-o(t)$ and there are $t-o(t)$ common neighbors, of which at most $t/2$ were used as middle vertices. The deleted paths leave every degree even. If the edge count is congruent to one or two modulo three, delete a cycle of length four or five, respectively. A five-clique exists by choosing five vertices in succession, since a bounded number of vertices have $t-o(t)$ common neighbors. Thus the required deletion is possible and preserves even degrees.

Apply [Barber, Kühn, Lo and Osthus, *Edge-decompositions of graphs with high minimum degree*](https://doi.org/10.1016/j.aim.2015.09.032), [Theorem 1.2, p. 2 of the July 2015 text](https://arxiv.org/pdf/1410.5750#page=2), with $F=K_3$. For this fixed graph it gives a constant $\gamma>0$ such that minimum degree at least $(1-\gamma)t$ suffices for all large $t$ under the two divisibility conditions just arranged. The remaining minimum degree is $t-o(t)$. The resulting triangle decomposition leaves only the $O(t)$ clique edges set aside for divisibility. Together with the link bound this proves Lemma 2. $\square$

## 3. The deletion and the two packing sizes

Apply Lemma 2 first with no contacts selected. Delete every uncovered blue edge from $G_0$ and call the result $G$. The packing just constructed has support exactly $B$, the remaining blue edges. All block edges remain since the proof covers every blue block edge. Every contact of $G_0$ therefore remains, and deletion cannot create a triangle. The packing is maximal and every triangle still has at least two blue edges.

The number of deleted edges is $O(h^{14})=o(p)$. Deleting one edge lowers $\tau$ by at most one, since that edge can be appended to a cover of the reduced graph. The [original estimate](reservoir.md#5-recovering-the-forced-block-cost) therefore gives the claimed estimate for $2\tau(G)$.

Every packing of $G$ has at most $p$ contacts. Counting consumed blue edges gives $3\nu(G)\le |B|+p$. For the reverse estimate apply Lemma 2 to $G_0$ with one contact in every block. This gives a packing of at least $(|B_0|+p-O(h^{14}))/3$ triangles. The final deletions can destroy at most one packed triangle per removed edge. We obtain $3\nu(G)\ge |B|+p-o(p)$. Finally $|B|\sim t^2/2$ and $p\sim h^{15}$. This proves Theorem 1. $\square$
