# Even cuts on alternating four-cliques

26 December 2026 UTC. Proposed partial result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification or priority claim.

## 1. The result

Let $G$ be a finite simple graph. Write $\tau(G)$ for the minimum number of edges meeting every triangle. Color some edges blue, forming a set $B$, and the others red. A **contact** is a triangle with exactly two blue edges. Write $K$ for the graph joining contacts when they share an edge of $G$. Its independence number $\alpha(K)$ counts the largest packing of edge-disjoint contacts.

Assume every triangle has at least two blue edges and every edge lies in at most two contacts. A **block** in this note is a four-clique with two disjoint red edges. Form its incidence graph with one vertex for each block, one vertex for each vertex of $G$, and edges recording membership in blocks.

**Theorem 1.** If every component of the incidence graph has at most one cycle, then

$$
2\tau(G)\le |B|+\alpha(K).
$$

If $B$ is nonempty the bound is strict. [Theorem 3 below](#2-a-local-rank-test) allows more general intersections.

The [adaptive matching argument](adaptive.md) handled triangle-free $K$. Triangles in $K$ are troublesome because all four faces of a block can require repairs in one cut. Independent fair bits give expected repair cost $3/4$ in each block. Its contribution to $\alpha(K)/2$ is only $1/2$. We impose an even sum of bits on each block. This saves the missing quarter. We will see that it suffices to keep independence on certain sets of at most six vertices for the other contacts.

**Corollary 2.** Take a maximum packing of $k$ edge-disjoint triangles and $b>0$ of its members with no private page. Thus no triangle meets the packed edges in just one edge belonging to a chosen member. Delete the edges of the other $m=k-b$ members and color the $3b$ chosen edges blue. Give the other remaining edges the color red. Under the contact load bound and incidence condition of Theorem 1,

$$
\tau(G)\le 2k+m-1 .
$$

This gives Tuza's inequality if $m\le1$.

**Proof.** No all-red triangle remains, since it could have enlarged the packing. A triangle with just one blue edge would be a private page. Any remaining contact packing has size at most $b$, since we can restore the $m$ deleted members. Theorem 1 gives cost strictly below $2b$ in the remaining graph. Buy the $3m$ deleted edges and use integrality. $\square$

## 2. A local rank test

First we identify the exceptional components of $K$. If three contacts pairwise share edges, the shared edges must all be distinct by the load bound. Two such contacts can be written $abc,abd$. The third must use either $ac,ad$ or $bc,bd$, forcing the four-clique. Its red edges form a matching since a triangle cannot have two red edges. There must be at least two because a single edge can account for only two contacts in the clique. Thus we have a block. All four faces are contacts and every edge lies in two of them. They give an entire component of $K$ isomorphic to $K_4$. In particular blocks share at most one vertex in $G$. An exterior triangle using a block edge must be all blue.

Remove these components from $K$ and denote the triangle-free remainder by $K_0$. For each adjacent pair $abc,abd$ in $K_0$ the **base set** is $\lbrace a,b,c,d\rbrace$. The other neighbors of the pair use sides $ac,bc,ad,bd$ with at most one neighbor per side. Call the third vertex of such a neighbor its tip. Every tip lies outside the base set. Within each of the two lists belonging to $abc$ and $abd$, respectively, the tips are distinct. Otherwise $K_0$ would have a triangle.

Choose a family $\mathcal F$ of blocks. Over the field with two elements let $M$ be the matrix whose rows are their vertex indicators. The following sets $D$ are the domains to test.

* The two endpoints of each blue edge and of each red edge of a block.
* The three vertices of each isolated contact of $K_0$.
* For each adjacent pair in $K_0$, its base set together with any zero, one or two distinct tips.

Require that no nonzero vector in the row space of $M$ has support contained in a domain $D$. Equivalently, deleting the columns in $D$ must preserve the rank of $M$. This is a polynomial number of rank tests over a two-element field.

**Theorem 3.** If the tests hold, and $r$ blocks are outside $\mathcal F$, then

$$
2\tau(G)\le |B|+\alpha(K)+r/2.
$$

If $B$ is nonempty the inequality is strict.

**Cut law.** Give the vertices a uniformly random bit vector $x$ satisfying $Mx=0$. Every tested domain receives independent fair bits. Indeed a linear relation on these bits valid for the whole kernel extends by zero to a vector in its orthogonal complement, the row space. With no such nonzero relation, projection onto the domain is surjective and every fiber has the same size.

Buy every blue edge with equal endpoint bits. This costs $|B|/2$ in expectation and covers all-blue triangles. A contact is missed when both blue edges cross between the two bit values.

**Cost in a block.** The row space has only even-weight vectors. On the four vertices of any block there is no relation supported on just two vertices, by the rank tests. Thus the four bits are either uniform or uniform subject to even parity. Every selected block has the second law. Write the vertices in order around the blue cycle. For even parity the only misses occur when the bits alternate. Then all four contacts are missed and the two red edges suffice. The expected cost is $2\cdot 2/8=1/2$. At odd parity there is exactly one miss, at the unique vertex of the minority bit. Thus unrestricted bits cost $3/4$ on average. If there are $p$ blocks the expected cost of these repairs is at most $p/2+r/4$.

It remains to bound repairs in $K_0$ by $\alpha(K_0)/2$ in expectation. The original [matching bound](adaptive.md#3-a-matching-bound) loses a little too much when parity relates the tips. We give a stronger bound next.

## 3. Matching with a larger weight at degree three

In a graph $H$ with degrees $d_u$ define the following weights for edges with endpoint degrees $i,j$.

$$
w(i,j)=
\begin{cases}
1/\max(i,j)&\min(i,j)=1,\\
2/5&i=j=2,\\
3/10&\text{otherwise}.
\end{cases}
$$

**Lemma 4.** If $H$ is triangle-free with maximum degree at most three, its matching number is at least $\sum_{uv\in E(H)} w(d_u,d_v)$.

**Proof.** Match any leaf with its neighbor $v$ and delete them. The deleted edges all meet $v$ and have total weight at most one. The remaining weights cannot decrease. By induction we may discard isolated vertices and assume minimum degree at least two.

All incident weight sums are now at most one. Use the [Tutte–Berge formula, Theorem 2.1 in Goemans's 2013 notes](https://math.mit.edu/~goemans/18433S13/matching-nonbip-notes.pdf#page=1). It gives the matching number as the minimum over vertex subsets $U$ of

$$
|U|+\sum_{C}\lfloor |C|/2\rfloor
$$

where $C$ runs through the components of $H-U$. Edges meeting $U$ cost at most $|U|$ in total. For a component of order $n$ let $\ell$ count its vertices of degree two in $H$, let $m$ count its internal edges and $t$ the internal edges joining two of those $\ell$ vertices. The internal weight is

$$
3m/10+t/10\le 9n/20-\ell/20
$$

since $2m\le 3n-\ell$ and $t\le\ell$. This suffices for even $n$ and for $n\ge10$. For $n=9$ it works if $\ell\ge1$, and otherwise $m\le13$ gives weight at most $39/10$. For $n=7$ it works if $\ell\ge3$. When $\ell\le1$ use $t=0,m\le10$. When $\ell=2$ use $t\le1,m\le9$.

For $n=5$ at most five edges suffice by the weight bound $2/5$ per edge. If there are more, some vertex has three neighbors. These form an independent set. The fifth vertex must join all three, giving exactly the complete bipartite graph with parts of size two and three. Every edge then has weight $3/10$. For $n=3$ there are at most two edges, and $n=1$ has none. Each component therefore contributes at most $\lfloor n/2\rfloor$, proving the lemma. $\square$

## 4. Conditional estimates and proof of Theorem 3

Let $H$ be the subgraph of $K_0$ induced by the missed contacts. Use a maximum matching in $H$ to buy one shared edge per matched pair and buy one edge per unmatched contact. Each contact in $K_0$ is missed with probability $1/4$ by the domain tests, so with $n=|V(K_0)|$ the expected cost is at most $n/4-\mathbb E\mu(H)$, where $\mu$ is the matching number.

Fix adjacent contacts $abc,abd$ of degrees $i,j$ in $K_0$, with $i\le j$. The base bits are independent and fair, so both contacts are missed with probability $1/8$. Condition on any such assignment to the four base bits. A further neighbor is missed when its tip has one prescribed bit. The two lists of tests have lengths $i-1,j-1$. A tip appearing on both lists gives either agreeing or opposite tests. At most one tip gives opposite tests by [the geometric argument in Lemma 4 of the adaptive proof](adaptive.md#4-conditional-degrees). Here every side in a listed contact belongs to $K_0$, so no contact on that side can belong to a block. Equivalently one can apply the lemma after deleting the block edges, which preserves all contacts of $K_0$.

The conditional distribution on the distinct tips is uniform on an affine subspace. The rank tests imply independence on every set of at most two tips even after fixing the base. There are at most four distinct tips. Hence at most one nontrivial parity relation occurs. In fact each relation must involve at least three tips, and the sum of two different such relations would involve at most two. There is no restriction on the right side of a possible parity equation.

**Lemma 5.** The conditional expectation of $w(d_{abc},d_{abd})$ for the degrees in $H$ is at least

$$
23/60+z_i+z_j,\qquad z_1=1/6,\quad z_2=1/20,\quad z_3=0 .
$$

**Proof.** The two degrees are one plus the numbers of successful tests. Here are the minima with the two possible forms of the distribution.

| $i,j$ | Independent distinct tips | One parity relation |
| --- | ---: | ---: |
| $1,1$ | $1$ | — |
| $1,2$ | $3/4$ | — |
| $1,3$ | $7/12$ | — |
| $2,2$ | $1/2$ | — |
| $2,3$ | $13/30$ | $9/20$ |
| $3,3$ | $23/60$ | $23/60$ |

With independent distinct tips, increasing the weights incident to degree three gives these bounds directly from [the earlier calculation](adaptive.md#4-conditional-degrees) with the new weights substituted. In detail, only the $(2,3)$ and $(3,3)$ rows can change. The possible averages there, in the same order of repeated tests as in that calculation, are respectively

$$
(59/120,11/20,13/30),\qquad
(203/480,37/80,21/40,23/60,2/5).
$$

For the other column, encode each distinct tip by the success bit of its first test. This may change the right side of the parity relation. For three such bits list the four assignments of the prescribed parity. For $(2,3)$ their averages for the two parities are $8/15,9/20$. For $(3,3)$ with one repeated tip, agreeing tests give $1/2,17/40$, and opposite tests both give $23/60$. With four distinct tips and a relation on three, average also over the free fourth bit to obtain $53/120,97/240$. With a relation on all four, the eight assignments per parity give $107/240,2/5$. For example under odd parity exactly one or three tests succeed. In four cases the weight is $1/2$ and in four cases it is $3/10$. The table follows, and each minimum implies the stated inequality. $\square$

**Completing the estimate.** In each nontrivial component of $K_0$ use $n_i$ for the count of vertices of degree $i$ and $n$ for its order. Restrict $H$ to that component. By Lemmas 4 and 5 each adjacency gives expected matching weight at least one eighth of the bound in Lemma 5. Thus twice the expected repair cost in that component is at most

$$
\frac n2-2\mathbb E\mu(H)
\le\sum_{i=1}^3 n_i\left(\frac12-\frac i4(23/120+z_i)\right)
=\frac{197}{480}n_1+\frac{91}{240}n_2+\frac{57}{160}n_3.
$$

Apply the [Heckman–Thomas comparison for triangle-free subcubic graphs](adaptive.md#5-from-local-savings-to-a-cover). The three coefficients fall below $1/2,3/7,5/14$ by $43/480,83/1680,1/1120$ respectively. In a difficult component the correction $1/7$ is absorbed by the margin on at least four degree-two vertices. An isolated contact costs $1/4$ in expectation. Summing the component bounds gives at most $\alpha(K_0)/2$ for the expected repair cost.

Since $\alpha(K)=p+\alpha(K_0)$, the block repairs and blue purchases now give the bound of Theorem 3. If $B$ is nonempty the all-zero assignment has positive probability and costs $|B|$. This exceeds the claimed upper bound on expected cost since $r\le\alpha(K)\le |B|/2$. At least one assignment must therefore cost strictly less than the claimed bound. $\square$

## 5. Why few incidence cycles suffice

Take all blocks as rows of $M$. For a subfamily of $s$ rows their sum is supported on the vertices lying in an odd number of those blocks. We prove the rank tests of Theorem 3 from the following condition, which permits some components with several cycles.

**Proposition 6.** Suppose every subfamily of at least four blocks has at least eight vertices in an odd number of its members, or else has zero row sum. Then the rank tests hold. In particular they hold if each component of the incidence graph has at most one cycle.

**Proof.** No domain has size greater than six. We first show that a domain meets any one block in at most two vertices. For an isolated contact this follows since no side can lie in a block. Consider a base set with up to two tips. The only two base vertices that could belong to one block are $c,d$ because the other pairs are all sides of the two contacts. A block containing both cannot contain a tip, since each tip has a contact edge to at least one of $c,d$.

Suppose a block contains one base vertex and two tips. An exterior vertex sees at most two vertices of the block, and when it sees two, the triangle they make with it is all blue. Indeed any three vertices of the block contain a red edge, which cannot lie in an exterior triangle.

* If the base vertex in the block is $a$, the tips must occur on $bc,bd$. Then $b$ sees three vertices of the block. The same argument applies to $b$.
* If it is $c$, the tips must occur on $ad,bd$. Vertices $a,b$ each see $c$ and one tip, and $d$ sees both tips. All six of these incident edges must be blue. This makes $ab,ad,bd$ red by the contact colors, which is impossible. The case of $d$ is symmetric.

This proves the intersection bound. A single row cannot be supported on a domain. Nor can the sum of two rows, since each block has at least three vertices outside the other.

For three rows, a sum of weight at most six requires all three pairs of blocks to meet at three distinct vertices. Indeed each pairwise intersection has size at most one and a vertex in all three blocks leaves ten vertices of odd multiplicity. In the only case left there are six vertices in just one block each and three shared vertices. The shared vertices form a triangle on edges of the three different blocks, so this triangle is all blue. In each block the two vertices unique to it now form the opposite blue edge. Each is joined by a blue edge to exactly one of that block's shared vertices.

A domain containing the six unique vertices would consist of exactly these vertices. Any edge belonging to a contact of $K_0$ between two such vertices must join different blocks. Together with the shared vertex of those two blocks it forms an exterior triangle, necessarily all blue. Each of the six vertices can therefore have at most one such neighbor. Its unique blue incidence to a shared vertex determines the other block, and that block has just one unique vertex joined to the shared vertex by blue. This excludes even a single contact of $K_0$ on the six vertices. Every domain of size six contains such a contact, a contradiction.

The stated condition handles all larger subfamilies. To obtain it from the incidence hypothesis, restrict the incidence graph to the chosen $s$ blocks and their $v$ incident vertices. It has $4s$ edges and at most one cycle per component, so $4s\le s+v$. At most $4s-v$ of those $v$ vertices occur at least twice. Hence at least $2v-4s\ge2s$ are in just one chosen block. For $s\ge4$ this gives at least eight, proving the proposition and Theorem 1. $\square$

## 6. Reproduction and limits

Use Python 3.10 or later with assertions enabled and the standard library. From this directory run the following in a shell with diff.

~~~sh
python3 -B parity-check.py | diff -u parity-check.log -
~~~

Expect no differences. The [script](parity-check.py) and [output](parity-check.log) check the expected costs on the block, the conditional averages in Lemma 5 and the coefficient margins. The checks allow either right side for each possible parity relation. They supplement the written argument.

The incidence hypothesis need not hold for arbitrary block families. Failure of the rank test alone does not rule out a better cut law or another way to repair missed contacts. The [maximum packing examples](exact-support.md) show that the strengthened inequality itself can fail without the intersection condition. The general Tuza question remains open.
