# Reserving a single array side in each tree

26 December 2026 UTC. Extension of [Theorem 5](arrays.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No formal verification or priority claim. [Independent review](extensions-review.md).

## 1. Statement

Use the notation of [Theorem 1](obstruction.md) and [Theorem 5](arrays.md), and suppose that $z=0$, so no square has exceptional resources on both opposite pairs. Recall that $F$ is obtained from $D[U]$ by keeping only links whose square has no exceptional resource.

**Theorem 9.** Suppose $U$ can be partitioned into triangles of $F$ and disjoint additional sets $V_1,\ldots,V_r$, with the following certificates for each $V_i$.

* There is an independent set $I_i$ in $D[V_i]$ of size at least $|V_i|/3$.
* Each owner in $I_i$ has all three of its sides on links of $F[V_i]$.

Then

$$
p\le 2b/3-1510c/177147 .
$$

In particular this holds if $F$ has a triangle factor. There is no requirement that a connected component of $F$ meet an exceptional array in only one owner. The [cover consequence](arrays.md#5-the-cover-consequence) applies unchanged.

The proof allows the triangle groups to be joined by arbitrary links of $F$. A component of groups will sometimes need to use one side of an exceptional array, but never more than one. We compare that dependent choice with the independent choices used in Theorem 5.

## 2. The tree assignment

Keep the sets $I_i$. Their members have no edge in any array square and have no link to any owner outside their respective sets $V_i$.

For each triangle group, its three owners each use two of their sides on links inside the group. Call the third side of each its exit. Construct a multigraph with one vertex per group. Draw an edge for each link of $F$ between groups, using one exit of each. An exit in a square of an exceptional array is called marked. An exit not used in the multigraph and not marked is free. In particular, an exit linked to an owner outside the groups is safe for this purpose, since that owner cannot belong to a reserved set $I_i$.

We wish to keep one owner from each group without retaining both ends of any link in $F$. A component of the multigraph with a cycle can do this without marked exits. Choose a cyclic direction, allowing also a cycle of two parallel edges, and choose one exit per vertex along the cycle. At each other vertex choose the first edge on a shortest path to the cycle. No edge is used twice. A tree with a free exit can similarly choose that exit at the root and direct all other vertices toward the root.

For a remaining tree of $n$ vertices, all exits except those used by tree edges are marked. There are

$$
3n-2(n-1)=n+2
$$

such exits. Choose one of them uniformly and independently per tree. Take that exit at its vertex and direct the rest of the tree toward this root. A single vertex is allowed.

This keeps at least $u/3$ owners in all, with no double occupancy of a resource on a square having no exceptional resource.

## 3. Domination in a single array

Fix one exceptional array. In a given tree of the last kind, let $r$ of its $n+2$ marked exits be slots of this array. By [Lemma 6](arrays.md#2-the-induced-graph-on-twelve-vertices), each triangle group contributes at most one, so $r\le n$. The set of these slots occupied by the random choices in this tree is empty or a singleton. Its nonempty probability is

$$
\frac{r}{n+2}\le\frac{r}{r+2}\le 1-(2/3)^r ,
$$

where the last step uses $(1+1/2)^r\ge1+r/2$.

The rightmost probability is the chance that at least one of $r$ independent trials of probability $1/3$ succeeds. Thus we can couple the actual occupied set to a subset of the set of successful trials. When $r>0$ and at least one trial succeeds, with probability

$$
\frac{r/(n+2)}{1-(2/3)^r}
$$

select one of the successes uniformly. Otherwise take the empty set. Symmetry gives exactly the required law. The case $r=0$ requires no choice.

Use independent couplings for different trees and include independent synthetic trials at all unoccupied positions outside these trees. Each position belongs to at most one owner, and an owner from any triangle group has only its exit available for an array. Consequently the actual occupancy is dominated by independent trials on the twelve positions. This comparison is for one array at a time. It need not preserve the joint law between different arrays, since only their expected contributions are summed.

By monotonicity of the gain function in Theorem 5 and its $j=0$ calculation, the expected gain per array is at least $237706/177147$. A face can still be added to every square outside the arrays, so

$$
b\ge p+u/3+(237706/177147)c .
$$

This is the stated inequality. $\square$
