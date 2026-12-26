# Equality in the matching extension forces the two-thirds bound

Draft, 26 December 2026 UTC. Proposed structural theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), pending independent review. No formal verification or priority claim.

## 1. Statement

Use the notation of [Theorem 1](obstruction.md). Let $H$ be the multigraph on the $c$ exceptional components with one edge for each square containing exceptional resources of two components. Take $h$ to be the **maximum** matching size of $H$, not just the size of an arbitrary maximal matching. Recall that $u=b-4c$ and that [Lemma 2](obstruction.md#2-matching-exceptional-components) gives

$$
g=3(b-p-c-h)-u=2b-3p+c-3h\ge0.
$$

**Theorem 10.** If $g=0$, then $c\le3h$, and hence $p\le2b/3$.

In particular, any example with $3p>2b$ must have $1\le g<c-3h$. The two-thirds bound holds when $c\le3h+1$. With all square sides and all exterior triangle edges in $P$, this gives the [factor-two cover](arrays.md#5-the-cover-consequence) in these cases.

The proof has two ingredients. A deficiency in the matching supplies an unmatched array meeting at most two other arrays. Equality in the extension makes all the remaining contacts of that array avoidable simultaneously. Its columns then give another packed triangle.

## 2. An unmatched component of small degree

**Lemma 11.** If $c>3h$, some maximum matching of $H$ leaves a vertex of degree at most two unmatched, counting degree with multiplicities.

Use the [Tutte–Berge formula](https://math.mit.edu/~goemans/18433S13/matching-nonbip-notes.pdf#page=1), Theorem 2.1. Parallel edges can be suppressed in this formula. Choose a set $S$ realizing

$$
h=|S|+\sum_K\lfloor |K|/2\rfloor ,
$$

where $K$ ranges over components of $H-S$. Let $B$ be the set of singleton components, identified with their vertices. Every component of order at least two satisfies $3\lfloor |K|/2\rfloor\ge|K|$. Consequently $|B|>2|S|$.

Start from any maximum matching. From its unmatched vertices in $B$, reach along any edge to $S$, then back by a matching edge if this returns to $B$. Continue until no more vertices can be reached. Write $R\subseteq B$ for the reached vertices in $B$. Any of these can be left unmatched by switching along a shortest such alternating path. Every member of $B\setminus R$ was matched to a vertex of $S\setminus N(R)$. Therefore

$$
|R|\ge|B|-|S|+|N(R)|>2|N(R)|.
$$

All edges at $R$ lead to $N(R)$, whose vertices have degree at most six even with multiplicities. Some vertex of $R$ has degree at most two. This proves the lemma.

## 3. The partition forced by equality

Assume $g=0$ and $c>3h$. Use Lemma 11 to fix a maximum matching leaving an exceptional component $L$ of degree at most two unmatched.

Each independent set in $D[U]$ gives the packing of Lemma 2. Thus $\alpha(D[U])\le u/3$ and equality holds by three-coloring. By the [Dvořák–Lidický partition theorem](https://doi.org/10.4230/LIPIcs.STACS.2017.28), Theorem 1, page 28:3, $D[U]$ has a partition into their 3-tight graphs. Its maximum degree and clique number are at most three. For the exact equality specialization, apply their theorem with $k=1$, $\Delta=3$ to the disjoint union of 306 copies. Fewer than 306 vertices are removed so some copy remains untouched. The listed pieces are connected, so that copy has the desired partition.

We use the following two facts about each piece on $3t$ vertices.

* Deleting any one internal edge permits an independent set of size $t+1$.
* Each piece other than a triangle has at most two vertices of degree less than three and has an independent set of size $t$ avoiding those vertices.

Here degrees refer to the induced piece. These small checks use [Figure 1(e)–(g), page 28:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.28/LIPIcs.STACS.2017.28.pdf#page=2), as well as the triangle. The [checker](tight-check.py) builds the three diamond necklaces by replacing one, two, or three vertices of a triangle with diamonds. Each incident edge goes to a distinct tip. It builds the two Havel necklaces from two triangles joined by one edge and two paths of length two. Between the internal vertices of those paths, add a common neighbor or the opposite tips of one diamond, as drawn. Finally it joins two triangles to alternating vertices of a six-cycle.

For each piece enumerate all $(t+1)$-subsets. Each internal edge is witnessed as the sole induced edge on some such subset. For the second check, enumerate the $t$-subsets using only vertices of degree three. With Python 3.10 or later, run the following command in this directory.

~~~sh
python3 -B tight-check.py
~~~

The [recorded output](tight-check.log) lists each piece, its order, its edge count, its number of vertices below degree three, and the number of edges witnessed in the first check. The last count must equal the edge count and all assertions must pass.

## 4. Lifting a single deletion

A link of $D[U]$ on a square belonging to $L$ cannot be internal to a piece in this partition.

Suppose otherwise. In its piece take the $t+1$ owners witnessing that link as their only induced edge. In every other nontriangle piece take the independent set of degree-three vertices. No such vertex has a neighbor outside its own piece.

It remains to choose one owner per remaining triangle piece. Each of its three owners has at most one neighbor outside that piece. Forbid an owner if its outside neighbor has already been chosen. At most two owners are forbidden in total, because in the first piece at most two selected vertices can have an outside neighbor. In a triangle the witnessing set has size two. In a larger piece only vertices below degree three can have such a neighbor, and each has degree two there.

One can make all remaining choices independently in the graph-theoretic sense. Give each available owner its outside link as an option, using a fresh private option if there is no outside link. For $s$ triangle pieces at least $3s-2$ options occur counting multiplicities. No option occurs more than twice, so there are at least $s$ distinct options. Indeed $\lceil(3s-2)/2\rceil\ge s$ for $s\ge1$. Hall's theorem gives distinct choices, hence no new conflict.

We have retained $u/3+1$ owners in $U$ with just one conflict. In Lemma 2 retain both exceptional owners on its square in $L$ instead of one. Omitting this square's face pays exactly for the additional exceptional owner. The packing has size $b+1$, impossible.

## 5. Freeing a whole array

By Section 4 every side in a square belonging to $L$ used by an owner in $U$ is outside that owner's piece links. Consequently, for a nontriangle piece the independent set of degree-three vertices avoids all those sides. For a triangle piece at most one owner can meet $L$. Indeed if two did, their common link could not lie inside the array by Section 4. Its square would then contain two distinct vertices of the array, impossible by [the induced-array lemma](arrays.md#2-the-induced-graph-on-twelve-vertices). The argument uses only that the link square is outside this particular array.

Keep one owner per triangle piece avoiding $L$. At least two choices remain per piece and each outside link occurs at most twice, so the same Hall argument applies. We retain $u/3$ independent owners while leaving all of $L$ untouched.

Use the matching extension of Lemma 2 outside $L$. At most two of the six squares in $L$ belong to another exceptional component. At most one of the two column sides in each of these shared squares has been occupied, since their other component can retain both of the corresponding owners only if the shared square itself was matched. But $L$ was left unmatched.

It suffices to gain two triangles beyond the six faces in $L$, instead of the one owner credited by Lemma 2. We have at most two occupied column positions, lying in distinct squares. Choose a column with no occupied side of its own and with at most one square carrying an occupied opposite side. Such a column exists. At least two columns have no occupation of their own, and the at most two occupations can each obstruct only one of these columns on the opposite side.

Pack the chosen column. If there is no opposite obstruction, take any one row and all six faces, choosing one face per square with the available sides. If there is one obstruction, take the two rows corresponding to that square's row resource and omit just that face. In either case there is a gain of two, contradicting $b$. This proves Theorem 10. $\square$
