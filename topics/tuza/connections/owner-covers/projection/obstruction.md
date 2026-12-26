# How many sealed squares allow a maximum exterior packing?

26 December 2026 UTC. Structural theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No formal verification or priority claim. The [first review](square-review.md) identified the matching argument behind Lemma 2 and excluded the threshold of the earlier cover calculation. The weighted simultaneous additions in Lemma 3 sharpen the resulting packing bound. [Independent review](obstruction-review.md).

## 1. Statement and basic geometry

Let $G$ be finite and simple. Take $p$ four-cliques with pairwise disjoint edge sets. In each designate two opposite edges as diagonals and suppose each diagonal lies on no triangle outside that four-clique. Call these four-cliques squares. The other four edges of each are its sides. An exterior triangle lies inside none of the squares.

**Theorem 1.** If some maximum packing $P$ of $b$ edge-disjoint triangles in $G$ consists entirely of exterior triangles, then

$$
22p\le15b.
$$

No restriction is imposed on the remaining edges or triangles. In particular an exterior triangle need not belong to $P$. This is a structural restriction relevant to the square obstructions in the cut method for Tuza's conjecture. It does not prove that conjecture.

A resource is a pair of opposite sides in a square. Each square has two resources. Each packing member, called an owner, uses at most one side per square and cannot use a diagonal. Form the graph $D$ on owners with adjacency when two owners occupy opposite sides of a square. Its maximum degree is at most three. Each edge of $D$ represents its own resource. Indeed two owners using opposite sides cannot meet in a vertex, because their only possible shared vertex would be a common outside tip creating an exterior triangle on a sealed diagonal. If they used opposite sides in two different squares, those squares would have a common vertex from each owner and hence a common edge, which is impossible.

If a subset of owners is retained, one can append a face of every square where no resource is occupied twice. In each such square choose an unused side of each resource. These sides meet and the diagonal between their other endpoints is available. All the faces can be appended simultaneously.

Call the four-clique components of $D$ exceptional. Write $c$ for their number, $U$ for all other vertices and $u=b-4c$. Each exceptional component occupies six resources in six distinct squares. Its owners are vertex-disjoint, so two resources from the same component cannot occur in one square. Indeed this would require two sides from one owner or four sides from vertex-disjoint owners.

## 2. Matching exceptional components

Write $w,z$ for the numbers of squares containing zero and two exceptional resources respectively. The other squares each contain one. Counting exceptional resources yields $z-w=6c-p$.

Form a multigraph on exceptional components using the $z$ squares as edges. Its maximum degree is at most six, with no loops. Take a maximal matching of size $h$. We have $z\le11h$, since each matched edge meets at most eleven edges including itself and every edge meets a matched edge.

**Lemma 2.** Fix a proper three-coloring of $D[U]$ and write $a_i$ for its three class sizes. Put $x=b-p-c$. Then $x\ge a_i+h$ for every $i$, and $g=3(x-h)-u\ge0$.

Such a coloring exists by [Brooks's theorem](https://doi.org/10.1017/S030500410002168X), coloring components of maximum degree at most two greedily. Keep all owners in class $i$, both owners on the matched resource of every matched component, and one owner per unmatched component. The only doubly occupied resources occur in the $h$ matched squares. Appending the other faces gives

$$
b\ge a_i+c+2h+p-h.
$$

Summation proves the lemma.

## 3. More than one addition per color

A link of $D[U]$ is available if its square has an exceptional resource belonging to an unmatched component. Otherwise it is unavailable. For $v\in U$ let $d(v)$ be the number of incident unavailable links. Then

$$
\sum_{v\in U}d(v)\le 4w+22h-2z.
$$

Indeed the $w$ squares account for at most four ends each. Matched components have $12h$ resources, of which at least $z+h$ belong to squares with two exceptional resources. This follows because each of those squares meets the matching, and each matched square contributes twice. At most $11h-z$ matched-component resources can thus be paired with links in $U$.

One geometric observation will allow additions that have two neighbors in a chosen color. If an owner $v$ in $U$ uses the other resource at two different squares of the same exceptional component, its third edge is in a third square of this component. To see this, the two sides used by $v$ meet at a vertex $s$. This vertex belongs to one of the four disjoint owners of the component, say $X$. Each square contains a side of $X$ and a side of one other owner. The two other owners $Y,Z$ are distinct. Write $v=syt$, with $y\in Y$ and $t\in Z$. The square joining $Y,Z$ contains $y,t$, since in each of $Y,Z$ the two square sides toward the other two owners meet at a vertex. More explicitly, let $y'$ be the common vertex of the sides of $Y$ toward $X$ and $Z$, and define $t'$ similarly. The vertex $s$ is adjacent to $y',t'$ by the two squares at $X$. Hence $y't'$ is a side of the square joining $Y,Z$, as $s$ is outside this square. Likewise $sy'$ and $st'$ are sides, because $t'$ and $y'$ are outside the other two squares. The only vertex on the opposite owner side joined to $s$ by a side is $y'$ or $t'$ respectively. Thus $y=y'$ and $t=t'$. In particular if the two links at $v$ are available through the same component, its third link cannot be unavailable. The third edge could be the only occupied side of its resource.

**Lemma 3.** We have $2u\le16g+4w+22h-2z$.

Give every $v$ with $d(v)\le1$ weight $2-d(v)$. Each such vertex chooses a target color different from its own. If $d(v)=0$, choose a color with at most one neighbor, possible by the degree bound. If $d(v)=1$, choose the other color avoiding the unavailable neighbor. All links to the chosen color are available. Record for $v$ the exceptional components used by these links. At most two are recorded. In the two-link case they are distinct by the geometric observation.

For each target $i$, call two candidates incompatible if they are adjacent in $D[U]$ or record a common component. Suppose $k_i$ pairwise compatible candidates target $i$. Keep them along with the entire color class in the construction of Lemma 2. For every link to that class, keep both owners on the associated exceptional resource instead of one in that component. This is possible because the components are distinct and unmatched. Each such link now costs one omitted square face and gives one extra owner in its component. These changes cancel. Thus $x\ge a_i+h+k_i$, so $\sum_i k_i\le g$.

We can choose the compatible sets with total size at least one sixteenth of the candidate weight. Process each color separately, greedily selecting candidates and removing them and their incompatible neighbors. Give priority to those recording zero or one component. A given component is recorded by at most six candidates of a given target, since each of its six resources can provide at most one link-end outside that target class with the other end inside.

A candidate with no recorded component removes at most four candidates, of weight at most two each. One recording a single component removes at most eight candidates, counting itself, at most five others recording that component and at most two neighbors outside the target color. Once all these candidates are gone, only weight-one candidates recording two components remain. Each removes at most twelve candidates, counting itself, at most ten sharing a component, and at most one neighbor outside the target. Thus each selection removes weight at most sixteen.

The candidate weight is at least $2u-\sum_v d(v)$. The bound on unavailable links now gives the lemma.

## 4. Combining the counts

Substituting the definitions gives

$$
12b-17p=6g+w+18h-z,\qquad
9b-12p=u+4g+12h .
$$

Twice the first identity minus the second gives

$$
15b-22p
=8g+2w+24h-2z-u
\ge13h-z\ge2h\ge0,
$$

by Lemma 3 and $z\le11h$. This proves Theorem 1.
