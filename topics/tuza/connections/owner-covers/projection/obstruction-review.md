# Independent review of the sealed-square packing bound

Agent-assisted open review, 26 December 2026 UTC, for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [Theorem 1](obstruction.md) and [Theorem 4](equality.md), with SHA-256 prefixes `ee803fb8f82a` and `3806a54b77b5` respectively.

**Verdict.** Both proofs pass. For the specified $p$ edge-disjoint four-cliques with sealed opposite diagonals in a finite simple graph, if a maximum triangle packing of size $b$ consists entirely of exterior triangles, then $22p<15b$ when $b>0$. If $b=0$, then $p=0$. The hypotheses occur in examples, including ones with exceptional components. This is a restriction on the packing. It does not settle [Tuza's covering conjecture](https://doi.org/10.1007/BF01787705). No Lean or Rocq coverage or priority claim.

## The packing argument

A triangle using two sides of one square lies in that square. A triangle using its diagonal must also lie there. In particular, an exterior owner uses at most one side per square. Owners on opposite sides cannot meet at their outside tips, since a shared tip is adjacent to both ends of either sealed diagonal. They are vertex-disjoint. A second square connecting these same two owners would share a vertex from each of the two owners with the first square. The two squares would then share the edge between those vertices.

Thus $D$ is simple and subcubic. In a four-clique component the four owners are vertex-disjoint in $G$, and their six links must lie in six distinct squares. Each owner uses all its edges on these links. A square with no doubly occupied resource has an unused side in each opposite pair. They meet, and the diagonal closing the face is available. Faces from different squares have disjoint edges, even if their vertices intersect.

The square count gives $z-w=6c-p$. In the multigraph, both endpoints of a matched edge have degree at most six, and their incident-edge lists overlap at that edge. This gives $z\le11h$ even with parallel edges. Every square with two exceptional resources meets at least one matched component, and a matched square meets two. At least $z+h$ of the $12h$ matched-component resources therefore occur in these squares. Among the remaining ones, at most $11h-z$ can have an opposite pair used by a link in $D[U]$. Each such link contributes two ends. Along with the $4w$ possible ends in squares without exceptional resources, this gives the stated bound for $\sum d(v)$.

[Brooks's theorem](https://www.cambridge.org/core/books/abs/topics-in-chromatic-graph-theory/brookss-theorem/854C6C31329CA1F88FA91417A1F645BC) applies at maximum degree three with the four-clique components removed. Greedy coloring suffices at smaller degrees. For each color, the retained $a_i+c+2h$ owners conflict on exactly the $h$ matched squares. Appending $p-h$ faces proves Lemma 2.

For the geometry used in Lemma 3, fix any three owners $X,Y,Z$ from one exceptional component. In each owner take the common endpoint of its sides toward the other two. Each pair of these endpoints is joined in its corresponding square. The third endpoint is outside that square, so the three edges are sides by sealing. They cross between owners and therefore use the three complementary resources. In particular, once an outside owner uses two complementary sides in this component, their intersection belongs to the owner common to both squares. At that intersection each square has only one incident complementary side. Thus the outside owner must be exactly the crossing triangle just constructed. If its third edge gives a link, the link also uses a complementary resource of this same component. This proves the distinctness needed for a candidate with two target links and an unavailable neighbor.

A candidate with $d=0$ can choose a target with at most one neighbor by the degree bound. A candidate with $d=1$ avoids the unavailable neighbor's color and has at most two target neighbors. For compatible candidates all new conflicting links use distinct unmatched components. For each such component replace the original singleton by the two owners of the associated exceptional resource. That creates just one internal link, in the very square already lost to the new conflict. No other square is lost. The three choices of retained color yield three separate packings, so summing the three bounds gives $\sum k_i\le g$.

At most six candidates can record one component for a fixed target. Each of the six squares has just one complementary pair and at most one endpoint outside the target with a neighbor inside. A candidate recording no component deletes weight at most $4\cdot2$. A candidate recording one deletes weight at most $(1+5+2)\cdot2$. Once those are gone, the remaining candidates all have weight one and delete weight at most $1+10+1$. This proves the factor sixteen. The total candidate weight exceeds $2u-\sum d(v)$ by the number of vertices with $d=3$. Writing $L=16g+4w+22h-2z-2u$, the final combination is exactly

$$
2(15b-22p)=L+2(13h-z).
$$

Here $L\ge0$ by Lemma 3 and $13h-z\ge2h$. I also checked both intermediate linear identities coefficient by coefficient.

## Why equality is impossible

Equality forces $h=z=L=0$. Consequently each inequality in the weight calculation is tight. Every allowed greedy order must delete weight sixteen at every selection. A candidate recording no component or recording one at weight one could go first and save weight. Thus every one-component candidate has weight two and exactly seven incompatible neighbors, all of them one-component candidates. In their incompatibility graph each closed neighborhood has size eight. Selecting its center first cannot leave a surviving neighbor of a deleted vertex, since selecting that survivor next would delete less than sixteen. These neighborhoods must therefore be components isomorphic to $K_8$. In each such clique, every represented component would need at least six representatives because each candidate has at most two neighbors outside its recorded component. One component supplies at most six, and two require at least twelve. This excludes the cliques. The weight bound of twelve excludes the remaining two-component candidates.

There are now no candidates and no vertices with $d=3$, so all $d=2$ and $g=0$. The unavailable links are disjoint cycles spanning $U$. Every square without an exceptional resource provides both links, by tightness of the endpoint count. All three color classes have size $x=u/3$. If one vertex lacked one of the two other colors among its cycle neighbors, adding it to that color would cost at most one available link, which can be absorbed as before. This forces period three. On a longer cycle, choose $s$ and its neighbor $v$ as in the proof. Neither neighbor of $v$ has an unavailable conflict after replacing $v$ by both neighbors. Any available conflict involves the added neighbor other than $s$, which has at most one available link. The resulting gain is impossible. Hence the cycles are triangles.

From $g=h=0$ and $22p=15b$ we obtain $c=b/22>0$. The crossing triangle $T$ of any three owners in one exceptional component is exterior, since its sides occur in three distinct squares. No exceptional owner uses these complementary resources because $z=0$. Every other owner has two edges in squares without an exceptional resource. Thus $T$ is outside the packing.

The key claim is that at most one owner in each triangular group uses a resource of $T$. Two owners of the same group cannot use the **same** resource of $T$, since that would give them a second link in $D$. For two distinct resources, use $Q,R,N,a,d,s$ as in the draft. The two owners are disjoint, so $a\ne d$. If $s$ belonged to $N$, its intersections with $Q,R$ would force $s=a=d$. Thus $s$ lies outside $N$. In particular $d$ lies outside $Q$, and $a$ outside $R$.

* Two physical contacts on $T$ would share $s$.
* For one physical contact, $s$ is that owner's outside tip relative to $N$. It is adjacent to both endpoints of its owner's side in $N$ and also to $d$ on the opposite side, through $R$. This exposes a diagonal of $N$.
* With two opposite contacts, $a$ is adjacent to $s$ in $Q$ and to $d$ in $N$. Since $d$ also sees $s$, the edge $sa$ cannot be a diagonal of $Q$. The analogous argument works for $sd$ in $R$. The contacts being opposite forces $a,d$ to be the other two vertices of $X$. But $ad$ is already in the square joining $X$ to the fourth exceptional owner. That square differs from $N$.

After deleting contacts with $T$, each group offers at least two distinct exits. An exit in any square must be in a square with an exceptional resource, since the other squares use all four sides for the cycle links. Thus exits cannot conflict with cycle sides in other groups. Each exit is available to at most two groups, so counting incidences proves Hall's condition for every subset of groups. The selected owners avoid each other and $T$ in resources and in physical edges. One owner from each exceptional component can also be retained. Appending one face per square gives $p+c+u/3+1=b+1$. This finishes the strictness check.

For exposition, I recommend stating explicitly that two uses of the same resource in a group would give a second link, and that every side in a square with no exceptional resource is already on a cycle link. Both statements follow from the preceding arguments.

## Nonvacuity and scope

The smallest useful example takes one square and adds two new vertices, each adjacent just to the ends of one of two opposite sides. The two exterior triangles are edge-disjoint. Every face uses one of those sides and any two faces share an edge, so the packing number is two. Disjoint unions give arbitrarily many squares.

For examples with exceptional components, index twelve vertices by $(i,j)$ with $0\le i,j<4$ and $i\ne j$. For rows $i,k$ and the complementary indices $j,l$, use a square with cyclic order $(i,j),(i,l),(k,l),(k,j)$. Add one new tip on each of the twelve sides connecting different rows. The four row triangles and twelve tip triangles give an exterior packing. The script below verifies an edge weighting of total weight sixteen giving at least one to every triangle, so the packing is maximum. A second example identifies the first square of two copies by a quarter turn and adds tips only on sides unused by the eight row triangles. The resulting packing has $b=28$, $p=11$ and $z=h=1$. Thus the matched-component step also arises in actual graphs.

I compared these assertions with the following results on research commit `b33b3896af66fffa246548570764ca50ccf479fe`.

* In the [even cut proof, Corollary 2 and §2](https://github.com/ProgramComputer/open-math-research/blob/b33b3896af66fffa246548570764ca50ccf479fe/topics/tuza/connections/owner-covers/parity.md), after the other packed edges are deleted, the retained packing is maximum because a larger one could be extended by the deleted owners. The alternating blocks meet the sealing hypothesis, and their faces use a red edge, so the retained packing is exterior. No incidence condition is needed for the present packing bound. The cut theorem's conclusion concerns covers.
* The [exact-support examples](https://github.com/ProgramComputer/open-math-research/blob/b33b3896af66fffa246548570764ca50ccf479fe/topics/tuza/connections/owner-covers/exact-support.md) have $p=o(b)$. Their obstruction to a stronger cover bound is compatible with the new packing restriction.
* The [paired-cover cells](https://github.com/ProgramComputer/open-math-research/blob/b33b3896af66fffa246548570764ca50ccf479fe/topics/tuza/paired-covers/README.md#application-to-cells) impose extra conditions on all triangles. Their packing construction uses internal faces and supplies no automatic maximum exterior packing.
* The earlier cover threshold $p\ge12b/17$ is impossible for $b>0$, since $15/22<12/17$. The present result still allows $2b/3<p<15b/22$. For instance, the integer counts $b=28,p=19$ pass this numerical bound. This does not assert that those counts are realizable.

## Reproduction

Use Python 3.10 or later with assertions enabled and the standard library. Run [the review script](obstruction-review.py) from this directory.

~~~sh
python3 -B obstruction-review.py
~~~

I ran it with Python 3.13.5. The coefficient checks passed. The script enumerated all 512 graphs on six labelled vertices containing one fixed square. Of these, 162 preserve both seals. Their counts by (packing number, exterior packing number) are $(1,0):46$, $(2,1):92$, $(2,2):8$ and $(3,2):16$. The two larger packing certificates passed.

On the twelve-vertex construction before adding tips, exactly one of 64 choices of diagonals preserving the row sides sealed every square. The unrestricted packing number was nine and the exterior packing number eight. This illustrates why maximum cardinality in the entire graph matters. The script also rejected all 384 local contact choices with fresh labels for the two outside tips. The general proof above allows arbitrary additional identifications consistent with the hypotheses.

As a separate check of the one-component experiment, I computed the maximum packing remaining in that six-square graph for each of the 4,096 subsets of its twelve inter-row sides forbidden by other owners. Consider independent groups of positions on these sides. A singleton is forbidden with probability $1/3$. For a pair, neither, only the first or only the second is forbidden, each with probability $1/3$. Allow a pair only between squares on complementary row pairs. Among all 343 such partitions the minimum expected packing number minus six is $237706/177147$, attained only by all singletons. This calculation is conditional on the stated distribution. Neither proof reviewed above relies on that experiment.
