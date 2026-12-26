# Adding a vertex above an independent triangle transversal

Research reduction toward a partial theorem for [Tuza's conjecture](https://doi.org/10.1007/BF01787705), [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). Research draft of 26 December 2026. No formal verification or priority claim.

## 1. Statement and idea

All graphs are finite and simple. Write $\nu(G)$ for the maximum number of pairwise edge-disjoint triangles and $\tau(G)$ for the minimum number of edges meeting every triangle. Tuza conjectured that $\tau(G)\le2\nu(G)$ for every graph.

**Target 1 (unproved).** Suppose $V(G)$ has a partition $\lbrace z\rbrace ,A,S$ where $A$ induces a triangle-free graph and $S$ is independent. Then $\tau(G)\le2\nu(G)$.

The edges between the parts are arbitrary. Equivalently, deleting one vertex leaves a graph with an independent vertex set meeting every triangle. The latter graph has bipartite links at all vertices outside that set, which permits immediate iteration of the matching reduction in §2. The additional vertex can make those links nonbipartite and can create four-cliques.

Call the vertices of $A$ rows and those of $S$ colors. Call triangles avoiding $z$ vertical. Each vertical triangle uses two rows and one color. Every other triangle corresponds to an edge of the link at $z$, the graph induced by its neighbors.

The proof starts from the usual matching reduction at a row. In a smallest counterexample it gives a packing and a cover that costs just one edge too many. Hence the remaining graph must attain equality in Tuza's bound. Moreover, putting back any deleted row-color edge must increase the covering number. We seek to exclude this sensitivity at a row with a row neighbor. In a smallest example of sensitivity, two adjacent row deletions force all vertical triangles at certain rows to lie on stars. On these stars we can pack and cover vertical triangles at equal cost. The unused part of the link at $z$ supplies a saving except for the two-edge case in §6.

## 2. A first failure produces sensitivity

Suppose Target 1 fails. Choose a counterexample $G$ with the fewest vertices and fix its partition. Every graph of the stated form on fewer vertices satisfies the conjectured bound. This applies also after deleting arbitrary edges.

For each row $x$, write $A_x$ and $S_x$ for its neighbors in $A$ and $S$ respectively. Define $d_x=|A_x|$. Let $T_x$ be the bipartite graph of edges between $A_x$ and $S_x$. It is the link of $x$ after omitting $z$. A matching $M$ in $T_x$ gives $|M|$ edge-disjoint vertical triangles through $x$. A vertex cover $K$ of $T_x$ hits all vertical triangles through $x$ by taking the edges from $x$ to $K$. By König's theorem the maximum matching and minimum vertex cover sizes coincide.

**Lemma 2.** In $G$ each row is adjacent to $z$, has $d_x\ge2$, and $T_x$ has a matching saturating $A_x$.

**Proof.** If $xz$ is absent, choose a maximum matching $M$ and minimum vertex cover $K$ in $T_x$. Pass to $G-x-M$, deleting $x$ and the matching edges. A packing there extends by the triangles from $M$. A cover extends by the matching edges and the edges from $x$ to $K$, at cost $2|M|$. This contradicts minimality. Thus every row sees $z$.

If $M$ leaves a row neighbor $w$ unmatched, add $xwz$ to these triangles. Pass to $G-x-M-wz$. In addition to the preceding cover payments take $xz$ and $wz$. This again costs at most twice the packing gain. We conclude that $M$ saturates $A_x$.

If $d_x=0$, every triangle at $x$ contains $xz$. Delete $x$ if there is no such triangle. Otherwise pack one such triangle, pay $xz$ and its opposite edge, and delete $x$ and the opposite edge. Both options contradict minimality.

Suppose $d_x=1$, with row neighbor $y$. At least one vertical triangle $xys$ exists. If $x$ sees no color adjacent to $z$, pack $xys$, pay $xy,ys$ and pass to $G-x-ys$. If there is a choice of $xys$ and $xzt$ with $t\ne s$, pack both, pay $xy,xz,ys,zt$ and pass to $G-x-ys-zt$. Otherwise $xys$ is the only vertical triangle through $x$. Pack it, pay $ys,xz$ and pass to $G-x-ys$. Each choice contradicts minimality. $\square$

Call a graph $R$ **tight** if $\tau(R)=2\nu(R)$. A missing edge $vs$ with $v\in A$ and $s\in S$ is **sensitive** if $\tau(R+vs)>\tau(R)$. The increase then equals one.

**Lemma 3.** There is a tight graph of the stated form on fewer vertices than $G$, with all edges from $z$ to its rows and with a sensitive edge at a row having at least one row neighbor.

**Proof.** There must be a row since $S$ is independent and $G$ has a triangle. Choose any row $x$ of $G$ and a matching $M$ saturating $A_x$. Put $R=G-x-M$. The matching gives $d_x$ triangles to append to a packing in $R$. A cover of $R$ extends by paying for $M$, all edges from $x$ to $A_x$ and the edge $xz$. Thus

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2d_x+1
\le2\nu(R)+2d_x+1\le2\nu(G)+1.
$$

Every inequality is an equality. Restoring any edge $ys\in M$ must increase $\tau(R)$, since otherwise the extension could omit its payment. All triangles at $x$ are covered by the edges from $x$ to $A_x$ and $z$. Each $y$ still has a row neighbor by Lemma 2. $\square$

## 3. The smallest example of sensitivity

Among all graphs as in Lemma 3 choose $R$ with the fewest rows. Its colors, rows and special vertex are again denoted by $S,A,z$. Fix a sensitive edge $vs$ with $d_v\ge1$. Call a row $u$ deficient if $T_u$ has no matching saturating $A_u$.

**Lemma 4.** If $u$ is deficient, every row neighbor $y$ of $u$ lying with $u$ in a vertical triangle has $d_y=1$.

**Proof.** Choose a maximum matching $M$ of $T_u$ saturating $y$. This is possible because if $y$ is unmatched, its neighbor in $T_u$ must be matched and we can replace that one matching edge. Choose an unmatched row $w\in A_u$. At $w$ take a maximum matching $N$ of $T_w-u$. The sets $A_u\setminus\lbrace w\rbrace$ and $A_w\setminus\lbrace u\rbrace$ are disjoint, since $A$ induces a triangle-free graph. In particular, even if a color occurs in both matchings, their edges are distinct.

Pass to

$$
R'=R-\lbrace u,w\rbrace -M-N.
$$

Pack $uwz$, the triangles at $u$ from $M$ and those at $w$ from $N$. The triangles are pairwise edge-disjoint since neither matching uses the opposite center and the two sets of exterior row endpoints are disjoint. They use exactly $M\cup N$ outside the deleted rows. For the cover take the edges of both matchings, $uz,wz$, and the edges to minimum vertex covers of $T_u$ at $u$ and $T_w-u$ at $w$. These last two payments cover every vertical triangle through the deleted rows, including those using $uw$. The two edges to $z$ cover the rest through these rows. The total cost is $2(|M|+|N|+1)$.

Since $R$ is tight and $R'$ satisfies Tuza's bound, $R'$ is tight. Each member of $M\cup N$ is sensitive in $R'$, since a cover after restoring it could otherwise save its payment in $R$. All edges from $z$ to the surviving rows remain. In particular the edge of $M$ at $y$ is sensitive. By minimality of $R$, row $y$ has no row neighbors in $R'$. It was adjacent to $u$ and could not be adjacent to $w$. $\square$

**Lemma 5.** If $v$ is not deficient, all row neighbors of $v$ have row-degree one.

**Proof.** Let $M$ saturate $A_v$ and put $R'=R-v-M$. Exactly as in Lemma 3, a cover of $R'$ extends even to $R+vs$ for $2d_v+1$ additional edges. The new edge can occur only in triangles at $v$, all of which meet the edges from $v$ to $A_v$ and $z$. Since $\tau(R+vs)=2\nu(R)+1$, the same chain of equalities shows $R'$ is tight and every member of $M$ is sensitive there. The minimal number of rows in $R$ gives the conclusion. $\square$

## 4. Paying for the remaining triangles at the special vertex

Here we give the local calculation used twice below. Let $B$ be a component of the row graph $R[A]$. Every triangle touching $B$ has all its rows there. Put $S^+=S\cap N_R(z)$. Let $L$ be the graph on $B\cup S^+$ whose edges correspond to triangles through $z$ touching $B$. Its edges are all row edges in $B$ and all edges from $B$ to $S^+$.

Suppose there are a packing $P$ of $p$ vertical triangles in this component and a set $K$ of $p$ edges incident with rows in $B$ meeting all its vertical triangles. Each packed triangle contains exactly one member of $K$, by disjointness and equality of the counts. Delete from $L$ all edges of triangles in $P$, leaving $L'$. Then $L'$ is triangle-free. Indeed any triangle of $L$ is vertical and meets $K$, all of whose edges are deleted if present in $L$.

Choose a maximal matching $D$ in $L'$. Pack $P$ and all triangles through $z$ given by $D$. For a cover take the following edges.

* Take $K$.
* For each triangle in $P$, the two edges outside $K$ share one vertex $a$. Take $za$ if present. This covers all remaining triangles at $z$ corresponding to deleted edges of $L$.
* Take the edges from $z$ to all endpoints of $D$. Maximality ensures these meet the triangles corresponding to every edge of $L'$.

The total is at most $2p+2|D|$. Remove $B$ and the edges from $z$ to color endpoints of $D$. These are the only edges used by the packing outside $B$, and the cover includes them. Thus any saving in this count contradicts tightness of $R$, by applying Tuza's bound to the smaller graph.

**Lemma 6.** Under this calculation no maximum matching of $L'$ uses a row edge.

**Proof.** If a maximum matching $D$ contains a row edge $ab$, at least one of $a,b$ has no unmatched neighbor in $L'$. Indeed if they both have such neighbors, these are distinct since $L'$ is triangle-free. We could replace $ab$ by two matching edges, contradicting maximal size. Omit from the last payment the edge from $z$ to the endpoint without an unmatched neighbor. All edges of $L'$ are still covered at $z$, since each neighbor of that endpoint belongs to $D$. The omitted payment is internal to $B$ at its row endpoint. This saves one and contradicts tightness. $\square$

The lemma does not assert that $L'$ has no row edges. A path of length three with two colors as endpoints illustrates the distinction. Its middle edge lies in no maximum matching.

## 5. The saturated case

**Lemma 7.** The row $v$ of the sensitive edge $vs$ must be deficient.

**Proof.** Otherwise Lemma 5 makes the component of $v$ a star with leaves $A_v$. Apply §4 with $P$ given by a matching saturating $A_v$ and $K$ the $d_v$ row edges of this star. Write $c_y$ for the color assigned to leaf $y$. The corresponding second payment is $zc_y$. Each assigned color is in $S^+$, since otherwise this payment is already saved. No assigned color $c_y$ can occur at a second leaf $w$, since then $wc_y$ in $L'$ can be included in a maximal matching and the payment $zc_y$ is duplicated.

If $s$ is not in $S^+$, our cover already hits every new triangle in $R+vs$ by the edges of $K$. Assume $s\in S^+$. If any edge of $L'$ touches $v$, choose a maximal matching containing it. The edge $zv$ is then paid, so the resulting cover still works in $R+vs$. This contradicts sensitivity. If an edge of $L'$ touches a leaf $y$, choose a maximal matching containing that edge. Then $zy$ is paid and we may substitute $zv$ for $zc_y$ in the second payment. Indeed $v c_y$ and $y c_y$ in $L$ are now covered at $z$ by $zv$ and $zy$. This substitution does not affect any exterior edge needed by the packing, since a duplicated payment would already contradict tightness. Again the cover works in $R+vs$.

Thus $L'$ has no edges. The only common color of $v,y$ is $c_y$, since a common inactive color could be substituted for $c_y$ in the matching, saving its second payment. Also $y$ misses $s$, since $s$ is active and different from $c_y$. Pay $zv$ and all edges $yc_y$. This covers every triangle touching the star even in $R+vs$. The cost is $1+d_v\le2d_v$, and no packing edge outside the star is needed. This contradicts sensitivity. $\square$

## 6. The two-edge obstruction

**Proposition 8.** Failure of Target 1 implies the existence of a graph $Q$ on fewer rows than $R$ with all edges from $z$ to the rows and with two distinct colors $c,d$ missing $z$. For $F=Q+zc+zd$ we have

$$
\tau(Q)=2\nu(Q),\qquad
\tau(F)=2\nu(F)=2\nu(Q)+2.
$$

Both $Q+zc$ and $Q+zd$ have packing number $\nu(Q)+1$ and covering number $2\nu(Q)+1$.

**Proof.** Let $B$ be the row component of $v$. By Lemma 7 it contains a deficient row. An edge between rows with no common color makes both endpoints deficient. By Lemma 4, any other edge at a deficient row leads to a leaf, which is itself not deficient. Following paths from $v$, we see that the deficient rows of $B$ are joined only by edges with no common color, and all other rows of $B$ are leaves of those deficient rows.

For each deficient row $u$ in $B$, take a maximum matching of $T_u$ and a minimum vertex cover of $T_u$. The vertical triangles of these matchings form a packing $P$. Indeed every such triangle has one deficient center and one leaf, and no leaf is shared by two centers. The edges from each center to its chosen vertex cover give $K$ with $|K|=|P|$ meeting every vertical triangle of the component. Apply §4. Since $v$ is deficient, there is an unused row edge $ab$ in $L'$.

Take a maximum matching $D$ of $L'$. By Lemma 6 it uses no row edge. Both $a,b$ are matched, since if one were unmatched the edge $ab$ could be added or substituted for a single edge to give a matching at least as large using a row edge. Write $ac,bd$ for the matching edges, with $c,d$ distinct colors.

Form $Q$ by deleting $B$ and all edges from $z$ to color endpoints of $D$. Put $h=|P|+|D|$. The calculation in §4 and tightness of $R$ imply $\tau(Q)=2\nu(Q)$ and $\nu(R)=\nu(Q)+h$. Moreover we must have $\tau(F)=\tau(Q)+2$. To see this, neither $c$ nor $d$ has an unmatched neighbor in $L'$. If $c$ had such a neighbor $y$, then replacing $ac,bd$ by $yc,ab$ contradicts Lemma 6. The same argument works at $d$. Every edge of $L'$ incident with either color is therefore covered at $z$ by a payment at its row endpoint. There are no duplicate payments, so $zc$ and $zd$ are absent from the second payment as well. A cover of $F$ can thus replace the cover of $Q$ and both payments $zc,zd$ in the extension. Any saving contradicts tightness.

Replace $ac,bd$ in the matching by $ab$. We can now append $h-1$ triangles to any packing of $F$, so $\nu(F)\le\nu(Q)+1$. Equality follows from Tuza's inequality for the smaller graph $F$. The intermediate graphs have the asserted covering numbers since each edge addition raises the covering number by at most one. Their packing numbers follow from the same inequality and monotonicity. $\square$

**Remaining question.** Can two colors have the simultaneous property of Proposition 8? A proposed argument that every row edge lies in a maximum matching of $L'$ was invalid. The two-color property captures the obstruction left by correcting this step. In particular, an isolated row adjacent to $z$ and a color does not settle the problem. Adding the edge between $z$ and that color can increase the cover by one, yet the proposition requires simultaneous tight equalities for two distinct colors.
