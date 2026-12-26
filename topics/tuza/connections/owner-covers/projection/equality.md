# Strictness in the sealed-square packing bound

26 December 2026 UTC. This supplement uses the notation and hypotheses of [Theorem 1](obstruction.md). No formal verification. [Independent review](obstruction-review.md).

**Theorem 4.** If $b>0$ then $22p<15b$.

Suppose equality holds. The last inequality of Theorem 1 forces $h=0$, so $z=0$ as well. Every inequality in Lemma 3 must be an equality. In particular $d(v)\le2$ throughout $U$.

## 1. No candidates

The greedy procedure of Lemma 3 works in every order respecting its priority rule. Under equality every selection must remove weight exactly sixteen. A candidate recording no component, or recording just one with its own weight one, could be processed first, which gives a strict saving. Hence neither occurs. Each candidate recording one component must have weight two and seven incompatible neighbors, all of weight two. In particular they too record a single component. These candidates in each target class must form disjoint cliques of size eight. Indeed after one selection, any surviving vertex among them adjacent to a removed vertex would have too few remaining neighbors and could be selected next.

Such a clique is impossible. Each candidate has at most two incompatible neighbors outside its own recorded component, so every component represented in it would need at least six representatives. No one component has eight. Thus all remaining candidates record two components, but each such selection removes weight at most twelve. There are no candidates.

It follows that $g=0$ and $d(v)=2$ throughout $U$. Every unavailable link of $D[U]$ now comes from a square with no exceptional resource, and every such square contributes two links. The unavailable links form a union of cycles. In the three-coloring of Lemma 2 all three classes have size $x=u/3$, since none can exceed $x$.

## 2. Every cycle has length three

For every $v\in U$, the two neighbors along its cycle must display both colors different from that of $v$. Otherwise add $v$ to the entire missing class. Only one remaining link at $v$ could conflict, and any such link is available. Keep both exceptional owners at that square and omit its face, as in Lemma 3. This gives $b+1$ triangles. So the colors repeat with period three along the cycle.

Consider a cycle of length at least six. Choose a vertex $s$ and a cycle neighbor $v$ such that $s$ has no available link to the color of $v$. This is possible since $s$ has at most one available link and its cycle neighbors have different colors. Take the color class of $v$, remove $v$, and add both its cycle neighbors. There is no unavailable conflict because the added vertices are nonconsecutive and their other cycle neighbors differ in color from $v$. At most one available link conflicts, even counting a possible one between the two new vertices. As before this can be absorbed, contradicting maximal cardinality. Thus each cycle is a triangle. Call these triangles groups.

## 3. A triangle crossing three squares

Since $22p=15b$ and $g=h=0$, substitution gives $c=b/22>0$. Take an exceptional component with owners $X,Y,Z,W$. The sides of $X$ toward $Y,Z$ meet at a vertex $s$. Define $y$ in $Y$ and $t$ in $Z$ similarly, using the same three owners. As in the geometric observation of Lemma 3, $T=syt$ consists of a side in each of the three squares joining these owners, using the resource complementary to the exceptional one in each. In particular $T$ is exterior. Since $z=0$, none of these resources is exceptional. No member of $U$ can use two of them, since two of its three edges already occur in squares with no exceptional resource. Hence $T$ does not belong to $P$.

We claim that $T$ shares a resource with at most one owner of each group. In each group the three owners are vertex-disjoint. Also, the two resources of any one square with no exceptional resource represent both possible opposite pairs there. An owner sharing a resource with $T$ must do so on its only remaining edge, so two owners of the same group sharing with $T$ must use different resources.

Suppose two such owners are $A,B$, with their contacts on $sy,st$ respectively. Denote the corresponding squares by $Q,R$, and the square giving $AB$ in $D$ by $N$. It has no exceptional resource. In $A$ the side in $Q$ and the side in $N$ have a common vertex $a$, and likewise take $d$ common to $R,N$ in $B$. Neither vertex is $s$, as $Q,R$ already meet at $s$ and each meets $N$ at just one vertex. Thus $s$ is outside $N$.

In $Q$, the two endpoints of the side of $X$ are $s,x$, say. The endpoint of $Y$ joined to $s$ by a side is $y$. If $A$ uses $sy$ itself, then $a=y$. If it uses the opposite side, then $a=x$. In fact the other possible vertex is opposite $s$ on a sealed diagonal in $Q$, but $d$ is outside $Q$ and is adjacent to both $a$ and $s$. The corresponding choices for $d$ are $t$ and $x'$, where $sx'$ is the side of $X$ in $R$.

If both owners use the physical edges of $T$ they share $s$, impossible.

Suppose $A$ uses $sy$ itself and $B$ uses the opposite side to $st$. Then $sy$ is a side of $A$ in $Q$, and $st$ is opposite the side of $B$ in $R$. The squares $N,R$ intersect at a vertex in $B$, disjoint from $st$. Hence $s,t$ are outside $N$. In the side $sy$ of $A$, the endpoint $s$ is therefore the outside tip of $A$ relative to $N$. But $s$ is adjacent in $R$ to the vertex of $B$ in $N\cap R$. That vertex is opposite an endpoint of the side of $A$ in $N$, giving an exterior triangle on a sealed diagonal of $N$. The other mixed choice is symmetric.

If both contacts use opposite sides, then $x,x'$ both belong to $N$. But $xx'$ is the third edge of $X$, already in the square joining $X,W$. This would put one edge in two different squares. This proves the claim.

## 4. A simultaneous addition

Discard from each group the owners sharing a resource with $T$. At least two owners remain per group. For each such owner consider its exit, the physical edge outside its two cycle squares, identified with its resource if it is a square side. Each exit has at most two possible users. The exits in any one group are distinct since a common exit would give a second link between the corresponding owners. Hence every set of groups has at least as many exits available as its size. By Hall's theorem one can choose one remaining owner per group with distinct exits.

These owners have no conflicting resources. Take also $T$ and one owner of each exceptional component. Their resources too are disjoint from the others and from one another. We can append all $p$ square faces. The result has $1+u/3+c+p=b+1$ triangles, the final contradiction. $\square$
