# Simultaneous recoloring and the conflict graph

26 December 2026 UTC. Reviewed partial result on [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). [Independent agent-assisted review](review.md) passed. No formal verification or priority claim.

## 1. Scope and source

Let $G$ be finite and simple, and suppose an independent set $S$ meets every triangle. Write $H=G-S$ and $L_x=N_G(x)\cap S$ for $x\in V(H)$. Write $\tau$ for the fewest graph edges meeting every triangle and $\nu$ for the largest number of edge-disjoint triangles.

We use the language and fan method of Vamshi Jandhyala, [*Tuza's conjecture for graphs with an independent set meeting every triangle*, 2612.03499v1, §§2–3, pp. 4–7](https://hexagonmath.org/pdf/2612.03499v1#page=4). His Theorem 1.1 covers, among other graphs, every instance with $|L_x|\le4$. The [discussion on p. 16](https://hexagonmath.org/pdf/2612.03499v1#page=16) identifies the difficulty of extending the gain argument to a fifth color. A degree-three conflict vertex becomes possible. Even with two conflicts an extra color may now be reached through a longer fan.

We give two sufficient conditions. The first releases colors reached in just one step and tests their total cost across all layers. It has no list size restriction. The second applies to lists of size at most five under an explicit condition on the edges with a common missing color. It uses the full fans and sometimes buys a missing spoke, which is outside the choice of covers in Jandhyala's gain question. The [second part](five.md) removes the extra path condition. Neither result resolves that question or Tuza's conjecture.

## 2. The coloring problem

The graph $H$ is triangle-free. Every triangle corresponds to an edge $xy$ of $H$ together with a common color $i\in L_x\cap L_y$, and uses the two spokes $xi,yi$. Thus triangle packings are exactly partial proper edge colorings of $H$ from these lists. Each edge may be colored at most once, and no two edges at a vertex may have the same color.

Take a coloring of maximum size $\nu$. Write $j(xy)$ for the assigned color of a colored edge, and $U_x$ for the colors of $L_x$ not used at $x$. Let

$$
D=\lbrace xy\in E(H):U_x\cap U_y\ne\emptyset\rbrace ,
\qquad d_x=\deg_D(x).
$$

Every edge of $D$ is colored, by maximality. Maximize $|D|$ among maximum colorings. For the second theorem, break remaining ties by maximizing $\sum_x d_x^2$.

For any sets $W_x\subseteq L_x$ leave out the spokes from $x$ to $W_x$ and buy every other spoke. Also buy every edge $xy$ with $W_x\cap W_y\ne\emptyset$. Each triangle is hit. In particular, putting $W_x=U_x$ gives cost $2\nu+|D|$. This is [Jandhyala's equation (1)](https://hexagonmath.org/pdf/2612.03499v1#page=4).

## 3. Releasing one layer at a time

For each color $i\in S$ let $D_i$ be the matching of edges of $D$ colored $i$. Write $X_i$ for its endpoints. Define $q_i$ to count edges $xy$ outside $D$ whose two ends each belong either to $X_i$ or to the set of vertices missing $i$, with at least one end in $X_i$.

**Theorem 1.** For arbitrary lists,

$$
\tau\le 2\nu-|D|+\sum_i q_i
\le 2\nu-|D|+\sum_x d_x(d_x-1).
$$

In particular $\tau\le2\nu$ whenever $\sum_x d_x(d_x-1)\le |D|$. This includes disjoint unions of single edges and two-edge paths in $D$.

**Proof.** Simultaneously release the two spokes in the selected triangle of every edge of $D$. This means adding $i$ to $W_x$ at all vertices of $X_i$, starting from $U_x$. The release saves $2|D|$ purchases. Every new edge possibly requiring payment is counted by some $q_i$.

To bound $q_i$, temporarily recolor every edge of $D_i$ with a common missing color of its ends. These changes are compatible because $D_i$ is a matching. All its own edges stay in $D$, now with $i$ missing at both ends. Every edge counted by $q_i$ enters $D$, since a vertex missing $i$ originally is outside $X_i$. Maximality of $|D|$ forces at least $q_i$ losses from the original $D$. A loss must be incident with $X_i$ and lie outside $D_i$, so

$$
q_i\le\sum_{x\in X_i}(d_x-1).
$$

A vertex occurs in exactly $d_x$ of the sets $X_i$. Summing proves the bound.

## 4. A criterion at five colors

**Theorem 2.** Suppose $|L_x|\le5$ at every vertex. Use the maximum coloring with both tie-breaks in §2. If no component of $D$ is a four-vertex path with $B$-degree two at both internal vertices, then $\tau\le2\nu$.

The graph $B$ below records conflicts between fans. In particular the theorem applies when $D$ has no four-vertex path component. There is no restriction on the size or number of other components. A numerical criterion in §7 allows some exceptional paths as well.

We recall the closure in [Jandhyala, Lemmas 3.1–3.4](https://hexagonmath.org/pdf/2612.03499v1#page=5). At each $x$ start with $R_x=U_x$. Whenever a colored edge $xy$ has $R_x\cap U_y\ne\emptyset$, put $j(xy)$ into $R_x$. Continue until stable and write $A_x=R_x\setminus U_x$. The missing sets remain fixed during this computation.

Each color in $A_x$ can be made missing by a fan at $x$. Tracing its first insertion back to a missing color gives distinct colors $a_0,\ldots,a_m$, with $a_0\in U_x$, and distinct edges $xx_i$ colored $a_i$ such that $a_{i-1}\in U_{x_i}$ for $1\le i\le m$. Recoloring those edges in order with their predecessor colors leaves $a_m$ missing. If $xy$ is uncolored, then $R_x\cap R_y=\emptyset$. Otherwise the two fans exposing a common color would be disjoint, since $xy$ is uncolored and $H$ is triangle-free. They would permit adding $xy$. Every edge of $D$ at $x$ gives a distinct color in $A_x$, and $A_x=\emptyset$ when $d_x=0$.

Let $B$ be Jandhyala's conflict graph on the vertices with $d_x>0$. Its edges are the edges $xy$ with $R_x\cap R_y\ne\emptyset$ and $j(xy)\notin R_x\cup R_y$. Such an edge is colored, and every color of the intersection belongs to $A_x\cap A_y$. Indeed a color missing originally at either end would have inserted $j(xy)$ at the other. For $b_x=\deg_B(x)$ we obtain

$$
d_x\le |A_x|,
\qquad |A_x|+b_x\le |L_x|-|U_x|\le4
\quad(d_x>0).
$$

Thus $B$ is triangle-free of maximum degree three.

## 5. Separating isolated edges from small stars

An isolated edge of $D$ is a component of two vertices. A small star is a component of three vertices with two edges. A vertex on either of these components means any vertex of the component, including its center.

**Lemma 3.** No edge of $B$ joins a vertex on an isolated edge of $D$ to a vertex on another isolated edge or on a small star.

**Proof.** At an endpoint $y$ of an isolated edge $yz$, the only color of $A_y$ is $j(yz)$. If a second color were inserted, its first insertion would use $j(yz)$ at a new neighbor missing this color. Recoloring $yz$ with a common missing color keeps $yz$ in $D$, adds the edge to the new neighbor, and loses nothing. This is impossible.

Suppose $xy\in E(B)$ with $y$ such an endpoint and $x$ in the other component. The common reachable color is $i=j(yz)$. Choose a fan at $x$ ending in $i$. Choose it so that only its first edge belongs to the original $D$. Indeed the first edge must belong to $D$ and a fan can be truncated to start at its last edge of $D$, using any original common missing color there. All fan neighbors of $x$ differ from $y$, since $j(xy)\notin R_x$. None is $z$ because $H$ has no triangle.

We first show that immediately before the last fan step the coloring still maximizes both tie-breaks. If the fan has length one this holds already. Otherwise the component of $x$ must be a small star by the isolated-edge argument. Perform each fan step up to but excluding the last. At each step the recolored edge is in the current $D$, with the other edge of the small star the only possible loss. The recolored edge stays in $D$ since its previous color is now missing at both ends. Moreover the next fan edge enters $D$. Its color has not yet changed, and the next outer vertex is untouched and misses the newly released color at $x$.

For precision, the next fan edge was outside the original $D$ and is still outside the current $D$ before the step. This follows inductively since each earlier step changed $D$ only by inserting its immediately following edge and losing one old edge. Maximality of $|D|$ forces the loss and excludes any further gain. The new vertex joined to $x$ by the next fan edge must now have had degree zero immediately before this step. To see this, the edge lost removed a leaf of the old star, and the surviving edge together with the new one has center $x$. If $x$ was formerly a leaf, the old center moves from degree two to one while $x$ moves from one to two, canceling in the square sum. Thus the net increase in the square sum is twice the former degree of the new neighbor. It is distinct from the disappearing leaf. At the first step a coincidence would repeat a star edge or form a triangle, and at subsequent steps the fan neighbors are distinct. Maximality of the square sum forces that former degree to be zero. Thus the new two-edge component is again a small star, and both maxima persist. The component $yz$ remains unchanged.

Now perform the last step together with recoloring $yz$ to any common missing color. These operations are on disjoint vertex pairs and free $i$ at both $x$ and $y$. The edge $xy$ enters $D$, while both recolored edges remain. If $x$ is on an isolated edge, there is no possible loss. If it is on a small star, the only possible loss is its other edge. In the equality case the square sum increases by two. The changes at $x$ and its old center cancel if they differ, one old leaf disappears, and $y$ moves from degree one to two. Both cases contradict the choice of coloring. This proves the lemma.

## 6. Choosing which centers pay a missing spoke

Call a vertex with $d_x=1$ light. Let $L$ be the light vertices and $L_0$ the vertices on isolated edges of $D$. Put $l_0=|L_0|$.

Let $P_0$ be the centers of small stars with a single missing color. Write $s=|P_0|$. Use the following additional freedom. Take any set $P_1$ independent in $D$ consisting of vertices with $d_x=b_x=2$ outside the small stars. Write $k=|P_1|$. Each such vertex also has just one missing color by the list-size bound.

Set $P=P_0\cup P_1$, and let $Q$ be all vertices with $d_x\ge2$ outside $P$. Put

$$
c=\sum_{x\in Q}d_x,\qquad
\beta=\sum_{x\in Q} b_x,\qquad
p=|E(D[Q])|,\qquad e=|E(B[Q])|.
$$

Write $r$ for the number of edges of $D$ between $P$ and $Q$. There are no edges of $D$ inside $P$.

Let $Z$ consist of the vertices of $P\cup L$ with a neighbor in $Q$ in the graph $B$. Choose an independent set $I$ of $B$ in $(P\cup L)\setminus Z$. Activate the vertices $T=Q\cup I$ by setting $W_x=R_x$ there. At **inactive** vertices in $P$, buy the one originally missing spoke as well, setting $W_x=\emptyset$. Elsewhere use $W_x=U_x$.

**Lemma 4.** This choice costs at most

$$
2\nu+s+k+l_0/2+e-p-r-|I|.
$$

**Proof.** Starting from $2\nu$ used spokes, activation saves $\sum_{x\in T}|A_x|$ spokes and the inactive vertices of $P$ cost $s+k-|I\cap P|$.

For an edge outside $D$ needing payment, a common color between a released set and an original missing set forces $j(xy)$ into $A$ at the releasing end. If both vertices are activated, a common color forces either such an assignment at an activated end or an edge of $B[T]$. This accounts for every required edge outside $D$. At most $\sum_{x\in T}(|A_x|-d_x)$ distinct edges can be assigned, by properness at each end. Also $B[T]=B[Q]$.

Of the edges of $D$, those at inactive vertices in $P$ need no payment, since all spokes were bought there. Thus at most

$$
l_0/2+2|I\cap P|+c-p-r
$$

edges of $D$ need payment. To see the subtraction, an edge inside $Q$ occurs twice in $c$. An edge from $Q$ to $P$ occurs once in $c$ but is either unnecessary or already counted at its activated end in $P$. Adding these bounds gives the claim. Each activated vertex of $P$ contributes twice to the sum of activated $D$-degrees and each activated light vertex once.

## 7. Finding an independent set

**Proposition 5.** The desired bound follows if the choice of $P_1$ satisfies

$$
2\beta+k\le c+2p+2r.
$$

We have $|L|=l_0+2s+2k+c-2p-2r$ and $|Z|\le\beta-2e$. A triangle-free graph of maximum degree three is three-colorable by [Brooks's theorem](https://doi.org/10.1017/S030500410002168X), coloring components of maximum degree at most two directly. Taking a largest color class after deleting $Z$ gives an independent set of size at least

$$
s+k+(l_0+c-2p-2r-\beta+2e)/3.
$$

This reaches $s+k+l_0/2+e-p-r$ whenever $l_0\le2(c-\beta+p+r-e)$.

For larger $l_0$, take every vertex of $L_0\setminus Z$. By Lemma 3 these are independent and have no neighbor in a small star. The $s$ stars with centers in $P_0$ have $3s$ vertices before the deletion of $Z$, so their remaining vertices contribute at least $s-|Z|/3$ by three-coloring. Counting the losses from $Z$ only once, the combined size is at least

$$
l_0+s-|Z|\ge l_0+s-\beta+2e.
$$

This reaches $s+k+l_0/2+e-p-r$ whenever $l_0\ge2(k+\beta-e-p-r)$. The two ranges overlap by the proposed numerical hypothesis. Lemma 4 completes the proof.

## 8. The remaining path obstruction

Let $C$ consist of the vertices outside the small stars with $d_x=b_x=2$, and let $Q_0$ be the vertices with $d_x\ge2$ outside $C\cup P_0$. Each member of $Q_0$ has $d_x\ge2b_x$. For $d_x\ge3$ this follows from $b_x\le1$. A degree-two vertex in $Q_0$ either has $b_x\le1$ by definition of $C$, or is a small-star center with at least two missing colors, which also forces $b_x\le1$.

The graph $D[C]$ consists of paths, isolated vertices and cycles. Take a maximum independent set $P_1$ in this graph. Let $m$ count edges of $D$ with both endpoints in $C\cup Q_0$. Rewriting the difference between the two sides of Proposition 5 gives

$$
c+2p+2r-2\beta-k
=\sum_{x\in Q_0}(d_x-2b_x)-2|C|+2m+|P_1|.
$$

Indeed $p+r=m$ and each vertex of $C$ contributes $-2$ to $c-2\beta$ before moving $P_1$ out of $Q$.

Edges internal to $Q_0$ are harmless. A cycle component of $D[C]$ contributes a positive amount through its independent set. A path component on $j$ vertices, counting an isolated vertex as a path, contributes at least

$$
-2+\lceil j/2\rceil + 2a,
$$

where $a$ counts the edges of $D$ from the path to $Q_0$. This is nonnegative if $a>0$ or $j\ge3$. The case $j=1$, $a=0$ would put the vertex at the center of a small star, contrary to membership in $C$. Finally $j=2$, $a=0$ is exactly a four-vertex component of $D$ that is a path with $B$-degree two at each of its internal vertices. Each such component costs just one in this last calculation. Theorem 2 follows by Proposition 5.

In particular the path obstruction is necessary for this approach to leave a gap. Its presence alone does not force the inequality to fail or even prevent Proposition 5 from applying.
