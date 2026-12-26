# Competing preferred spokes with unequal tips have degree one

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](single-review.md). No Lean or Rocq verification.

Use [the four-clique exchange](three.md), including its notation, its setup and both orientations of the demands at $X$. The [directed extension](oriented.md) treats one orientation in arbitrary units.

**Theorem.** Assume all units are four-cliques. Let two uniform owners have different preferred spokes on the same packed face and different tips. Each owner has exactly one pair demand.

In particular every uniform owner using one of three competing preferred spokes at a single face has degree one. For any one of those owners, one of the other spokes does not even contain its tip.

The idea is to vary the two pages assigned to the second pair demand. A first switch leaves only two shared opposite edges available to prevent an increase of the packing. If both are needed, one of them prevents interference with a second switch. This second switch then gives a larger packing.

## 1. Choices of pages and possible obstructions

Use $X=sax$ of tip $t$ and $T=rby$ of tip $u$ with $t\ne u$. Fix the demand $rbe$ at $T$ with partner $Z=reg$ of tip $k$. A demand at $X$ is $ijd$ with $\lbrace i,j \rbrace=\lbrace s,a \rbrace$, partner $Y=idf$ of tip $v$, and connector $jd$. Keep the unit names $U,V,W$ from [the exchange](three.md#1-the-exchange). As there, adjacency means adjacency in $R$.

We will change the following packed edges if necessary. The unit names now indicate the exact choice of terminal. An absent packing unit simply means the edge is unused.

| Unit | Edge | Role |
| --- | --- | --- |
| $A_\alpha$ | $\alpha t$ | page at $X$, with $\alpha=i$ or $j$ |
| $N_\gamma$ | $\gamma u$ | page at $T$, with $\gamma=r$ or $b$ |
| $E$ | $be$ | connector at $T$ |
| $B_\beta$ | $\beta k$ | page at $Z$, with $\beta=r$ or $e$ |
| $C$ | $jd$ | connector at $X$ |
| $D$ | $iv$ | initial page at $Y$ |
| $P$ | $dv$ | alternative page at $Y$ |

Use only one of $D,P$. The six proposed triangles are

$$
rbe,\quad \gamma yu,\quad \beta gk,\quad \alpha xt,\quad ijd,\quad \delta fv,
$$

where $\delta=i$ for $D$ and $\delta=d$ for $P$. We specify the pages and justify compatibility before inserting these triangles. The only potential extra coincidence of vertices outside the two owner pairs is $d=e$. Even in that case all the edges in these triangles are distinct, since $s,a,r,b$ are different and the private pairs $f,v$ and $g,k$ are disjoint outside $U$.

For a packed edge in a four-clique the opposite edge is mandatory when freeing it. Call two packed requests **opposed** if their distinct units have the same mandatory edge. The two private pairs then have no residual adjacency between them. A unit can also avoid any single edge incident with its requested edge by omitting their common endpoint.

Some additional separations will be used.

1. Neither $u$ nor $x$ is adjacent to either $i,j$. Indeed $x$ is their owner vertex. For $u\ne x$ use uniqueness on $ix,jx$ with $u$ adjacent to $x$. Also $du$ and $dx$ are absent. The edge $dx$ would give a pair demand at $X$ using $ix$, contrary to uniformity. If $u\ne x$ then $u=\ell$ in the notation of [the exchange](three.md#1-the-exchange), and $du$ would give a second common neighbor on $df$.
2. The permission to use $\gamma=b$ does not cause an interaction of $N_b$ with $W$. Only $U$ through $u$ outside $W$ can share an edge with $W$. As with $N_r$, any interaction with $V$ must be at $u=\ell$, and $V$ avoids it. The units $N_\gamma,A_\alpha$ have no common edge because $tu$ is packed in $U$. The units $N_b$ and $B_r$ are separated by $T$. Any edge shared by $N_b$ and $E$ must be incident with $b$, and $N_b$ can omit $b$. The edge $bk$ is absent, as are $eu,ku$.
3. A unit through $dv$ misses both roots $i,j$ by $id$ in $Y$ and absence of $jv$ by uniqueness on $ij$. It misses $t,u$ by nonadjacency to $d$. It cannot share an edge with $W$ since it misses $p,n$ as in [the exchange](three.md#3-what-can-block-the-variable-changes). It is separated from $V$ by $Y$. It can share an edge with $C$ only through $d$, and $C$ can omit $d$. The two units are distinct since $C$ misses $v$.
4. We will use the usual changes in $V,W$, freeing $fv,gk$. These units meet only at $p$. An interaction at $V$ with $N_\gamma$ is handled in $V$, an interaction at $W$ with $A_\alpha$ in $W$. The other conclusions about $V,W$ in [the four-clique exchange](three.md#3-what-can-block-the-variable-changes) still apply, since $B_e$ like $B_r$ contains $k$, which is nonadjacent to $\ell$, and misses $p$.

## 2. Two potential blockers at T

For each demand at $X$, start with $D$ and $B_r$. Choose $\alpha$ as in [the exchange](three.md#2-three-fixed-sources). Omit $\alpha$ at $A_\alpha$, $e$ at $E$, $k$ at $B_r$ and $\gamma$ at $N_\gamma$. All these changes are mutually compatible as in the different-tip calculation there and observation 2 above. The units $C,D$ are separate, with roots $j,i$. They miss $r,b$ because no root is adjacent to either one. They also miss $u$ by observation 1.

The only edges of the sources $E,B_r,N_\gamma$ available for a conflict with either request unit are their mandatory edges. For $E,B_r,N_\gamma$, the vertices $b,r,u$, respectively, belong to the prescribed edge and to each nonmandatory edge of the replacement triangle. In particular $N_\gamma$ omits $\gamma$ and keeps $u$. Both request units miss these three vertices. This also covers an unused prescribed edge. The sources are outside both roots, so have no direct conflict. If a mandatory edge hits a request unit but is not its own mandatory edge, it can be avoided by omitting the nonroot request endpoint. There can be only one incident conflict to avoid this way since any such edge misses the root.

The request at $D$ cannot be opposed to either $N_\gamma$. If $u=x$ use separation by $X$. Otherwise $u=\ell$ is adjacent to $v$. The request at $C$ can be opposed to at most one of $N_r,N_b$ as their mandatory edges differ by separation in $T$. Choose $\gamma$ avoiding that possibility. We conclude that **for each demand at $X$, one of its requests at $C,D$ is opposed to $E$ or $B_r$**. Otherwise the exchange increases the packing.

Each source can oppose only one request from all demands at $X$ together, by the distinct requests and the count in [the exchange](three.md#4-count-the-failures). Hence there are at most two demands. Suppose there are two. Fix the demand for which $B_r$ is the blocker. Both $E,B_r$ are present, and $E$ opposes a request of the **other** demand. Let $K_0$ be that request unit, with root $w_0\in\lbrace i,j \rbrace$. Denote the mandatory edge of $E$ by $F$.

## 3. Consequences of the extra contact at E

The only unit through either root that can share an edge with $E$ and pack a request of the current demand is $K_0$ itself. Indeed all shared edges of $E$ meet at its fourth vertex. For the opposite root this would force that vertex to be $t$, outside $E$. At $w_0$ use the outside vertex observation. The same argument shows neither $A_i$ nor $A_j$ can share an edge with $E$, since they contain $t$ whereas $K_0$ does not.

For the current $C,D$, a contact with $E$ can thus only require omission of the nonroot endpoint to avoid $F$. The one opposed to $B_r$ cannot meet $E$ in an edge at all, since $E,B_r$ are disjoint by $Z$ and $bk$ absent, whereas two unused edges in one four-clique intersect.

Here are some facts about the alternative $P$, whenever $v$ lies outside $E$.

* If $d$ is outside $E$, no unit through $dv$ can contain $F$. If it shared $F$ with $K_0$, then $w_0$ adjacent to $d$ or $v$ would contradict private-parts separation. It cannot equal $K_0$ since it misses both roots, or $E$ since $v$ is outside $E$. Thus any shared edge with $E$ can be avoided in $E$ by choosing which of $b,e$ to omit. The edge $dv$ itself cannot be consumed by $E$. Nor can a unit through $dv$ contain $be$ since $be$ is packed in $E$.
* Choose $\alpha$ so that $A_\alpha$ does not share an edge with $P$, by the outside vertex observation at $t$. No unit through $\alpha t$ contains $dv$ since $dt$ is absent. This choice is compatible with $E$ by the first paragraph of this section.
* If $u=x$, neither $N_\gamma$ can conflict with $C$, by separation in $X$. Take $\gamma$ so that $N_\gamma$ shares no edge with $P$, by the same observation at $u$. Otherwise $u=\ell$ and $v$ is adjacent to $u$. Choose $\gamma$ so that $N_\gamma$ does not oppose $C$. The unit $N_\gamma$ cannot share any other edge with $C$ since both endpoints $j,d$ miss $u$ or $\gamma$ as follows. The root $j$ is outside $N_\gamma$, and $d$ is outside it by absence of $du$. A shared edge with $P$ must be incident with $v$ since $u$ is outside $P$ and adjacent to $v$. Omit $v$ in $P$ to avoid this edge if needed. No unit through $dv$ contains $\gamma u$ or conversely, by absence of $du$.
* If $d\in E$ and a unit through $dv$ contains $F$, there is only one additional possibility. Namely $d\in F$ (if $d=e$, $P$ would share three vertices with $E$). In this case $w_0=j$ by absence of $id$, so $K_0$ contains $jd$. Any packing unit $C$ would have to be $K_0$, which already meets $E$ in an edge and cannot also share an edge with the disjoint $N_r$. Thus we can take $\gamma=r$ if $u=\ell$ and $vr$ is absent. Then $P,N_r$ cannot share an edge, by the preceding paragraph. When $u=x$ choose $\gamma$ as before. We may omit $d$ in $P$ to avoid $F$. We shall use this case only when $B_r$ opposes $D$, so $vr$ is indeed absent. If $d\in E$ and $P$ does not contain $F$, the original argument avoiding any shared edge in $E$ applies.

## 4. When $B_r$ opposes $D$

Here $v$ is outside $E$. Otherwise $v$ would lie on $F$ since $v$ is neither $b$ nor $e$. Then $K_0$ contains $v$. Its root must be $i$ since $jv$ is absent, and its edge $iv$ packed at $D$ forces $K_0=D$, impossible by Section 3.

Switch to $P$ and keep $B_r$. The unit $B_r$ cannot meet $P$ in an edge since $D$ is the unique unit through $v$ sharing an edge with $B_r$, and $P$ misses $i$. It cannot consume $dv$ since it misses $v$. Use Section 3 for all interactions with $P$. Omit $d$ at $C$, resolving any interaction with $P$ or $E$. There is no common edge of $C,B_r$ that needs further attention. As in Section 2, $B_r$ omits $k$, and its mandatory edge was already opposite $iv$ in $D$. This yields the larger packing, a contradiction.

## 5. When $B_r$ opposes $C$

Now $j,d$ are both nonadjacent to $k$ and $r$. Switch to $B_e$, keeping $\gamma=r$ initially. It cannot share an edge with $C$ because $B_r$ is the unique unit through $k$ sharing an edge with $C$. The unit $N_r$ cannot share an edge with $C$. Such an edge would be opposite both requests as neither $r,u$ belongs to $C$ and neither $j,d$ to $N_r$. Then $N_r,B_r$ would share both that edge and $r$. Similarly $N_b$ cannot share an edge with $C$ by separation from $B_r$ in $T$.

First try $D$. Take $\alpha$ so $A_\alpha$ has no shared edge with $B_e$ by the outside vertex observation at $t$, available since $t$ is outside $B_e$. Indeed $kt$ is absent if $t=y$, while $et$ is absent if $t=n$ by uniqueness on $eg$. Omit $e$ in $E$, $r$ in $N_r$, $\alpha$ in $A_\alpha$. The unit $B_e$ can therefore avoid any single shared edge of $D$ incident to $e$ or $k$.

### The residual triangle at the two partner tips

Neither $D$ nor $B_e$ can contain both $v,k$. Each misses $p$, since it contains $i$ or $e$, respectively. If either unit contained $vk$, the triangle $vkp$ would lie in $R$. Its edges $vp,kp,vk$ lie in $V,W$ and the indicated unit, respectively. Each of these units misses the third vertex. If any edge were packed, its unique unit would have to contain the entire triangle by the unit lemma. Thus all three edges would be unused, contradicting maximality. This [observation from the review](single-review.md#edits) applies equally to five-cliques.

In particular, $D$ misses $k$ and $B_e$ misses $v$. An unused $ek$ cannot interfere with $D$ and an unused $iv$ cannot interfere with $B_e$. If $iv$ is unused it is also safe at $E,N_r$, which miss $i$, and at $A_\alpha$, which misses $v$. Hence we need only treat a packed $iv$.

### Resolving the remaining obstruction

If $D$ shares an edge with $E$, then $D=K_0$ by Section 3. The edge $F$ is then $vh$, where $h$ is the fourth vertex of $D$, since $F$ cannot be opposite $iv$. The vertex $e$ lies outside $D$. Also $B_e$ cannot share an edge with $D$. Any such edge would include $h$ as an unused edge of $D$. Thus $B_e,E$ would share $eh$. The other endpoint of the edge shared with $D$ cannot be $v$ since $B_e$ misses $v$. But that other endpoint and $v$ would now be adjacent vertices private to $B_e,E$ respectively, impossible. Omit $v$ at $D$ to avoid $F$.

If $D$ has no contact with $E$, the only obstruction is opposition between $B_e,D$. Indeed $N_r$ cannot oppose $D$ and a nonmandatory contact can be avoided at one end. More explicitly, $N_r$ misses $i$. The only edge it consumes which can belong to $D$ is its mandatory edge, necessarily incident with $v$ if present. Omit $v$ in $D$ in that case. A mandatory edge of $B_e$ incident with $i$ could in principle require omission of $i$ in $D$. Such simultaneous requirements would mean that $N_r$ consumes $vh$ and $B_e$ consumes $ih$ for the fourth vertex $h$ of $D$. Then $N_r,B_e$ would meet at $h$. This is impossible by separation in $Z$, since a common vertex would be $k$, which $N_r$ misses.

Suppose then that $B_e,D$ are opposed. Switch to $P$. First $v$ is outside $E$. Otherwise $v$ lies on $F$, $w_0=i$ and $K_0$ contains $iv$. Its packed edge $iv$ forces $D=K_0$, already handled. Also $d$ cannot be on $F$, since then $w_0=j$ and $K_0=C$, impossible by Section 3.

Use the choices in Section 3 for $P$, including any necessary avoidance in $E$. The choice of $\gamma$ can now also be $b$. In that case $N_b$ cannot share an edge with $B_e$, since $eu,bk$ are absent but $be$ is present. The case $\gamma=r$ uses separation by $Z$.

The unit $B_e$ misses $i,v$, and it also misses $j$ since $jk$ is absent. The unit $D$ is the only unit through $v$ sharing an edge with $B_e$, hence $P$ cannot. It is also the only unit through $i$ sharing an edge with $B_e$. No unit through $j$ containing $t$ can share an edge with $B_e$ because all shared edges intersect at the fourth vertex of $B_e$, which would be a common vertex of that unit and $D$, necessarily $t$, outside $B_e$. Thus neither choice of $A_\alpha$ can interfere. Omit $e$ in $B_e$ to avoid any interaction with $E$.

Now $C$ can omit $d$, and $P$ has no outstanding duty beyond the one in Section 3. The six replacement triangles therefore give a larger packing. This disposes of the second possible blocker. Reversing the two compared owners proves the theorem for both.
