# A small-degree test in the absence of five-clique units

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](eight-review.md). No Lean or Rocq verification.

This argument supplies the common six-triangle exchange and notation. The [two-demand theorem](two-units.md) strengthens the numerical conclusion. Use the [setup](README.md#setup), [first and second pair exchanges](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md) and [terminology of the bounded degree proof](heavy.md).

**Theorem.** Suppose all units are four-cliques. On a packed face with at least two distinct preferred spokes, every uniform owner using one of those spokes as its preferred spoke has at most **three** pair demands. Arbitrary repetitions are allowed.

Thus if every chosen owner has at least four pair demands, $\tau(G)\le 2k+m$, by the same cover as in the [opposite-pair cover](heavy.md#opposite-pair-cover). The proof uses the four-clique condition at the units involved in the exchange.

The important point of the proof is to count obstructions instead of all contacts. A four-clique can free a packed edge in two ways. Both need the same opposite edge. One must also choose between two unused side edges. For the fixed part of our exchange, the choice of pages will ensure that these two side edges are never simultaneously blocked. Each of three sources then accounts for at most one demand.

## 1. The exchange

In this exchange and the subsequent ones, $r,k$ are vertex names. The letters stand for counts only in the cover estimates.

Take two preferred positions $sa,rb$ on owners $X=sax,T=rby$ with tips $t,u$ respectively. The distinct preferred spokes $xt,yu$ are packed on the face of $U$. Write $L=p\ell,M=pn$ for their respective opposite edges, with $p$ the fourth vertex of $U$. Thus $\ell\in\lbrace y,u \rbrace$, $n\in\lbrace x,t \rbrace$.

Fix one pair demand $rbe$ at $T$ with partner $Z=reg$ of tip $k$. The unit $W$ packing $gk$ has opposite edge $M$. Use **both orientations** for the demands at $X$. One demand has the form $ij d$, where $\lbrace i,j \rbrace=\lbrace s,a \rbrace$, with partner $Y=id f$ of tip $v$ and connector $jd$. The unit $V$ packing $fv$ has opposite edge $L$.

We will try to replace the packed face of $U$ together with $X,T,Z,Y$ by

$$
rbe,\quad ryu,\quad \beta gk,\quad \alpha xt,\quad ijd,\quad ifv ,
$$

where $\alpha\in\lbrace s,a \rbrace$ and $\beta\in\lbrace r,e \rbrace$ will be fixed before using the demand at $X$. Other changed units must each retain one packed triangle.

Here are basic separations used below. Adjacency means adjacency in $R$.

* As in the [bounded degree proof](heavy.md), $s,a,r,b$ are distinct outside $U$. The new terminal $e$ is different from $s,a$, and $d$ is different from $r,b$ by the same [opposite face argument](isolated.md#2-independence-at-the-opposite-face). Its proof uses uniformity of the owner being compared and independence at a packed face, both valid for repeated spokes. We allow $d=e$.
* All six terminal names $s,a,r,b,d,e$ are outside $U,V,W$. Indeed they are exterior to their own units and units sharing their label by the common-label geometry. Each is nonadjacent to $p$ by tip uniqueness on the edge from that terminal to its owner's private vertex in $U,V,W$. This excludes membership in either remaining unit. Also $V,W$ meet only at $p$, since a common private vertex would be adjacent to both $\ell,n$, contrary to private-parts separation for $U,V$.
* The vertices $d,v$ are nonadjacent to $t$. For $v$ use the private parts of $U,V$. For $d$ use uniqueness of the common neighbor $v$ on $id$. Likewise $u$ is nonadjacent to $e,k$. Also $bk$ is absent by uniqueness on $br$.
* If $t\ne u$, no edge of $R$ joins $\lbrace s,a \rbrace$ to $\lbrace r,b \rbrace$. If $x=y$, such an edge would give a pair demand using a nonpreferred position at $X$. If $x=u$, a neighbor of $w\in\lbrace s,a \rbrace$ in $\lbrace r,b \rbrace$ would be a second common neighbor of $w,x$. If $t=y$, interchange the two owners in this last argument. These exhaust the possible intersections of the two packed spokes when the tips are different.

Across all the demands at $X$, the two edges

$$
jd,\qquad iv
$$

required by each demand are all distinct. Indeed, for a fixed $i$, the $d$ are distinct and the units $V$ are distinct since their outside pairs all contain $i$. Hence their private vertices $v$ are distinct. Every $d$ lies outside every such $V$ for either choice of $i$, by the common-label observation. All the required edges have exactly one endpoint in $\lbrace s,a \rbrace$. Call that endpoint the root $w$ and the other endpoint $z$.

These facts show that the four owners to be replaced are distinct and that the displayed six triangles have disjoint edges, also when $d=e$. In particular the two pages at each pair use different owner edges from the demand and the two preferred spokes in $U$ are distinct.

## 2. Three fixed sources

Free $be,ru,\beta k$, using the units $E,N,B$ respectively packing these edges. A unit absent because its edge was unused is replaced in the accounting by this one edge. Call each prescribed edge with the new packed triangle at its unit, if any, a **source**. The goal of this section is to implement these three sources, the two pages involving $xt,yu$ and the change at $W$ so that the variable part of the exchange has limited interference.

The units $E,N$ are vertex-disjoint. Indeed a common vertex would have to equal $u$ by $b,r$ and $k$ by $e,r$. Neither unit contains $k$. No unit through $be$ contains $t$ either. For $t=u$ use absence of $et$. For $t\ne u$, $bt$ is an owner edge if $t=y$ and otherwise its presence would give a second common neighbor on $by$.

Choose $\alpha$ so the unit $A$ packing $\alpha t$, if present, shares no edge with $E$. This is possible by the [outside vertex observation](heavy.md#1-setup) at $t$ since the two candidate units through $s,a$ are distinct. If $t\ne u$, units $A,N$ share no edge by private-parts separation and the packed edge $tu$ in $U$.

### Different tips

If $t\ne u$ take $\beta=r$. In $A$ omit $\alpha$, in $E$ omit $e$, in $N$ omit $r$, in $B$ omit $k$. Omitting one endpoint of a packed edge in a four-clique frees the edge by packing the triangle on the other three vertices.

The units $B,E$ are separated by $Z$. The units $N,B$ are distinct since $uk$ is absent. They can share only an edge incident with $r$, which $N$ avoids. When $t=y$, units $A,B$ are separated by $T$. Otherwise $t=n$ and $tk$ is in $W$. The unit $B$ cannot contain $t$ since $rt$ is absent. A shared edge with $A$ must be incident with $k$, since otherwise $t,k$ would lie in the two private parts. Thus $B$ avoids the shared edge.

### Equal tips

If $t=u$, first consolidate any coincident duties at $A,N$. If $A$ contains $r$, use $A$ itself as $N$, even if $ru$ was unused. Omit $t$ there, freeing both edges. If $N$ contains $\alpha$, omitting $t$ there again frees both. In these cases there is no separate $A$. Otherwise omit $\alpha$ in $A$, and omit $t$ in $N$, avoiding any shared edge at $t$.

As $k$ is nonadjacent to $t$, choose $\beta$ so that a unit $B$ packing $\beta k$ shares no edge with the separate $A$, by the outside vertex observation. If there is no separate $A$ take $\beta=r$. Omit $\beta$ at $B$ and $e$ at $E$. For $\beta=r$, $B$ avoids any shared edge with $N$ at $r$ and is separated from $E$ by $Z$. For $\beta=e$ it avoids a shared edge with $E$ at $e$ and is separated from $N$ by $Z$. The units are distinct since $k$ lies in neither $E$ nor $N$.

### The other interactions

In all cases $W$ is separated from $E,N,B$ by $Z$. If $t$ is outside $W$, only $U$ through $t$ can share an edge with $W$. Otherwise $t=n$ and any edge shared by $W,A$ is incident with $t$ and one of $g,k$. Omit that endpoint in $W$ to free $gk$ and avoid the shared edge. Without this conflict omit either $g$ or $k$.

The same checks cover an unused prescribed edge. The only possible inclusion of one of $be,ru,\beta k,\alpha t$ in the unit packing another is at $A,N$ for equal tips, already accounted for. In particular $B$ cannot contain $t$ by absence of $rt$ for different tips with $\beta=r$, or absence of $tk$ for equal tips. The unit $A$ cannot contain $r$ for different tips. The absence of $k$ from $E,N$ and the absence of $b,e$ from $N$ exclude the other inclusions. The unit $W$ contains none of the terminal vertices.

## 3. What can block the variable changes?

Try the two new triangles $ijd,ifv$. Change $V$ to free $fv$. The only possible conflict at $V$ is with $N$ when $u=\ell$. Indeed $p$ occurs in none of $A,E,N,B$, and $\ell$ lies in neither $E$ nor $B$ (use $b,y$, $eu$, $r,y$, $uk$ and the private-parts rule excluding $\ell k$). The unit $A$ contains neither $v$ nor $f$ by private-parts separation for $U,V$. Thus if $V,N$ share an edge it is incident with $u$ and one of $f,v$, and $V$ can omit that latter endpoint. None of the fixed terminal requests belongs to $V$.

Units needed for $jd,iv$ are separated from each other by $X$, and from $V$ by $Y$. No unit containing $wz$ contains $t$ since $zt$ is absent. Nor can it share an edge with $W$. It misses $p$, and misses $n$ since $n=x$ gives an owner edge $wx$ or $n=t$ gives the absent edge $zt$. The remaining edge $gk$ is packed in $W$. The separate $A$ cannot interfere. A unit through the opposite root is separated from it by $X$. A unit through $\alpha$ can share only an edge at $\alpha$, which $A$ omits. The edge $\alpha t$ itself is excluded by $zt$.

Consequently the only obstructions are the edges consumed by the three sources. A source consumes its prescribed edge and the edges of its replacement triangle, if present. We charge each failed request $wz$ to one of these sources. A request fails directly if a source consumes $wz$. If the edge is not consumed and was already unused or its packing unit was already changed, it is free. Otherwise its packing unit $K$ has packed triangle $wzc$ and fourth vertex $h$. To free $wz$ we may pack $wch$ or $zch$. The old packed edges in these triangles cannot have been used elsewhere, since they belong only to $K$ and no unchanged packing edge can have been prescribed by the fixed changes. Failure thus requires either

1. the opposite edge $ch$ was consumed, or
2. both $wh$ and $zh$ were consumed.

We show that the second alternative is impossible.

A source consuming $wh$ must be a changed unit containing $w$. Hence $t=u$ by the exclusion of cross edges for unequal tips and the choice $\beta=r$ there. Such a unit, besides $w$ and its two prescribed endpoints, has only one other vertex $q$. By the omission rules, the remaining prescribed endpoint in its replacement triangle is $b,r,k$ for $E,N,B$ respectively. Thus either $h$ is this endpoint or $h=q$.

* For $h=b$ no other source contains $b$. For $h=k$ no other source contains $k$. For $h=r$ only $B$ can also contain $r$ and then it omits $r$, or has only the prescribed edge $rk$. Neither can supply $zh$ because $z\ne k$. The original source cannot supply both $wh,zh$ since then its unit would coincide with $K$.
* The vertex $q$ lies outside $b,e,r,u,k$. Indeed $E$ misses $r,u,k$, $N$ misses $b,e,k$, and $B$ misses $u,b$ and the unchosen terminal of $Z$. If another source consumed $zq$, its unit would also contain $q$. But $E,N$ are disjoint, and $B$ is disjoint from the unit among $E,N$ through the unchosen terminal of $Z$ (a common vertex would have to be $k$). The remaining pair already has the vertex $\beta$ in common, so the two units would share $\beta q$. The vertices $w,z$ would be private to the two units since $w,z$ are outside the shared edge. Here $z=\beta=e$ is also impossible because both units at $\beta=e$ omit $e$ and neither prescribed edge can equal $eq$. The residual edge $wz$ contradicts private-parts separation.

This leaves only direct failures and opposite-edge obstructions.

## 4. Count the failures

A source containing a root $w$ cannot share an edge with a unit through the other root by separation in $X$. Its shared edges with any distinct unit through $w$ must contain $w$, so it cannot consume an opposite edge. It can directly block only the edge $wq$ in the notation of Section 3, since $b,r,k$ are not request endpoints. This gives at most one failure per such source.

A source not containing a root cannot directly block a request. If it is only an unused prescribed edge, this edge can be opposite to at most one request. Indeed two units through the same root containing that edge coincide, and units through opposite roots are separated. If the source has a changed unit, all edges it shares with other units are incident with its original fourth vertex. Therefore it can share edges with request units through at most one root. Otherwise these two request units would have a common vertex, necessarily $t$ by tip uniqueness on $sa$, impossible by absence of $zt$. By the outside vertex observation, at most one unit through that root shares an edge with the source. Its unique shared edge is opposite to at most one request.

All requests across the two orientations were distinct. Hence at most three demands at $X$ can be blocked. For any further demand the six triangles can now be inserted while retaining the counts in every changed unit outside $U$. This contradicts maximality of the packing and proves the bound.
