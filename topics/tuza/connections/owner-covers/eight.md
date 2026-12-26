# At most eight pair demands at a contested preferred spoke

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](eight-review.md). No Lean or Rocq verification.

This extends [the four-clique argument](three.md) to arbitrary units, including five-cliques. Section 1 gives the local changes used in [the two-demand theorem](two-units.md), which strengthens the numerical conclusion.

**Theorem.** Fix two uniform owners whose preferred spokes are distinct edges of the same packed face. Each has pair degree at most eight. If the two compared owners have different tips, each has degree at most six.

Consequently, if every chosen owner has at least nine pair demands, $\tau(G)\le2k+m$ by [the opposite-pair cover](heavy.md#opposite-pair-cover). There is no multiplicity restriction on any spoke. All these bounds concern the particular chosen family of type 3 owners.

## 1. The same exchange with flexible units

Use Sections 1 and 2 of [the four-clique argument](three.md). Keep $U,V,W$ as four-cliques, as guaranteed by the first pair exchange. We allow all other units to be five-cliques. The choice of $\alpha,\beta$ and the separations in those sections depend only on which units share edges or contain particular vertices. In a five-clique replace the instruction to omit a vertex by avoiding the required edge and, when necessary, the one shared edge at that vertex. We will specify which unit should avoid a shared edge when there is a choice.

Here are the local options at a five-clique packing $cab,cde$, with center $c$. Each single packed edge can be freed by either of two changes using complementary pairs of the four previously unused edges.

* To free $ca$, pack $dab,dce$ or $eab,ecd$. The newly used edges meet at the new center $d$ or $e$.
* To free $ab$, pack $cad,cbe$ or $cae,cbd$. Each new pair is a matching, with one edge at each end of $ab$.

Thus one more unused edge can be avoided at will. When both options are free one may avoid giving any specified noncenter vertex degree four. The sole exception where we might need more than these two options is a consolidation at $A,N$ for equal tips, when a single unit must free both $\alpha t,rt$. It can avoid these two edges by the incident-pair rule of [the pair proof](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md). As in the four-clique argument, consolidate also when one of the two edges lies unused in the unit packing the other.

In all cases the choice at $W$ handles its possible single interaction with $A$. The choice at $V$ handles its possible interaction with $N$. The arguments that $W$ cannot interfere with a request unit, and that $V$ is separated from both request units by $Y$, are unchanged.

## 2. Counting conflicts

The variable requests are the two edges $jd,iv$ of Section 1 of [the four-clique argument](three.md#1-the-exchange) for each demand at $X$. Again they are all distinct. Write each as $wz$ with root $w\in\lbrace s,a \rbrace$. A **request unit** here means a previously unchanged unit packing one or more requests. We count all requests for all demands together. An individual exchange will need only two requests, and their units are separated.

Count a direct failure if a fixed change consumes $wz$. For every request still packed in a request unit $K$, count conflicts at $K$ on originally unused edges consumed by a fixed change. An edge at its root $w$ is a root conflict. All others are remote conflicts. A root conflict can lie in several request units. We will bound the number of times it can actually cause a failure.

**Remote conflicts.** Each such consumed edge affects at most one request unit. Indeed the edge and its root determine a triangle, and units through the two different roots cannot share an edge. An outside source unit can meet at most one request unit per root in an edge by the outside vertex observation. Moreover two remote contacts of that same source with different request units must use disjoint edges. Otherwise those two request units, necessarily through different roots, would meet at $t$, impossible since $zt$ is absent.

**What each unit can lose.** If a four-clique has a remote conflict, at most two requests can be lost there since only two packed edges meet its root. With only root conflicts it can free any one request by omitting the root. In a five-clique centered at the root, only remote conflicts are possible, at least two are needed to block a request, and at most four requests occur. In a five-clique with noncenter root, at most two requests occur, and at least two conflicts are needed to block either. Hence charging two per remote conflict pays for all failures except direct failures and five-cliques with at least two root conflicts and no remote conflicts. These last units must have noncenter root, using both originally unused edges incident with it.

We will bound the exceptional units by noting that the edges of root conflicts from a single changed source cannot be used twice by one request unit. Also two different root edges determine at most one such unit. We call the resulting upper bound the root charge.

## 3. Different tips

Take $\beta=r$ as before. The units $E,N,B$ contain no root. Have $N$ avoid any shared edge with $B$, and $B$ any shared edge with $A$. No further avoidance is needed in $E,N,B$. A separate $A$ through one root never directly consumes a request since it contains $t$. Any conflict with it is a root conflict. As it is the only changed unit containing a root, two root conflicts cannot occur in a single request unit.

Each of $E,N,B$ contributes at most one remote conflict. This holds automatically if the source is an unused prescribed edge, a four-clique, or a five-clique changing by two newly used edges with an endpoint in common. For the matching change, one of the two newly used edges has endpoint $b$ or $r$, neither of which is adjacent to any root. It cannot be in a request unit. We obtain at most $2\cdot3=6$ failures.

## 4. Equal tips

Assume $t=u$. Each unit through $t$ misses all $z$, so gives no direct failure. Units $E,N$ are disjoint. A unit $B$ containing a root and meeting either $E,N$ in that same root can do so only at the unit containing its own terminal $\beta$. Otherwise $B$ and the other unit would have to meet at $k$, which belongs to neither $E$ nor $N$. In particular a given root lies in at most three separate changed units, namely $A$ and two among $E,N,B$. If $A$ is separate, its root $\alpha$ is absent from $N$, by consolidation.

### Root conflicts

In fact at most **two** sources contain a given root. For if a separate $A$ through $w=\alpha$ and $E$ both contain $w$, then $wbt$ is a triangle in $R$. The edge $wt$ packed in $A$ forces this triangle into $A$. Thus $A,E$ share $wb$, excluded by the choice of $\alpha$. This rules out the only remaining three-source configuration since $A$ already excludes $N$ at the same root.

Consider a root $w$ with two such source units. Every request unit requiring a root charge uses one conflict $wh$ from one source and $wh'$ from the other, since it cannot share two edges with one source. In a five-clique with these two unused edges at $w$, $hh'$ was originally packed. No one conflict $wh$ can occur in two such request units. Otherwise write $wh',wh''$ for the distinct conflicts from the other source. The edge $h'h''$ lies in that source unit. The triangle $hh'h''$ in $R$ uses the two originally packed edges $hh',hh''$ of distinct units, impossible. This proves that charging one per consumed originally unused edge at a root suffices for all these failures. Count only edges that could actually be shared with a request unit.

### Two credits suffice for $A,N$ together

Any separate $A$ need avoid only its request. Omit $\alpha$ for a four-clique. For a five-clique use a two-edge change keeping a noncenter $\alpha$ from becoming center. At most one originally unused edge at $\alpha$ is consumed. Thus the root charge is at most one.

If $N$ contains a root and there is no separate $A$, the replacement packing in $N$ consumes at most two originally unused edges at that root, even in a consolidated change. In a four-clique the new triangle uses at most two incident edges. At a five-clique vertex at most two edges were originally unused. If there is a separate $A$, the roots of $N,A$ differ and $N$ has no shared edge with $A$. Assign any $N,B$ avoidance to $B$. In a four-clique $N$ omit $r$, so at the root only one edge not going to $t$ can be used. An edge going to $t$ is absent from all request units. In a five-clique choose a two-edge change as for $A$. This costs at most one root charge at $N$.

If $N$ contains no root it makes at most one remote conflict. Indeed, any interaction with $A$ can be avoided in $N$ at $t$, and a matching change in $N$ uses an edge at $t$, not in any request unit. Here this remote conflict can be charged **one** instead of two. Both endpoints of the shared edge belong to $N$ and are adjacent to $t$, so neither can be a request endpoint $z$. In a four-clique at most one candidate $z$ remains. In a five-clique with noncenter root, an unused edge away from the root contains the noncenter vertex paired with the root in the original packing. Thus at most the edge to the center remains a request. In a five-clique centered at the root, at most two candidates remain. Any failure needs a second remote conflict, paid at the full rate by its own source. This proves the stated discount. A missing $N$ contributes no conflict since $rt$ is absent from all request units.

### Six credits suffice for $E,B$ together

For a source containing a root use three credits. In a four-clique $E$ omit $e$, and in a four-clique $B$ omit $\beta$. The remaining terminal $b$ or $k$ is not a request endpoint. Thus at most one direct failure and two root conflicts occur. In a five-clique initially centered at the root there is no possible root conflict. Of the four old edges through the root at least one goes to $b$ or $k$, so there are at most three direct failures. If the root is a noncenter vertex, keep it from becoming center. At most two incident edges are then used in the new packing, at most one of them originally unused.

When a source contains neither root and is unrestricted, two credits suffice. Indeed only a matching change in a five-clique might have two remote conflicts. If one matching meets two request units, use the other matching. At most two contacts in total are possible, since at most one request unit through each root can share an edge with the source. When an edge avoidance is required, allow four credits, paying for two remote conflicts. An absent unit still contributes at most one remote conflict.

It remains to check how to respect avoidances within these allowances. A useful observation concerns two source units sharing $\beta h$ with $\beta\in\lbrace r,e \rbrace$. Suppose the first contains root $w$ and the second no root. A matching change of the second avoiding $\beta h$ has at most one remote conflict. Its newly used edge $\beta l$ at $\beta$ cannot belong to a request unit. Indeed any root adjacent to $\beta$ must be $w$, by tip uniqueness on $sa$. But $w,l$ would be private vertices of the two units since $l\ne h$, so $wl$ would be absent.

* If $\beta=e$, the only required avoidance between these sources is at a possible shared edge $eh$. If both are outside the roots, one source uses its unrestricted two credits and the other four. With exactly one at a root, leave that one unrestricted and have the other avoid $eh$. The observation gives at most two credits for the latter. If both contain a root, it is the same root $w$ since both contain $e$, and the shared edge is $ew$. A four-clique omits $e$. In a five-clique choose the change avoiding $ew$. The vertex $w$ cannot become center in this change because $ew$ is avoided.
* If $\beta=r$, the unit $E$ is unrestricted, and any required $N,B$ avoidance is in $B$ on the shared edge $rh$. If $B$ contains a root $w$, so does $N$ whenever an avoidance is required. In fact $wrt$ is a triangle of $R$, hence contained in $N$ if $rt$ was packed there. In the consolidated case $N$ already contains a root adjacent to $r$, necessarily $w$ by tip uniqueness. Thus $h=w$ and the change avoiding $rw$ cannot make $w$ center. If $B$ contains no root but $N$ does, the observation limits the cost of $B$ to two credits. Finally if neither contains a root and $N$ exists, no root is adjacent to $r$ by the same triangle argument. Hence any matching change in $B$ again incurs at most one remote conflict. If $N$ is absent there is no avoidance and $B$ is unrestricted.

These choices respect the one required avoidance in each unit and prove the bound of six credits.

The total number of failed requests is at most $2+6=8$ for equal tips and at most six for different tips. As all requests are distinct, at most that many demands at $X$ can be unusable. A remaining demand gives the six triangles of [the exchange](three.md#1-the-exchange), raising the packing number and contradicting maximality. This proves the theorem.
