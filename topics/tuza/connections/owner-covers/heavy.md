# Two different preferred spokes cannot compete at arbitrarily high degree

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](heavy-review.md). No Lean or Rocq verification.

This earlier exchange gives the geometric setup and the opposite-pair cover used in the later notes. The [two-demand theorem](two-units.md) improves the bound below from 144 to two.

Use [the packing setup](README.md#setup) and [uniform owners](priority.md#1-classify-the-pair-demands). A uniform owner participates in at least one pair demand and has a single preferred position used by all its pair demands. Its degree here is the number of pair demands, counted before choosing any covers. Its preferred spoke is the packed spoke opposite its preferred position. We impose **no condition on the multiplicities of any spokes**.

**Theorem.** If a packed unit face contains two different preferred spokes, every uniform owner whose preferred spoke is one of those two has degree at most $144$.

The value is a convenient upper bound. The point is a uniform bound independent of the graph size, the number of owners using each spoke, and the sizes of the shared labels.

## Opposite-pair cover

**Corollary.** If every chosen owner has at least $145$ pair demands, then $\tau(G)\le 2k+m$. Indeed nonuniform owners have only two demands. Each unit receiving preferred requests can grant every one of them by a single opposite pair, by the theorem and the first pair exchange. Buy all preferred positions. Use independent fair vertex bits and buy the uncut positions among the other two at every chosen owner. This costs two per chosen owner on average. All pair demands are met by their preferred positions. Every three-owner demand has an uncut position. The chosen owners and their pages are met by the preferred positions and their opposite spokes. The remaining exceptional owners cost three each. The [usual clique covers](checkpoint.md#the-cut-cover) for units without requests cost two per packed face. If $r$ is the number of chosen owners, the total expected cost is at most $2(k-r-m)+2r+3m=2k+m$.

The proof trades the packed face and four owners for six triangles, while retaining the packing size in the other units. We first fix the exchange at one of the two spokes and choose a compatible page at the other owner. Many pair demands on the other side allow us to finish the exchange away from the changes already made. A local difficulty at small degrees arises if two connector edges in distinct four-cliques are opposite the same label. Freeing both would force use of the label twice. The proof does not need this pattern to extend to a maximum packing.

## 1. Setup

In the exchange calculations $r,k$ name vertices. They do not stand for the global counts in the covering estimates.

We will use the [pair exchanges and local facts](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md), including the unique tip property and the separation of units through different vertices of one chosen owner. All adjacency statements in the proof concern the residual graph $R$. We also use [the outside vertex observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md#terminal-choices). Given a unit $J$ and a vertex $w$ outside it, at most one unit containing $w$ shares an edge with $J$. Indeed the endpoints of that edge are the only neighbors of $w$ in $J$, by the private-parts fact. The two endpoints together with $w$ determine the unit.

Let $X=sax$ with tip $t$ and $T=rby$ with tip $u$ be uniform owners with preferred positions $sa,rb$. Suppose the preferred spokes $xt,yu$ are different edges of the packed face of a four-clique unit $U$. The first pair exchange forces the unit to be a four-clique. The four vertices $s,a,r,b$ outside $U$ are distinct by [independence at a packed face](checkpoint.md#the-cut-cover). Write $L,M$ for the two different unused edges opposite $xt,yu$ in $U$.

Take one demand $rbe$ at $T$, interchanging the roles of its two outside vertices if needed. Its connector is $be$ and its partner is $Z=reg$ with tip $k$. Then $gk$ is packed in a four-clique $W$ opposite $M$. The new terminal $e$ lies outside $U$ and is neither $s$ nor $a$ by [the independence observation](isolated.md#2-independence-at-the-opposite-face), whose geometric proof does not require distinct spokes.

For $X$ consider all demands using $s$ as the vertex common to the two owners in the demand. They have the form $sad_i$, with connector $ad_i$ and partner $Y_i=sd_i f_i$ with tip $v_i$. There is a four-clique unit $V_i$ packing $f_i v_i$ opposite $L$. Distinct demands yield distinct $d_i$. The $Y_i$ are distinct since an owner pair has at most one demand. The $V_i$ are distinct too. Otherwise two owners at the same packed face share their exterior vertex $s$. Thus the pairs $\lbrace v_i,f_i \rbrace$ are pairwise disjoint. All the $d_i$ are exterior to all $V_j$ by the [common-label argument](all-label.md#proof). In particular the triples $\lbrace d_i,f_i,v_i \rbrace$ are pairwise disjoint.

We prove that at most 72 demands use $s$ as the common vertex. Interchanging $s,a$ gives the required bound.

## 2. The fixed part of the exchange

We first show that we can remove the packed face of $U$ and change at most five other units, retaining their packing counts, to free

$$
xt,\quad yu,\quad gk,\quad be,\quad ru,\quad \alpha t,\quad \beta k,
$$

for some $\alpha\in\lbrace s,a \rbrace$ and $\beta\in\lbrace r,e \rbrace$. Together with suitable edges of $X,T,Z$ these edges will give the four triangles

$$
\alpha xt,\qquad rbe,\qquad ryu,\qquad \beta gk .
$$

They use distinct edges. In particular $s,a,r,b,e$ are distinct outside $U$. They are outside $W$ too, since $r,b,e$ come from positions of the same label $M$, and $s,a$ cannot lie in a private part of $W$ by the shared-unit geometry in [the common bound](all-label.md#proof). We choose the pages before inserting these four triangles.

Call the unit packing $be$ by $C$ and the one packing $ru$ by $N$. Omit a unit from this prescription if the edge was unused. The units $C,N,W$ are pairwise separated from shared edges by the vertices of $Z$ that they contain. In fact $C,N$ are vertex-disjoint. A common vertex must be $u$ by $b,r$ in $T$ and $k$ by $e,r$ in $Z$, whereas $u\ne k$.

**Choose the page at $X$.** A unit through $be$ cannot contain $t$. If $t\ne u$ then $bt$ is absent by the unique tip property for $b,y$ in $T$ and the membership of $t,y$ in $U$ (or $t=y$). If $t=u$ then $et$ is absent by the unique tip property for $e,r$ in $Z$. Consequently the outside vertex observation lets us choose $\alpha$ so that the unit $A$ packing $\alpha t$, if present, shares no edge with $C$. Indeed the possible units for the two choices are distinct, both through $t$.

If $t\ne u$, $A,N$ cannot share an edge. The edge $tu$ is packed in $U$, so they are distinct from each other and cannot contain the other tip. The private-parts fact for a shared edge would forbid $tu$. If $t=u$, the two requested spokes at $A,N$ are incident with $t$ and can be freed by the incident-pair rule. This includes the possibility $A=N$ and the possibility that a requested unused spoke lies in the unit packing the other one.

If $t$ lies outside $W$, only $U$ among units through $t$ can share an edge with $W$. Otherwise $t$ is an endpoint of $M$ and $t\ne u$. Any shared edge of $A,W$ is then incident with $t$ and can be avoided in $A$ together with $\alpha t$. No unit used so far other than the deleted $U$ can consume $xt$ or $yu$, since packed edges of $U$ belong to no other unit.

**Choose the page at $Z$.** Suppose first that $A$ is absent or that $k$ lies outside $A$. Choose $\beta$ so that the unit $B$ packing $\beta k$, if present, shares no edge with $A$, again by the outside vertex observation. If $k$ lies in $A$, take $\beta=r$. In that case $t$ is adjacent to $k$, so $t$ must be an endpoint of $M$ by the private-parts fact for $U,W$. Neither $r$ nor $e$ is adjacent to $t$. Indeed $r$ has $u$ as the unique common neighbor with $y$, while $e$ has $k$ as the unique common neighbor with $g$. Thus $B$ differs from $A$, and any shared edge with $A$ is incident with $k$.

Here are all remaining avoidance requirements.

* $B$ has no shared edge with $W$ by separation in $Z$. It is separated from $C$ when $\beta=r$ and from $N$ when $\beta=e$. With $\beta=e$, have $B$ avoid any shared edge with $C$, since this edge is incident with $e$. The unit $C$ cannot contain $k$ because $bk$ would give a second common neighbor of $b,r$ besides $u$.
* If $\beta=r$, the units $B,N$ are distinct, as $ku$ is absent by the private-parts fact for $U,W$. Any shared edge is incident with $r$. Have $B$ avoid it unless $k\in A$. In that last case have $B$ avoid its shared edge with $A$, and have $N$ avoid the shared edge with $B$. This is possible since then $t\ne u$, so $N$ has no avoidance requirement from $A$.
* Unused requested edges are also safe. The possible overlaps at $t=u$ were already included in the incident-pair rule. The exclusions of $t$ from a unit through $be$, of $k$ from one through $be$, and of $u$ from one through $k$ prevent the other overlaps. A unit through $\beta k$ cannot contain $t$, since adjacency of $t,k$ would put $t$ in $M$ and make both choices of $\beta$ nonadjacent to $t$.

Thus the packing count in $W$ is retained while avoiding $gk$, and in $A,B,C,N$ each instruction requires avoiding at most a pair of incident edges. Every potentially shared edge between changes is avoided at one end. This establishes the fixed part.

## 3. Extending to a variable partner

Let $P$ consist of $s,a,r,b,e$, the vertices of $U,W$ and the vertices of the at most four units $A,B,C,N$. It has size at most $5+6+4\cdot3=23$, since the two endpoints of the requested edge at each additional unit already belong to the first two sets. Discard the indices with $\lbrace d_i,f_i,v_i \rbrace$ meeting $P$. At most 23 indices are discarded by disjointness.

For any remaining index, $V_i$ can be changed to avoid $f_i v_i$ with no interference from the fixed changes. Its only vertices in $P$ are the ends of $L$, and none of the fixed changed units contains $L$. To see the latter, $W$ already shares the different edge $M$ with $U$, while any unit through a vertex of $s,a,r,b$ shares no edge with $U$ by separation in $X,T$. A unit through $ek$ could not contain $L$ either, since $k$ has no adjacency to a private vertex of $U$ outside $M$ and $L$ has such an endpoint.

We must still free $ad_i$ and $sv_i$. Their packing units, if present, are separated from each other by $X$ and from $V_i$ by $Y_i$. An unused such edge is safe since its new endpoint lies outside $P$. For a packed edge consider its unit $D$ through $w$, where $w=a$ or $s$ respectively. We need $D$ to avoid the requested edge through $w$, as well as any edges used by the fixed packing changes. These conflicts involve only edges shared with a changed unit. The four extra triangles from Section 2 use old exceptional edges or edges already shown to lie in their fixed units, except possibly unused requested edges. We account for all edges in those four triangles below as well.

**Contacts away from $w$.** For each fixed changed unit $J$ not containing $w$, at most one unit through $w$ shares an edge with $J$, by the outside vertex observation. A unit through $a$ can pack $ad_i$ for at most four indices by its degree at $a$. A unit through $s$ can pack $sv_i$ for at most one index because different $v_i$ are private vertices of units sharing $L$, hence pairwise nonadjacent. Thus the five fixed units exclude at most $5(4+1)=25$ indices in all.

**Contacts at $w$.** Every intersection edge with a fixed changed unit containing $w$ is incident with $w$. One such forbidden edge can be avoided together with the request. If two distinct such edges are present, their other ends with $w$ uniquely determine the unit $D$. There are at most three fixed changed units containing $w$ since $W$ is absent and $N,C$ are vertex-disjoint. Each fixed unit can use at most two originally unused edges through $w$ if it is a five-clique. In a four-clique the new packed face has only two edges at $w$. Two different shared edges must come from two different fixed units. Thus for this $w$ at most $\binom32\cdot 2^2=12$ units $D$ require two such avoidances. In each, two unused edges already hit $w$, so at most two of its incident edges were packed. A direct bound by this argument gives at most $2\cdot12$ indices at $a$ and $12$ at $s$. Moreover the total over both vertices is at most $24$. Indeed a fixed unit cannot contain both $s,a$ and there are only four fixed units other than $W$. The sum of the two numbers of pairs of fixed units is therefore at most three.

**Contacts with the inserted triangles.** Original exceptional edges are outside every unit. Originally packed spokes in the inserted triangles also belong to no variable unit. Each unused edge among $be,ru,\beta k$ corresponds to an absent fixed unit $C,N,B$ respectively. Count this edge instead of its absent unit in the remote-contact bound. It avoids $s,a$, so together with either $w$ it determines at most one unit, as required. The only other possible unused edge is $\alpha t$. A variable unit cannot contain this edge. For $w\ne\alpha$ this follows from the owner edge $sa$. For $w=\alpha$ the other vertex $d_i$ or $v_i$ of the variable request would need to be adjacent to $t$. The edge $td_i$ is absent because $s,d_i$ have unique common neighbor $v_i\ne t$, and $tv_i$ is absent by the private-parts fact for $U,V_i$.

We have excluded at most $23+25+24=72$ indices. At every remaining index each variable unit either needs to free one edge, or two incident edges. Their local changes preserve the counts in all these units. Now remove $X,T,Y_i,Z$ and the packed face in $U$, and insert

$$
sad_i,\quad \alpha xt,\quad sf_i v_i,\quad rbe,\quad ryu,\quad \beta gk.
$$

The demand $sad_i$ uses $sa$ in $X$ and $sd_i$ in $Y_i$, different from the page edges $\alpha x$ and $sf_i$. The other demand and its two pages similarly use distinct owner edges. The new edges involving $d_i,f_i,v_i$ cannot be among the fixed ones since these vertices lie outside $P$. All required residual edges have been freed. Six triangles replace five, contradicting maximality. Thus the asserted bound follows.
