# Independent review of the redirected cut and nonuniform pairs

25 December 2026. Agent-assisted mathematical and readability review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). The reviewer did not develop the submitted arguments. This review covers the [redirected cut](redirect.md), [reciprocal exchange and single preferred position](isolated.md), and [larger labels](blocks.md). The numerical check is separate from the proof. No Lean or Rocq verification.

## Verdict and scope

**Pass.** Fix a maximum packing of $k$ triangles in a finite simple graph. Choose $r$ exceptional owners of type 3 and let $m$ count all other exceptional owners. Include every pair demand between the chosen owners. Suppose we can retain two marked positions at every chosen owner, including all its positions used in pair demands, with the opposite spokes of all retained positions pairwise distinct. The three arguments together prove

$$
\tau(G)\le 2k+m.
$$

Thus the bound gives Tuza’s inequality when $m=0$ under this retention hypothesis. Unretained spokes may repeat or be unused. The exchange excluding a pair of nonuniform owners holds even without the retention hypothesis. The argument does not establish the retention hypothesis for arbitrary packings or handle the general conjecture.

I used the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md), [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md), [first and second pair exchanges](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md) and [reciprocal exchange](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/two-cycle.md). All use the same residual graph $R$, obtained by deleting the edges of **all** exceptional owners. Every triangle of $R$ lies in a packing unit. Every edge of a chosen owner has its tip as its unique common neighbor in $R$.

## 1. Why two nonuniform owners cannot meet in a demand

The second pair exchange forces a single connector at a nonuniform owner. One endpoint belongs to the owner and the other lies outside, leaving exactly two possible demands there. Thus for owners $X=sab,Y=scd$ with demand $sac$ the other demands must be $acb,acd$. The edges $cb,ad$ belong to chosen owners $W=cbg,Z=adf$. Edge-disjointness separates $s,a,b,c,d$. Neither new edge is in $X$ or $Y$, and the new edges are disjoint, so we have four different owners.

Write $t,u,w,v$ for the tips of $X,Y,W,Z$, respectively. I checked the following prerequisites of the reciprocal exchange without assuming that any particular localization witnesses had been chosen.

* The first pair exchange on $sac$ puts $bt,du$ in distinct four-cliques opposite the same shared edge. Their private vertices $t,u$ are distinct and nonadjacent in $R$. Applying the same exchange to $acd$ puts $su,fv$ in distinct four-cliques $U,A$ opposite a shared edge $L$. The demand $acb$ puts $st,gw$ in $V,B$ opposite $M$.
* The units $U,V$ differ since $tu$ is absent in $R$. As both contain $s$, their opposite edges $L,M$ differ. Neither includes $t$. Every endpoint of $L$ or $M$ is an $R$-neighbor of $s$, so none is $a,b$ or adjacent to $a,b$ in $R$ by uniqueness of the tip at $sa,sb$. Consequently $A,B$ avoid $a,b$. No unit through $a$ or $b$ shares an edge with $A$ or $B$, since it misses both endpoints of each label and the opposite edges $fv,gw$ are packed.
* Neither $A$ nor $B$ contains $s$, since that would give three common vertices with $U$ or $V$. If $A=B$, the $R$-neighbors of $s$ in it would be exactly the endpoints of $L$ and also exactly the endpoints of $M$. This uses the exclusion of edges between the private parts of two units sharing an edge. Hence $A\ne B$.
* The tips needed at $a$ and $b$ are distinct. If $t=v$, it is a common neighbor of $s,d$ in $R$, forcing $t=u$. If $t=w$, apply the same argument to $s,c$. These checks also follow from [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) on $sad,scb$.

The five triangles $sad,scb,abt,afv,bgw$ now use distinct old owner edges. The required edges in $R$ are the incident pairs $at,av$ and $bt,bw$, plus $fv,gw$. Units at $a,b$ are separated by the unique common neighbor property. Each pair can be freed with the incident-pair rule of the pair proof. Only $A,B$ remain. If these share an edge, it meets at least one required spoke because $L\ne M$. In that unit omit the common vertex of this edge and its spoke, and avoid the other spoke in the other unit. The unchanged units cannot interfere, since shared edges are unused initially. This retains the unit counts while replacing four packed triangles by five. The contradiction proves the exclusion.

## 2. Local costs and the common-label conditioning

Paying all edges of the other exceptional owners leaves just unit triangles, chosen owners and their pages, pair demands, and three-owner demands. Equal-bit purchases meet every three-owner demand and cover monochromatic owners and their pages. A split owner is covered with its pages by any purchased position and its opposite spoke. With preferred edge $ab$ and second retained edge $bx$, the unique equal-bit position is $bx$ precisely in the omission case. The other splits have different bits at $b,x$ and request the spoke opposite $ab$. Buying $ab$ then works even when the unique equal-bit position is $ax$. Ordinary owners buy a separate spoke in the one unretained split.

At a fixed packed face each slot has a different owner. Such an owner meets the unit only at the endpoint of its spoke and its tip belongs to the face. If two owners shared an outside vertex, their endpoints on the face would differ by edge-disjointness. For distinct tips, the outside vertex and the two tips form an $R$-triangle on a packed edge of that face. This contradicts uniqueness of the unit containing that packed edge. For equal tips, the outside vertex and the two endpoints make a pair demand with equal tips, impossible by the first exchange. Thus the other two vertices of each owner supply independent private bits conditional on the face bits. Each preferred request fixes one of those bits. Each ordinary request fixes both.

The charge probabilities for three slots in order of increasing preferred count are $5/32,1/4,3/8,1/2$. For two slots they are $1/16,1/8,1/4$. The assigned costs $1/6$ per preferred slot and $5/96$ per ordinary slot suffice. A four-clique can meet its triangles and a selected request by the opposite pair, adding a second request at cost one. Three requests are met by buying the packed face. A five-clique has only ordinary slots. With neither face charged, at most two requested edges fit inside parts of sizes three and two. With one charged face, buy its edges and the edge on the remaining two vertices, adding one further requested edge if necessary. With both charged, buy both packed faces. The unused edges have no triangle. These rules give the unit budget of two per packed face plus the charges.

At a label $pq$, distinct retained spokes give distinct units. Every outside vertex of an owner with a slot in one of these units lies outside all the others. Indeed, if it were private to another unit, its edge to the owner's face vertex would either lie in $R$ or have both $p,q$ as common neighbors in $R$. Both are impossible. This applies to **every** slot on the face, including a slot with a different label.

The preferred requests of the fixed label are thus independent fair comparisons of the private bits at $x_i$ with exposed bits at $b_i$. For a fixed $i$, exposing all bits except $x_j$ for $j\ne i$ determines the entire request pattern at its face. The remaining request indicators of the label still have a uniform joint distribution. Hence prescribing the whole preferred request set $S$ has the same effect locally as prescribing the indicator at $i$ alone. We do not need independence of the request patterns of different units.

## 3. Duplicate savings and the stronger two-position estimate

Conditional on $S$, each requesting preferred slot has selection probability at least $1/2$. With two other requests possible, their probabilities are at most $1/2$ and the local comparisons above give independence. Even a tie with one other request leaves probability at least $1/2$ of selection. Thus the expected number of duplicate purchases saved is at least $(|S|/2-1)_+$. For $|S|=2$ the probability neither unit has two extra requests is at least $1/2$ by a union bound. The independent tie choices then select both with probability at least $1/4$. Summing these lower bounds by request count gives the stated $D_h$.

For the sharper $h=2$ estimate, condition on both requests. Replace each $x_i$ bit by the complement of its $b_i$ bit. The remaining bits are still uniform, since every assignment has one extension. Each competitor is bounded above by a comparison of one face bit and one private outside bit. If that face bit was replaced, the two resulting outside bits are distinct by disjointness of private pairs. An unchanged comparison still uses a face vertex. Two comparisons across the two units are independent on different unordered pairs of bits. On the same unordered pair they must have the same parity, since only a changed comparison has two outside endpoints. Their covariance is nonnegative.

If $J_i$ counts the upper indicators, the selection probability given the bits is at least $1-J_i/2\ge0$. Using independent tie choices, the product of the bounds applies to selecting both. Nonnegative cross covariances and $\mathbb E[J_i]\le1$ give conditional probability at least $1/4$. Both requests occur with probability $1/4$, yielding $1/16$ in expected savings at this label.

## 4. Omissions and cancellations

With no nonuniform neighbors, omitting at most one position per label protects every incident pair demand. Conditional on the preferred endpoint bits, each crossing preferred edge is independently eligible with probability $1/2$. Choosing one omission whenever possible gives an expected saving of $1-\mathbb E[2^{-C}]$ for $C$ crossing edges. I verified the forest and single-cycle calculations and the four-clique minus one edge count. The separate checker obtains the same minima by enumerating simple graphs and combining components.

With nonuniform neighbors, an omission must also have all nonuniform partner edges uncut. For one preferred position, they attach distinct leaves to its endpoints. The required crossing, uncut partners, and second retained position being uncut have joint probability $2^{-2-j_i}$. The same-label argument keeps $x_i$ outside this tree, since all pair positions are retained.

For a conflict between $ab$ and $ac$, the connector $bc$ is in $R$. No partner leaf can belong to $a,b,c$. A leaf common to both sides would use the same nonuniform position twice at $a$, put a single edge both in an owner and in $R$, or give a demand through $bc$ between two nonuniform owners. All are impossible. The combined graph is again a tree, and both private bits are outside it and distinct. This proves independence for **conflicts**. Restoring one position for each uncovered conflict costs at most one per attempted conflict. Subtracting the products for every pair of attempts is conservative even when events for nonconflicting pairs are dependent.

For $h=1$ I also checked the cancellation argument. For a demand $abd$ with connector $ad$ and other owner $bdz$, use the units $U=\lbrace x,t,p,q\rbrace$ and $V=\lbrace z,v,p,q\rbrace$. The vertex $d$ cannot equal $x$ by owner edge-disjointness, $t$ since $bd$ is outside $R$, or $p,q$ since $dz$ is outside $R$. If a different slot owner at $U$ contained $d$, its face vertex could not be $x$, since $axd$ would contradict uniformity. A face vertex $t$ would force tip $a$ by the common neighbor on $dt$. A face vertex $p$ or $q$ would force tip $v$. Both possible tips lie outside $U$. The argument works with $a,b$ exchanged.

Thus a cancellation at $X$ conditions on no outside bits of the other slot owners at that face. The original competitors retain their independent distribution. In a full face exactly one other original request occurs with probability at least $3/8$. Removing one of two requests releases the charge. Splitting it into halves for eligible cancellations cannot overcount it. In smaller faces the original slack covers $3/128$ per preferred slot, sufficient even with two such slots. The cancellation replaces a crossing edge by a separately bought spoke at equal cost and leaves all partner edges purchased. The ordinary omission and cancellation cases use different split patterns. With a common random priority order, deleting requests cannot displace an originally selected surviving request. Canceled requests belong only to labels with a single preferred position, where no duplicate savings were used.

## 5. Global accounting and arithmetic

Above the unit budget $2(k-r-m)$ and the other exceptional owners' $3m$, each ordinary owner costs at most $2-7/48$ and each preferred owner at most $2+7/32$ before savings. Each nonuniform owner has exactly two demands and each meets a uniform owner. Assigning $7/96$ per such demand spends its allowance exactly once. At one preferred position the margins for one and two partners are $1/384$ and $1/768$. Three or more partners suffice by their allowances alone.

For the larger labels, increasing any of at most four probabilities increases the omission bound $B$ since the sum of the others is at most $3/4$. At fixed total degree, balancing a pair fixes their probability product and decreases their sum, whose coefficient is positive. The resulting lower bounds are valid even if that balanced tuple cannot be attained as the smallest degrees. For $h\ge6$, $j=1$ the separate five-edge bound applies, and for $j\ge10$ the allowances suffice at every label. The independently computed minimum margins for $h=2,3,4,5,\ge6$ are respectively

$$
1/192,\quad 0,\quad 5/192,\quad 1/384,\quad 43/3072.
$$

The zero at $h=j=3$ is genuine for this estimate. With one partner at each position, the omission bound is $3/8-3/64=21/64$ and the allowances total $14/64$, exactly the required $35/64$.

Omissions save exceptional edges. Duplicate savings count repeated purchases of a residual edge only among selected units. The charge reductions use the original allocation and the requests that remain after cancellations. These accounts are compatible even if separately bought spokes coincide with unit purchases, since one may charge them separately. Linearity of expectation now gives $2(k-r-m)+3m+2r=2k+m$. Some realization meets the bound.

## Readability and reproduction

The three notes explain the main decisions and the role of the second retained position. A combined statement near the start would help readers see how the cases fit together. I recommend defining a slot as a retained position before the cut, distinguishing it from an actual request, and explaining that duplicate savings are estimated on the original requests before any cancellations. For the two-position argument, using an explicit bit function when comparing vertices would separate vertex identities from bit equalities. These are presentation suggestions. I found no unresolved mathematical objections.

Use Python 3.10 or later with assertions enabled and the standard library. I ran the following checks with Python 3.13.5. From this directory run

```sh
python3 -B isolated-check.py | diff -u isolated-check.log -
python3 -B block-check.py | diff -u block-check.log -
```

Both comparisons produced no differences. The [independent checker](isolated-check.py) tests 81 unit purchase requirements, 216 conditional face distributions, 196 pairs of comparison types and 30 conditional stars. It enumerates all graphs needed for the five omission minima, sums duplicate savings by request count, and checks every sorted degree tuple within the indicated sum caps without relying on the balancing reduction. See the [independent log](isolated-check.log). These finite tests check local arithmetic. The geometric and unbounded arguments are in the written proof and review.

## Integration notes

The combined statement, slot definition and order of the savings estimates now appear at the start of the [proof](redirect.md). The [larger-label calculation](blocks.md) names the bit function explicitly.
