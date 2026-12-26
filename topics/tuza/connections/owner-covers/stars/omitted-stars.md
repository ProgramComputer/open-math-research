# Choosing simultaneous omissions with a graph of labels

Partial result, 25 December 2026. No formal verification. Uses [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) and [the reciprocal exclusion](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/two-cycle.md). This criterion allows arbitrary label multiplicities and cycles. The remaining hypothesis is a matching inequality depending on the purchases.

## Statement

Use [the setup](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/README.md) for $r$ chosen type 3 exceptional owners, $m$ other exceptional owners and packing size $k$. Choose one localization witness per demand. In the third case draw both arrows from the indicated positions to their corresponding auxiliary positions. Their endpoints have identical labels at distinct units. A pair demand always has the first kind of witness.

In every four-clique unit buy one opposite pair, and in every five-clique unit buy a triple and its complementary pair, including a perfect matching of the unused four-cycle. Thus two incident unused edges there always include one purchased edge. Protect every label bought at a five-clique. Let $C$ be the union of the unit purchases, and start with $d=2(k-r-m)-|C|$, the number of duplicate payments saved.

Choose any subset of the $r$ owners and for each of them specify one position as its anchor. Let $B$ be the set of opposite spokes of these anchors not already in $C$. In the graph below use **all** positions other than the anchor at each anchored owner. Use no positions of unanchored owners. The latter will simply buy all their edges.

Give each position without a label its own private symbol. Keep the labels of all other positions, regardless of their roles in the selected witnesses. For each anchored owner, if neither of its two other positions has a protected label, add one edge joining their symbols. Keep track of the owner and which position corresponds to each endpoint. Denote the resulting multigraph by $J$, using only the incident vertices. The symbols on the two positions are different since units containing two different vertices of one owner cannot share an edge. Arbitrary repetitions across owners are allowed.

Let $s(J)$ be the largest number of vertices covered by disjoint stars having one or two leaves. Then

$$
\tau(G)\le 2k+m+r-d+|B|-s(J).
$$

In particular, $s(J)+d\ge r+m+|B|$ suffices for Tuza's inequality. The hypothesis is testable in polynomial time for a fixed packing and set of purchases. This does not establish that such choices always exist.

## Why the omissions cannot expose a demand

Choose a maximum family of the stated stars in $J$. Each of their vertices will supply one omitted position. At a leaf omit the position on its star edge at the leaf end. At a one-leaf center omit the other end of the same edge. At a two-leaf center the two positions there have at most one arrow between them, by reciprocal exclusion. Omit a position with **no arrow to the other one**. This rule also works if there is no arrow. All other chosen-owner positions are purchased.

An anchor and its opposite spoke are both purchased in the resulting set. Hence each anchored owner and all its pages are met. All other exceptional owners have their entire edge sets purchased. The units settle $R$. It remains to check the demands.

At most one position with a given symbol is omitted. This settles pair demands and the first localization case. The second case has at least one protected label. Suppose a third-case demand were missed. Its central owner $X$ supplies the position other than the two indicated ones. That central position is omitted, so $X$ is anchored. Its other two positions are precisely the two auxiliary positions for this demand. One of these is the anchor. Call the other $q$. The edge of $X$ in $J$ belongs to one of the stars, since it supplied the omitted central position.

If $q$ was omitted as well, the indicated position with the same label as $q$ cannot have been omitted. Otherwise the omitted central position is at a leaf of a two-leaf star and $q$ lies at the center. The only omission at that center is the position $p$ on its other star edge. A missed demand would need $p$ as the indicated position corresponding to $q$, so would force $p\to q$. The center choice excludes this arrow. This treats every demand.

The original unit purchases cost $2(k-r-m)-d$, the extra spokes cost $|B|$, and the exceptional owners cost $3m+3r-s(J)$. Summing proves the claim.

## Counting the omissions

[Lemma 1 of the five-position argument](five.md#4-counting-the-lost-vertices) computes the deficiency, also allowing shared singleton choices. Take the set of resources empty to recover the formula for stars alone.

Use $N(S)$ for the union of the neighborhoods of all members of $S$. For an algorithm, allow all sets in that maximum. Indeed removing the vertices in $S\cap N(S)$ leaves an independent subset whose neighborhood loses at least that many vertices and whose resource set can only shrink. This cannot lower the deficiency. Take one left copy of each vertex, two right copies of each vertex, and a right vertex per resource. Join a left copy to both copies of each neighbor and to its available resources. The maximum deficiency is the number of unmatched left vertices in a maximum bipartite matching, by Hall’s theorem. This computes the optimum number of covered vertices in polynomial time. It is a statement about cardinality. The proof of Lemma 1 also gives an algorithm to find the stars themselves by improving along the indicated paths until the deficiency bound is met.
