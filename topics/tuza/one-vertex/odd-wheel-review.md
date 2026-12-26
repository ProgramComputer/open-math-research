# Independent review of the odd-wheel theorem

26 December 2026. Agent-assisted mathematical and readability review of *When one vertex meets every odd wheel*, SHA-256
`6d657aeb23d52ba7d1552eea805c288b4ac41b003f5f6a0a44538ba436be0559`. I also reviewed the companion draft and checked the alternating path argument used here.

**Verdict.** Theorem 1 follows for finite simple graphs in which deleting one vertex leaves all open neighborhoods bipartite. I found no gap. The theorem proves a special case of Tuza's inequality. For example, deleting any vertex from $K_5$ leaves the odd wheel $K_4$, so this argument does not settle the unrestricted conjecture. The review concerns the mathematical text. There is no Lean or Rocq claim or priority assessment.

## Sources and scope

I checked the [journal text](https://www.academia.edu/54638779/Small_Edge_Sets_Meeting_all_Triangles_of_a_Graph) of [Aparna Lakshmanan, Bujtás and Tuza](https://doi.org/10.1007/s00373-011-1048-8). Their unnumbered conjecture in §1, p. 382, counts pairwise edge-disjoint triangles and edges hitting every triangle, as in this draft. Their Proposition 2 and Theorem 3, §2, p. 384, justify the comparison with the case of no odd wheel. The distinction between induced and arbitrary wheels does not change the hypothesis on $G-z$. A shortest odd cycle in a neighborhood has no chord, and a triangle in the neighborhood counts as an odd cycle. Thus an arbitrary odd wheel there yields an induced odd wheel in the graph. The same paper identifies the Eger statement (1981, published 1984, p. 888) and [Tuza's 1990 paper](https://doi.org/10.1007/BF01787705) as references 16 and 18. I used the coauthored restatement for the exact conjecture.

## Verification of the reductions

**First minimum.** Removing vertices or edges away from $z$ preserves local bipartiteness there. Deleting a spoke also preserves the hypothesis. After showing that every spoke exists, any maximum matching leaving $w$ unmatched admits the extra triangle $xwz$, whose only edge outside $x$ is $wz$. A perfect matching forces even degree in $H$. In degree two, its one edge $yt$ hits the only triangle through $x$ avoiding $z$. This validates Lemma 2, including the degree lower bound.

**Creation of the instance.** The cover in Lemma 3 hits every triangle at $x$ independently of the matching payments. Equality therefore forces a one-unit increase in $\tau$ on restoring each matching edge. Taking $y$ as the distinguished endpoint, the exchanged triangle $xyz$ uses only $yz$ outside $x$, and this spoke has been deleted in the exchanged remainder. The same argument works with $t$ distinguished. The cover number drops by at most one after deleting that spoke. The smaller-order bound forces the packing number back up to $\nu(R)$. Both endpoints retain at least two neighbors away from $z$, and the graph with the matching edge restored is a subgraph of $G-x$.

**Perfect case.** Here $T=T^+-t$. Every edge of a perfect matching of $T$ meets the side opposite $t$ exactly once, and every vertex on that side occurs this way, even if $T^+$ is disconnected. Consequently the chosen cover of $T^+$ costs exactly $|M|$. Both endpoint exchanges remain valid in Lemma 4. By the second minimum each endpoint of each matching edge loses all its neighbors away from $z$ when $y$ and $M$ are removed. This excludes edges from the component to $t$ and extra edges inside the component. Every triangle lost on deletion uses either a matched edge or $yz$, including $ytz$ after restoration. The nonempty-neighborhood condition gives $1+|M|\le2|M|$.

**Deficient case.** The extension by $ywz$ would contradict (1) if the matching size did not increase. Adding one vertex increases the size by at most one, so deleting the matched edge at $t$ exposes an eligible $w$. For Lemma 5 write $F$ for either of the displayed remainders and $J$ for its corresponding starting graph. The order bound and the packing extension force

$$
2\nu(J)=\tau(J)\le\tau(F)+2(r+1)
\le2\nu(F)+2(r+1)\le2\nu(J).
$$

The two remainders have equal packing numbers because the starting graphs do. In the first reduction $yz$ is absent and the vertex cover of $T^+$ hits all triangles at $y$ via incident edges. A cover of $B+wt$ of size $\tau(B)$ would therefore save one edge. This proves the required strict increase. The graph $B+wt$ is contained in $R$ and $B$ retains all spokes. The second minimum applies with $w$ distinguished. Since $M$ avoids $w$, only $y$ and $t$ were lost from its neighborhood away from $z$.

**Conclusion.** Two candidates $w_1,w_2$ would allow two packed triangles sharing only $z$, while all triangles at those vertices use $yz$ or $tz$ because $yt$ is absent. Thus only one candidate exists. All neighbors of $t$ in $T^+$ lie on a common side. The alternating search in the companion Lemma 9 includes all always-matched vertices on that side in a single minimum cover of $T$. The edge $wt$ handles both the exceptional new triangle and $wtz$. No packed edge outside the deleted pair survives removal of $M$, so the last cost comparison is valid.

## Readability and examples

The two stages of minimality are well separated. I recommend defining a spoke exclusively as an edge incident to $z$, calling the edges from $x$ to the link cover simply edges, and stating $T=T^+-t$ explicitly. In the final argument name $yz$ as the edge that covers $ytz$. A short proof of the simultaneous cover property would make the paper self-contained if published separately. These are expository suggestions.

Two examples explain why the companion results have different scopes.

* Join a pair of adjacent vertices to every vertex of a five-cycle. Taking one of the pair as $z$ and the other as the independent set satisfies the companion hypothesis. Deleting either leaves a five-wheel. Deleting any cycle vertex leaves a $K_4$.
* Take $H$ on the residues modulo seven with differences $\pm1,\pm2$ as edges and add a universal vertex $z$. Each neighborhood in $H$ is a four-vertex path, in the order $-2,-1,1,2$ relative to its center. Each vertex lies in three triangles, so $H$ has seven triangles. An independent triangle transversal would meet each exactly once, forcing $3|S|=7$. Deleting any vertex other than $z$ leaves a triangle of $H$ and hence a $K_4$ with $z$. Thus the odd-wheel result applies but the companion hypothesis fails for every choice of deleted vertex.

## Response after review

Reserved “spoke” for an edge at $z$, stated the relationship between the links and identified the payment for the new triangle through $z$. The two proofs are provided together, with the alternating path argument in the companion proof. Both examples are in the source comparison. The hash above identifies the draft before these clarifications and Markdown formatting.
