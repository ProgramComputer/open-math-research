# A cut with independent requests in each packed face

Proposed proof, 25 December 2026. Toward [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). [Agent-assisted review](pair-review.md) passed. No formal verification.

Fix a maximum packing of size $k$ in a finite simple graph. Form the units, exceptional owners and residual graph $R$ as in [the unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md). Choose $r$ type 3 exceptional owners, so each has a tip joined by spokes in $R$ to its three vertices. Let $m$ be the number of other exceptional owners. Suppose no triangle uses exactly two edges from distinct chosen owners and a third edge in $R$. Any number of triangles with edges from three chosen owners is permitted.

**Claim.** The cover number satisfies $\tau\le 2k+m-3r/170$. In particular the factor two holds strictly when $m=0$ and $r>0$ under these assumptions.

Mark each position in each chosen owner if the opposite spoke belongs to a packed triangle in a unit. Write $n_i$ for the number of owners with $i$ marks. Every chosen owner has at least one mark, as otherwise it and its three unused spokes would themselves form a unit. Put $h=n_1+2n_2+3n_3$, so $r=n_1+n_2+n_3$.

We use two covers. In both pay three edges per other exceptional owner. This hits all triangles meeting them. Our assumptions leave only the triangles in $R$, owners and their pages, and three-owner triangles.

## The existing deterministic cover

Use [the localization and pair payment rule](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/triples.md). Buy all marked positions of chosen owners. Each three-owner triangle contains at least two marks. For each chosen owner make one request for a spoke opposite a purchased mark. The opposite pair hits that owner's pages as well as the owner. Unit covers can honor all requests at extra cost at most $r/2$ over twice their number of packed faces. Thus

$$
\tau-2k-m\le h-3r/2.
$$

## The cut cover

Give every vertex an independent fair bit. In each chosen owner buy all edges whose endpoints agree. This settles all three-owner triangles. For a monochromatic owner all pages are met. For a split owner the unique purchased edge and its opposite spoke hit the owner and all pages. Buy the spoke separately when it is unused. When packed, request it at its unit. The expected number of chosen owner edges bought is $3r/2$. The expected number of separately purchased spokes, counting repetitions, is $(3r-h)/4$, because each unmarked position is uniquely bought with probability $1/4$.

**Independence inside one packed face.** Fix a packed triangle $F$ in a unit $U$. Consider all marks having their opposite spoke in $F$. Each comes from a different owner. Such an owner $X$ meets $U$ exactly in one vertex $x$, and its tip $t$ lies in $F$ with $x$. Indeed no two vertices of $X$ are adjacent in $R$. For two such owners $X,Y$ with vertices $x,y$ and tips $t,s$, their two-element sets outside $U$ are disjoint. If they shared an outside vertex $z$, we would have $x\ne y$ by edge-disjointness. For $t\ne s$, the triangle $zts$ in $R$ would lie in a unit by the unit lemma. Its packed edge $ts$ belongs only to $U$, a contradiction. For $t=s$, the triangle $zxy$ is a forbidden pair demand, since $xy$ lies in $R$. In fact the [first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange) rules out this last case even if pair demands are allowed. Conditional on the bits on $F$, each request now requires its two private bits to be opposite the bit at its vertex in $F$. The events are independent with probability $1/4$.

Charge one extra payment per packed face with requests on at least two distinct edges. In a four-clique with no charge buy opposite edges including the requested one if present. If charged, buy the packed triangle. In a five-clique with neither face charged honor up to two requests by splitting into a triple and a pair with the requests internal. With both faces charged, buy both packed faces. With just one face charged, buy that triangle and the edge on the remaining two vertices, then add any request of the other face at cost at most one. These rules pay every triangle of $R$ and every request.

If $a,b,c$ are the numbers of available marks requesting the three edges of a face, set $N=a+b+c$ and $u=3/4$. Independence gives the probability of a charge as

$$
1-u^{N-a}-u^{N-b}-u^{N-c}+2u^N\le 5N/72.
$$

The expression is one minus the probability that requests use at most one of the edges, by inclusion and exclusion. For $N\ge15$ use one as an upper bound. For $1\le N\le14$ the [short rational check](fee.py) tests every sorted triple. The maximum ratio is $80771/1179648$ at $(3,3,3)$. At $N=0$ both sides vanish.

Adding the costs gives

$$
\tau-2k-m\le -2r+3r/2+(3r-h)/4+5h/72=(18r-13h)/72.
$$

Multiply the first upper bound by 13, the second by 72, add and divide by 85. This proves the claim.
