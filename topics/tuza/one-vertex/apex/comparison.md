# Scope of the unused-vertex theorem

26 December 2026. This is a partial result on [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), with no claim of priority. The [proof](theorem.md) treats a specified packing in a graph with an unused vertex. It gives a cover containing every external base and one specified edge in each internal member.

## The transfer question

AI Math Experiments, [TUZA-29, 14 December](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md), proposes a matching reduction. In their notation let $F$ be a graph, $M$ a matching in it and $U$ disjoint from the endpoints of $M$. Put $R=F-M$, and let $x$ be a fresh vertex joined to $U$. One question is whether

$$
\tau(F+xU)\le 2\nu(R+xU)
$$

whenever $\nu(F)=\nu(R)$. A stronger target replaces the right side by $2\nu(R)$ if every maximum packing of $R$ uses every edge of $F[U]$.

[Theorem 1](theorem.md) gives both conclusions when $M$ is empty, $\nu(F+xU)=\nu(F)$ and some maximum packing of $F$ meets $U$ at least twice per triangle. The equality of packing numbers makes every induced edge compulsory. Otherwise one could append a triangle through $x$ to a maximum packing avoiding that edge. Compulsory edges alone are a different hypothesis, since an improvement could use several triangles at $x$.

The [earlier transfer note](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/proof/PivotPriceTest/transfer.md) treats arbitrary $M$ under a [full vertex cost condition](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/proof/PivotPriceTest/full.md). Some minimum triangle edge cover $C$ of $R$ must leave $F[U]-C$ with ordinary vertex cover number $\nu(R)$. Our proof does not impose this cost condition.

For an example with both contact types, take $U=\lbrace a,b,c,d,e,f\rbrace$. Let $F$ consist of the triangles $abc,adR,beR,afS$ and the edge $RS$, using $R,S$ here as vertex names. Join $x$ to $U$. The four listed triangles are edge-disjoint. Every triangle either uses one of the three bases $ad,be,af$, belongs to the four-clique on $x,a,b,c$, or is $abR$ or $aRS$. The last two share $aR$. To pack five triangles one would therefore have to use all three bases, one face of the four-clique, and one of these last two. With $abR$, the bases $ad,be$ must both be used with $x$, leaving no available face. With $aRS$, the bases $ad,af$ must both be used with $x$, repeating $xa$. Thus the packing is maximum, yet $\lbrace a,b\rbrace$ already covers every edge of $F[U]$ before any purchases. Its cost is at most two, below four.

## Earlier packing arguments

[AI Math Experiments, TUZA-29 C1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/C/common-tip.md) proves the half-cover bound for the common-tip contacts with an unpacked connector. Those are precisely our E contacts when applied to all external members with tip $x$. Their proof already uses isolated mates to control cycles. We must also cover P contacts, which have packed connectors and can occur on cycles mixed with E contacts.

The [C4 and C5 statements](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/C/statement.md) have different hypotheses. In the example above the four-clique on $x,a,b,c$ and the three external members form four edge-disjoint blocks, ruling out the hypothesis of C4. This is the only four-clique. After deleting its edges, the only triangles are $adR,beR,afS,aRS$. Only the first three pack together and $beR$ has no private page, ruling out the hypothesis of C5.

When there are only external members, the conclusion follows from the repository's [no-leg-hinge theorem](https://github.com/ProgramComputer/open-math-research/blob/31720312afce743631ba45d03e64dcc15652521e/topics/tuza/connections/packing-units/interactions/freehinges/argument.md). Each base has a page through $x$. A page with just one packed edge on a leg is impossible since together with the base page it would replace one member by two. The chosen page tips are all $x$, which is nonadjacent to each exterior vertex. Internal members instead have pages through $x$ on all three edges. The argument here allows both kinds of member, arbitrary incidences between them and arbitrary overlaps among the four-cliques at $x$.

I checked the linked repository and TUZA-29 notes and searched GitHub issues and repositories for “Tuza matching apex” and “Tuza compulsory edges”. Indexed searches included “Tuza packing compulsory apex triangle-covering”, “Tuza unused neighbors maximum packing vertex triangle conjecture”, “site:github.com TUZA-29 matching apex” and “site:x.com Tuza conjecture triangle apex”. I found no matching prior statement in those searches. Indexes can miss announcements. The coordinator also checked X directly in Chrome on 26 December 2026. Latest results for `"Tuza" ("apex" OR "unused vertex" OR "common tip" OR "compulsory edges") "packing"` showed no matches. The broader `"Tuza" ("triangle packing" OR "triangle cover" OR "49/20" OR "TUZA-29")` returned [a 24 December summary](https://x.com/YamiHoshi_x/status/2136117577063793090) pointing to [Shi's preprint](https://hexagonmath.org/2612.07236v1) and [Vuong's preprint](https://arxiv.org/abs/2612.12882). Their general factor estimates do not by themselves imply the factor two conclusion here. This is a limited search.
