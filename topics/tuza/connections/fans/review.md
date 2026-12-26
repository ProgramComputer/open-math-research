# Independent review of the fan arguments

26 December 2026. Agent-assisted mathematical and readability review. I reconstructed the argument from triangle packings and edge covers. This review concerns written proofs. No Lean or Rocq verification is claimed.

## Scope and sources

Zsolt Tuza's [1990 paper](https://doi.org/10.1007/BF01787705) concerns all finite simple graphs. The publisher's page was unavailable during this review. I checked his statement directly in the later paper by S. Aparna Lakshmanan, Cs. Bujtás and Zs. Tuza, [*Small Edge Sets Meeting all Triangles of a Graph*](https://doi.org/10.1007/s00373-011-1048-8), §1, unnumbered Conjecture, printed p. 382 ([accessible text](https://www.academia.edu/54638779/Small_Edge_Sets_Meeting_all_Triangles_of_a_Graph)). Taking the parameter there to be the maximum packing size gives $\tau\le 2\nu$. Conversely this inequality gives the stated cover whenever the packing size is at most the parameter. Both definitions concern edges. The additional hypothesis here is an independent vertex set $S$ meeting every triangle.

I compared the setup with Vamshi Jandhyala, [Hexagon 2612.03499v1](https://hexagonmath.org/pdf/2612.03499v1#page=2), Theorem 1.1, §§2–3 and §7. His hypothesis at each vertex outside $S$ is a list of size at most four **or** at most three incident base edges lying in multiple triangles. His equation (1) and Lemmas 2.1–2.2, 3.1–3.5 give the translation, fan and conflict graph used here. His [question on p. 16](https://hexagonmath.org/pdf/2612.03499v1#page=16) concerns the gain in equation (2). Buying an originally missing spoke can give a cover outside the family used to derive that gain.

## Checking [the two sufficient conditions](fans.md)

**Translation and one-step bound.** Each triangle has exactly one vertex in $S$. Two triangles with the same base edge conflict, as do two with the same color and a common base endpoint. These exhaust the ways to share an edge. Given omitted spoke sets $W_x$, the forced base edges are exactly those whose endpoints omit a common color. For Theorem 1, releasing both used spokes of each edge in $D$ saves $2|D|$ distinct spokes. Each additional forced base edge contributes to at least one $q_i$. To bound a single $q_i$, recolor only the matching $D_i$. Its endpoints and the vertices originally missing $i$ are disjoint. The recoloring keeps every edge of $D_i$ in $D$ and adds all $q_i$ edges. Losses can occur only on other edges of $D$ at these endpoints. Summing the upper bounds on these losses counts each ordered pair of distinct incident edges of $D$ once. This proves both inequalities even if some new base edge was counted for several colors.

**Fan exchange in Lemma 3.** First-insertion times give a fan with distinct edge colors. The predecessor color is missing at the center when needed and at the untouched outer endpoint. At an uncolored base edge the fans at its ends cannot share a vertex, by triangle-freeness. This justifies the augmentation test. At an isolated edge of $D$, the first additional reachable color beyond its edge color would permit an immediate increase in $|D|$.

For the exchange with a small star, cutting the fan at its last original $D$ edge is valid. The replacement initial color is missing at the center, so differs from each retained edge color. At a nonfinal step the next edge must enter $D$. The only possible loss is the other edge of the current star. Maximality of $|D|$ forces this precise exchange and excludes any other gains, so the next unused edge beyond the new star stays outside $D$. If the center changes, its two possible locations exchange degrees one and two. Losing the old leaf and adding a new neighbor of previous degree $h$ therefore changes the square sum by

$$
-1+(h+1)^2-h^2=2h.
$$

The new neighbor cannot equal the lost leaf. At the first step this would reuse an original $D$ edge or create a triangle. Later it would repeat a fan neighbor. Thus $h=0$ until the final step. The isolated edge at the opposite end of the conflict stays separate. Its simultaneous recoloring in the final step gives $h=1$, a contradiction. If both components were isolated edges there could have been no loss at all.

**Cover cost and path count.** In Lemma 4 an inactive vertex of $P$ has no omitted spoke, which eliminates all incident base-edge costs. A charged edge outside $D$ and outside the induced conflicts uses a distinct reachable color at its assigned active end. At that end the $d_x$ colors on $D$ are already reserved. The number of $D$ edges from $Q$ to light vertices is $c-2p-r$. Adding $p$ internal edges, $2|I\cap P|$ edges at active vertices in $P$, and $l_0/2$ isolated edges yields the claimed upper bound. Subtracting the active degree sum and adding the inactive spoke costs leaves the expression in Lemma 4.

[Brooks's theorem](https://doi.org/10.1017/S030500410002168X) applies componentwise since the conflict graph is subcubic and triangle-free. Paths and cycles admit three colors directly. In Proposition 5 the second choice of independent set loses at most $|Z|$ in total because the deleted vertices on isolated edges and on small stars are disjoint. The upper threshold for the first choice minus the lower threshold for the second equals $2(c+2p+2r-2\beta-k)$. This proves the overlap condition. In §8 each path of $j$ vertices contributes $-2j+2(j-1)+\lceil j/2\rceil+2a$. For $a=0$ the one-vertex case would be a small-star center. The sole negative case is $j=2$, with a distinct light endpoint at each end. Its contribution is $-1$. This verifies Theorem 2 and identifies the exact deficit left by this count.

## Checking [the fifth color](five.md)

**Two choices of the independent set.** I checked Staton’s bound in the [unnumbered corollary on p. 1 of Heckman and Thomas](https://thomas.math.gatech.edu/PAP/514.pdf#page=1), [their published abstract](https://doi.org/10.1016/S0012-365X(00)00242-9) and [Staton’s 1979 paper](https://doi.org/10.1090/S0002-9947-1979-0546922-6) ([author’s copy](https://www.researchgate.net/publication/265162736_Some_Ramsey-Type_Numbers_and_the_Independence_Ratio)). The corollary applies to every induced subgraph of $B$ because it assumes triangle-freeness and maximum degree *at most* three.

Subtracting the target (1) from the two lower bounds and multiplying by 14 gives

$$
s+k-2l_0+5(c-\beta)+4m-4e_1,
$$

$$
s-14k+7l_0-14a_2-5b_2-14e_2+14m.
$$

These give (2) and (3). In comparing the thresholds the available $9s/14$ covers $5b_2/7-b_2/2$ since $b_2\le3s$. This proves the sufficiency of (4). The two sets $P_1$ can differ. The common parameters are unchanged because each moved vertex has both degrees two, and $m$ counts a fixed edge set. A single estimate attaining its own target suffices for a cover.

**Available amount and isolated-edge contacts.** In Lemma 7 a vertex of $Q_0$ has $d_x\ge2$ and $b_x\le1$. Its net contribution after subtracting $2\beta_\ast$ is at least $1/2$. A path of independence number $t$ in $D[C]$ has net contribution $5t/2-4+4u$ with the incident edges to $Q_0$ included. The only possible negative term is a pair as defined in §3. Keeping this pair outside $Q_\ast$ leaves $5/2$ available for its conflicts.

In Lemma 8 each contact color is determined by its isolated edge. The outer-edge and middle-edge recolorings start separately at the same optimum. In either experiment a contacted isolated edge is recolored once even if both endpoints participate. Each contact of the relevant type enters $D$, and every recolored edge remains in $D$. The first experiment permits at most one loss. In the second, two gains would force exactly two losses. The two middle degrees would still sum to four, so their squares would sum to at least eight. The two outer leaves would cost two in total while the isolated-edge endpoints would contribute at least six extra units. This contradicts the second tie-break. Thus each experiment permits at most one contact.

**Coordination in Lemma 9.** Charging per edge can count a deleted vertex repeatedly, always in the safe direction. After paying for isolated-edge contacts, an ordinary pair can afford $1/2$ per remaining incidence and a forced pair can afford $5/4$. A balanced pair has exactly $1/2$ left. Each member has one remaining conflict edge. The edges linking the two members form a perfect matching on the balanced members, and the internal conflicts form a second matching. This proves the decomposition into alternating paths and even cycles.

An alternating choice on a path lets us decide which end to expose in each estimate. When both exterior vertices can belong to $Q$, the path costs two exactly when both do belong to $Q$ in that estimate. Otherwise exposing a permanently excluded vertex costs at most $1/2$ over both estimates. Different paths can share exterior vertices, but use disjoint exterior incidences. Linearity of expectation suffices. The product of probabilities is used only for independent choices or deterministic states. A repeated exterior ordinary vertex costs two in expectation against allocation one, and a repeated forced vertex costs three against allocation $5/2$. A path with one pair would form a triangle with a repeated exterior vertex. At least two pairs therefore contribute to the reserve in both cases. The minimum deterministic cost is at most the expectation.

**Mixed hypothesis.** Each edge inserting a used color and each conflict edge has at least two common colors. At a fixed vertex these two collections are disjoint and distinct insertions have distinct carrying edges. At a vertex with a larger list and degree at most three in $H_2$, this gives $d_x+b_x\le3$. Such a vertex cannot be in $C$ and has at most one conflict if its $D$-degree is at least two. Paying for one missing spoke is needed only at vertices known to have exactly one. This checks the use of the mixed hypothesis throughout the proof.

## Reproducing the local arithmetic

The [independent check](independent/path_costs.py) needs only Python 3.8 or later and its standard library. From this folder run

```sh
python3 independent/path_costs.py
```

The check passed for all 25 ordered independent profiles on edges and paths, five coincident profiles and four opposite states. It enumerates equiprobable membership choices using exact arithmetic, with the smallest allowed reserve for each path. It checks local costs in Lemma 9. The structural constraints on profiles and the passage to a global cover are mathematical arguments above.

## Readability and verdict

The separation of local recolorings from global cover choices helps explain why two different optima in $D[C]$ can be useful. The expected-cost table works because its entries are charges on incidences, while a repeated exterior endpoint uses two incidences of the same vertex. I recommend keeping the repeated-endpoint calculation close to the table in a combined presentation. The notation $P_1$ for a subset and the subscripts on $Q_1,Q_2$ for estimates can be distinguished by writing the two choices as $P_1^{(1)},P_1^{(2)}$ on first use. These are optional exposition suggestions.

**Pass.** I found no mathematical gap in Theorems 1, 2, 6 or Corollary 10. The strongest graph-class conclusion requires an independent set meeting every triangle and the vertexwise disjunction of Corollary 10. The unrestricted Tuza conjecture and Jandhyala’s gain question remain outside this proof.
