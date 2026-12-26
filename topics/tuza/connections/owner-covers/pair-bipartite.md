# Independent flips on bipartite blocks of labels

Additional proposed partial theorem, 25 December 2026. No Lean or Rocq verification. This extends [the grouped bipartition argument](pair-two-groups.md) with a smaller saving and a weaker hypothesis. A separate agent checked the mathematics including the five-clique block argument and supplied an [independent arithmetic check](bipartite-review.py). No publication or priority claim.

Use the packing, owners, and unit terminology in [the three-color proof](labels.md). For each demand choose two of its positions whose opposite spokes are packed in four-clique units. Call the union of these positions the designated positions. The label of a position is the edge opposite its packed spoke in the four-clique. Let $a$ count the chosen owners with at least one designated position. We prove

$$
\tau(G)\le 2k+m-3a/800
$$

under the following sufficient hypotheses.

* In the basic case the two positions of every designated pair have the same label. Within each label, the graph on the **positions** with these pairs as edges must be bipartite. Positions requesting the very same spoke may lie on opposite sides. Repeated requests are unrestricted.
* More generally, partition the labels into blocks. Every designated pair must be within one block. The graph on positions in each block with these pairs as edges must be bipartite. Require two separation conditions. At a four-clique unit, different packed edges with designated positions use distinct blocks. Further, if an owner has a designated position there, the blocks of its other designated positions are all absent from this unit.

The basic case uses singleton blocks. The three possible labels at a four-clique are distinct. The other designated positions of the same owner use units not sharing an edge with this unit by [the separation observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts). This proves both conditions. More generally a block may consist of edges of one five-clique unit. Indeed no four-clique unit shares two edges with it. If another position of an owner at this four-clique uses a block edge, the owner's tip is outside the five-clique because that other position uses a four-clique with the block edge opposite its packed spoke. The two distinct four-cliques at this tip would then both share edges with a unit outside the tip. This contradicts [the outside vertex observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md#terminal-choices). This example presupposes an actual partition into such blocks.

## Cover choice

Use an independent fair coin per block to buy all designated positions on one side of the block's bipartition. The bipartition hits every demand this way. Independently for each active owner, request the spoke opposite one uniformly random purchased position. If none were bought there, buy one of its designated positions uniformly at random and request its opposite spoke. As in [the grouped argument](pair-two-groups.md), this meets the owners and pages once unit requests are paid. A chosen owner with no designated positions buys one opposite pair. Other exceptional owners pay three each. A four-clique pays two plus one extra if requests arrive on at least two distinct packed edges, and a five-clique pays four. The net cost beyond those fixed unit payments for an active owner with $d$ designated positions starts at an expected $d/2+2^{-d}$, since its positions use distinct blocks.

## Bounding one unit's extra payment

At a given unit condition on all coins except the blocks used at that unit. For each position there, the number $b$ of initial purchases elsewhere in its owner is now fixed. Each owner has at most one designated position there, and the three packed edges use separate block coins. The three events of receiving at least one request are therefore conditionally independent. Multiple positions asking for the same packed edge may see opposite outcomes of one coin.

Measure charges in thousandths of an edge. Let $F$ be the piecewise linear function interpolating

| $q$ | $0$ | $1/3$ | $2/3$ | $5/6$ | $1$ |
|---|---:|---:|---:|---:|---:|
| $F(q)$ | 0 | 113 | 247 | 348 | 500 |

For conditional edge probabilities $x,y,z$, the expected extra payment in these units is at most the sum of three one-edge bounds,

$$
1000(xy+xz+yz-2xyz)\le F(x)+F(y)+F(z).
$$

The difference is affine in each variable between consecutive breakpoints. Its minimum on such a box occurs at a corner. The [exact check](pair-bipartite.py) tests all 125 ordered triples of breakpoints.

For one packed edge, charge each of its designated positions the amount in this table.

| $d$ | $b=0$ | $b=1$ | $b=2$ |
|---|---:|---:|---:|
| 1 | 500 | | |
| 2 | 350 | 350 | |
| 3 | 258 | 90 | 57 |

For either outcome of this edge's coin, a position requests with probability $1/(1+b)$ when initially bought. Otherwise it requests with probability $1/d$ if $b=0$ and zero if $b>0$. Conditional on that coin and the already fixed coins, these choices are independent for the positions of this edge. Its probability $q$ of receiving any requests is one minus the average, over the coin, of the products of the nonrequest probabilities.

The sum of the table charges at this edge is at least $F(q)$. Since $F\le500$, this is automatic with one degree-one position, two degree-two positions, nine degree-three positions, or one degree-two and three degree-three positions. In the remaining cases each degree-three position has six possible types given by $b$ and its side. There are $\binom{14}{6}$ multisets of at most eight such positions. With one degree-two position there are $4\binom{8}{6}$ cases. The same exact check tests all 3,115 cases and verifies the inequality.

Summing the inequalities and removing the conditioning gives each degree-three position expected charge $(258+2\cdot 90+57)/4$, since the other two block coins of its owner are independent. No independence across unit charges is needed. For degrees one, two, and three the resulting expected costs per active owner including position purchases are respectively

$$
1+1/2=3/2,\qquad 5/4+7/10=39/20,\qquad 13/8+3\cdot495/4000=1597/800.
$$

This proves the bound.

The [checker](pair-bipartite.py) requires Python 3.10 or later with its standard library. Run `python3 -B pair-bipartite.py` in this directory. The expected output reports 125 triples, 3,115 single-edge cases and maximum cost $1597/800$.
