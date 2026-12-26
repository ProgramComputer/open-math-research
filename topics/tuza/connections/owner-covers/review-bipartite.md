# Independent check of the bipartite-label bounds

25 December 2026. Nonblind, agent-assisted review. **Pass for both partial results.** I developed the cut and three-color arguments. The reviewer of those arguments developed these bipartite extensions independently. I checked the two extensions and their scope. No Lean or Rocq verification.

## Group bipartitions

In the [first extension](pair-two-groups.md), a block coin selects exactly one side of the bipartition at a label. Every designated pair then meets the cover. Distinct positions of one owner have different labels by the separation of units at different vertices of one owner. Hence a chosen owner with $d>0$ designated positions pays an expected $d/2+2^{-d}$ in its own edges. Its one requested spoke and one purchased position meet all pages. Buying both edges of an arbitrary opposite pair costs two at an owner without any designation.

The crucial conditioning at one four-clique leaves just its own label coins random. An owner with a designation there has its other positions in units which share no edge with that clique. The other purchase counts at that owner are fixed under the conditioning. Each owner's independent choice among its purchases affects only one of this unit's three packed edges. The three request indicators are conditionally independent even if owners elsewhere are correlated.

The function $xy+xz+yz-2xyz$ is the probability of two or more occupied edges. On $[0,2/3]^3$ its ratio to $x+y+z$ is at most $10/27$ by the stated corner tests for the difference. Increasing any one argument by $b$ raises the probability by at most $b$, since conditional on the other two indicators a change matters only if exactly one of them is positive. Thus the function $f$ used in the first proof suffices. The values $f(7/9)=29/81$ and $f(1)=47/81$ agree with the calculation. A single forced request of degree two pays $1/2$ in the charge bound. Any additional forced request pays at least $20/81$, putting the sum above the full $47/81$. Three forced requests of degree three pay at least $60/81$. The arguments for degree one and for fewer forced requests also pass. Summing over all incident units charges an owner just its coefficient since its requests have total probability one. The largest cost is $13/8+10/27=431/216$.

## Position bipartitions and blocks

In the [second extension](pair-bipartite.md), the same argument applies to block coins under both separation hypotheses. The check also covers blocks contained in a single five-clique as stated. A four-clique cannot share two edges with the five-clique. If an owner has a designation at a four-clique sharing a block edge, and another designation using an edge of that block, its tip belongs to two distinct four-cliques sharing edges with the five-clique. The tip is outside the five-clique, since the other designation lies opposite the shared edge and the two units intersect in only that edge. This contradicts the [outside vertex observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md#terminal-choices). The example needs the stated partition into blocks. It gives no automatic separation when incompatible block memberships would be required.

I independently verified the charge by [a second exact program](bipartite-review.py). Scale probabilities by six. The five knots have coordinates $0,2,4,5,6$, and the four line slopes are $113/2,67,101,152$, in increasing order. The piecewise linear bound is their upper envelope with the stated intercepts. I tested all unordered triples of knots, which suffice by symmetry and separate affinity on each box.

For one packed edge, a degree-one designation pays 500 and already covers the maximum. For the other degrees I used the conditional probabilities of **silence** in the two coin outcomes. Scaled by six, the ordered pairs are $(0,4),(3,6),(4,6)$ for degree three and $(0,3),(3,6)$ for degree two, and their reversals. I recursively added multisets of these possibilities while their sum of charges was strictly below 500. The recursion tests 396 multisets including the empty one. Each pays at least the independently evaluated bound. Adding more positions after reaching 500 cannot create a deficit. The two other block coins of a degree-three owner give purchase counts $0,1,2$ in proportions $1,2,1$. Its expected cost is $13/8+3(258+180+57)/4000=1597/800$. This is the largest of the three costs.

## Reproduction

Use Python 3.10 or later with assertions enabled. I ran both commands with Python 3.13.5.

```sh
python3 -B pair-bipartite.py
python3 -B bipartite-review.py
```

The first reported 125 triples, 3,115 single-edge cases and the cost $1597/800$. The second passed all 396 cases below the maximum charge threshold. No claim is made when the designated pairs contain an odd cycle or when the required block separation fails.
