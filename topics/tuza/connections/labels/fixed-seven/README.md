# A fixed prescription can exceed half the number of owners

**Obstruction to a sufficient condition, 24 December 2026.** With the [pair prescriptions](../../frontiers/transport/proof.md), write $b$ for the cost of covering surviving three-owner triangles. There are 2-connected graphs with a single triangle component and a valid prescription giving $r=7n$, $b=4n$ and $m=0$ for every positive integer $n$. Thus $b\le\lceil r/2\rceil$ fails at $n=2$. A different choice on the same packing gives $b=0$. [Tuza's inequality](https://doi.org/10.1007/BF01787705) holds on these examples. The best-choice question remains open.

## Construction

Each digit denotes a vertex. Give each row a fresh tip $t$ and complete the owner and its tip to a four-clique. For each integer label $j$ used below introduce two fresh vertices $p_j,q_j$. For each owner vertex $x$ with corresponding label $j$ add a four-clique on $x,t,p_j,q_j$. Take the union of the listed cliques.

| Owner | Labels in vertex order | First purchase | Alternative purchase |
|---|---|---|---|
| 018 | 0, 1, 2 | 18 | 01 |
| 029 | 3, 4, 2 | 29 | 02 |
| 034 | 6, 7, 2 | 34 | 03 |
| 125 | 9, 7, 2 | 12 | 12 |
| 136 | 12, 13, 14 | 36 | 16 |
| 247 | 15, 9, 6 | 47 | 27 |
| 567 | 18, 19, 13 | 67 | 56 |

Pack each owner and each $xtp_j$. The [direct argument](seven.md), [first calculation](seven.py) and [independent verification](review.md) prove that these 28 triangles form a maximum packing. Exactly the 21 added four-cliques are units. Every spoke is packed. The only triangles outside the displayed cliques are $012,013,024,156,257$. Every one uses three owners, so there are no pair demands. Either prescription is permitted. The first hits only $012$. The remaining four demands are edge-disjoint. The alternative hits all five. Together with every spoke and the fourteen distinct label edges, the alternative gives a cover of size 42.

## Joining copies

Identify the unused edges $p_0q_0$ of $n$ copies in the same orientation, with no other identifications. Every clique of size at least three belongs to one copy since private vertices of different copies are nonadjacent. Restricting any packing to the copies gives the upper bound $28n$, attained by the union. The units and residual demands remain separate. The [rounding bound](../rounding/rounding.md) counts $7n$ units receiving one request each.

The five outside triangles connect all owner cliques by shared edges. The attachments share spokes and the common edge links copies. Deleting one vertex leaves each triangle connected and each shared edge with a surviving vertex. This proves 2-connectivity since every vertex lies in a triangle. See the [separate gluing review](glue-review.md).

**Formal verification — ⬜ None.** ProgramComputer with OpenAI Codex. [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No priority claim.

## Reproduction

Use Python 3.10 or later with assertions enabled in this directory.

```sh
python3 -B seven.py | diff -u seven.log -
python3 -B independent.py | diff -u independent.log -
python3 -B glue.py | diff -u glue.log -
```

Expect no differences. The [gluing check](glue.py) tests one, two and three copies.
