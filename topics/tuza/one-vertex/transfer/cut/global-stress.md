# Exact checks for shared contact labels in the vertex-cut proof

29 December 2026 UTC. These [finite tests](global-stress.py) accompany [Theorem 1 and its proof](global-cut.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). An agent who contributed to the argument prepared these checks. They test the exceptional-pair and single-arc cases. They provide no Lean or Rocq verification.

## Why test a shared label?

A single exterior edge can support ordinary contacts in several rows. In the proof, an exceptional pair may use its ordinary contact to pay for a second path ending at its other member. The same label must then be unavailable to all other rows. We test a family in which two rows compete for exactly this label. One row can also receive a path from a good base, with its native column blocked.

Use heads $`a,b,c,d,e,h,p,q`$. All uppercase vertices in the construction are exterior. Include the edges of these eight owners.

$$
abR,\quad ahS,\quad bhV,\quad apP,\quad aqQ,\quad pqS,\quad dcR,\quad deS.
$$

Add the edges $`RS,PQ,aV`$. For the nine-owner version also add the edges of $`ceW`$ and the leg $`dW`$. The matching $`M`$ can contain either, both or neither of $`RU,ST`$. The table lists all choices for the head neighbors of the new tips. The empty set means the matching edge and new tip are omitted. Each nonempty choice adds the matching edge and the indicated legs. There are no further edges in $`F`$.

| Matching edge | Head neighbors of its new tip |
|---|---|
| $`RU`$ | $`\varnothing`$, $`\{a\}`$, $`\{d\}`$, $`\{c\}`$, $`\{a,c\}`$, $`\{a,d\}`$ |
| $`ST`$ | $`\varnothing`$, $`\{a\}`$, $`\{d\}`$, $`\{h\}`$, $`\{d,h\}`$, $`\{a,d\}`$ |

The ordinary contacts are $`aPQ,aRS,dRS`$. The active heads $`a,d`$ are independent. The pair $`ab,ah`$ is exceptional in both versions, since $`aV`$ is free and $`bhV`$ is an owner. The bases $`dc,de`$ are good in the eight-owner version. They form a second exceptional pair in the nine-owner version. In particular $`RS`$ is used in two rows even though each of those two contacts is isolated in its own row.

The free row legs give alternates $`abV,ahV`$ and, in the nine-owner version, $`dcW,deW`$. The other row alternates $`apS,aqS`$ give arcs from $`ap,aq`$ to $`ah`$. The incoming column legs $`pS,qS`$ are owned by the column-to-column owner $`pqS`$, as in Lemma 3. Every row base is good or forbidden, so there are no internal vertices. A family of vertex-disjoint source-to-sink paths is exactly a matching of arcs in these examples.

### Two lifts in the same graph

Use the eight-owner version with contacts $`cRU,hST`$ on $`M`$. Both $`R,S`$ are exposed. Choose $`RS\to ab`$ for the exceptional contact. There are two instructive path families, each with five paths.

* Use $`PQ\to a`$, $`RS\to ab`$, $`ap\to ah`$ and both arcs to private sinks. Pay for the paths to $`ab,ah`$ with $`abh,aRS`$. This gives the packing $`aPQ,abh,aRS,cRU,hST`$.
* Keep the other four arcs and replace $`RS\to ab`$ by $`RS\to d`$. The label $`RS`$ now pays for $`dRS`$. The contact $`hST`$ blocks $`hS`$, so use $`apS`$ for the path to $`ah`$. This gives $`aPQ,dRS,apS,cRU,hST`$.

The first choice needs the label only once for the two paths. The second uses a different row for that label and the surviving column at the one-arc slot.

## What the checker proves for these instances

1. It constructs each graph from the edge list and enumerates the triangles in $`F,F-M,K=(F-M)+xU`$ and $`F+xU`$. For each of the first three graphs it computes the maximum packing size by either omitting a chosen triangle or keeping it and removing its edge conflicts. The two versions have the three equal ranks eight and nine, respectively. It checks the owner packing, all contacts, all row alternates, and the required and forbidden statuses.
2. It builds the single-arc networks for every permitted tie in the choice of an exceptional contact's endpoint. When either tip is unexposed the rule gives priority to unexposed tips. A designated column contact takes precedence over row contacts on the same matching edge. When there is no column contact, a row contact with a non-good packed leg is sent to its unexposed owner.
3. It enumerates all vertex-disjoint path families, including the empty one. Each proposed payment is checked against the triangles of $`F`$ and checked for edge-disjointness. The largest family gives a lower bound for every vertex cut. The checker finds a cut of that size, then checks the purchases for every cut at that bound against all triangles of $`F+xU`$. The cover has size at most the owner count plus the cut size.

Across 72 graphs there are 152 networks, 7,248 path families and 1,040 minimum cuts. In the [recorded output](global-stress.txt) the count labeled `paired` gives the families using a head triangle together with an ordinary contact. The count labeled `blocked` gives the families using the incoming alternate at $`S`$ when $`hST`$ blocks the native column. The two counts sum across the two ranks to 192 and 704, respectively. These cases check the local choices directly. The proof of the Hall condition for longer paths remains a mathematical argument in [the theorem](global-cut.md#disjoint-paths-pay-for-the-cut).

## Reproduction

Use Python 3.10 or newer with assertions enabled and the standard library. Run this command from the directory containing this note.

~~~sh
python3 -B global-stress.py | diff -u global-stress.txt -
~~~

Expect no differences. The recorded run used Python 3.13.5.

## Testing the construction from edges

The [network constructor](obstructions/network.py) reads a set of heads, a list of packed owners, extra graph edges and a matching. It enumerates all triangles from these edges. For each run it computes a minimum vertex cut by splitting vertices, extracts disjoint paths, builds a cover, and packs triangles for the paths using the Hall matching. It checks the purchases against every triangle of the enlarged graph and checks all inserted edges for membership and disjointness. The construction assumes the rank hypotheses. It does not solve an unrestricted triangle-packing problem to validate them.

The [recorded cases](obstructions/network.txt) run two deterministic tie orders on the 72 graphs above, the [reviewer's additional example](global-review.md#a-stress-case-with-a-shared-ordinary-label) and the [three earlier test families](obstructions/cut-check.md#cases-and-outputs). The separate rank checks above and in the earlier tests apply unchanged. For the reviewer's example the program also computes all four packing numbers exactly by branching on triangle conflicts. It finds $`10,10,10,12`$ in $`F,F-M,(F-M)+xU,F+xU`$, respectively. The resulting cover has 15 edges.

~~~sh
python3 -I -B obstructions/network.py | diff -u obstructions/network.txt -
~~~

Expect no differences. The constructor uses the graph and flow routines in [cut-check.py](obstructions/cut-check.py). The independent path enumeration above uses a separate implementation.
