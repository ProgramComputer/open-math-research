# Covering demands of type 3 owners in a maximum triangle packing

**Partial results for [Tuza’s conjecture](https://doi.org/10.1007/BF01787705).** In a finite simple graph $G$ let $k=\nu(G)$ be the maximum number of edge-disjoint triangles. Let $\tau(G)$ be the least number of edges meeting all triangles. Tuza asks whether $\tau(G)\le2k$ always. The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the arguments, calculations and agent-assisted reviews. The [cut and matching review](pair-review.md) and [bipartite review](review-bipartite.md) cover separate contributions. These are written arguments with exact finite checks. No priority claim. See [sources and scope](sources.md).

## Setup

Fix one maximum packing and call its triangles owners. A unit is either a four-clique with one owner and three unused edges or a five-clique with two owners and four unused edges. Call the other owners exceptional. Delete the edges of **all** exceptional owners to obtain $R$. The [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md) puts every triangle of $R$ inside a unit. Distinct units share at most one edge, always unused.

Choose $r$ exceptional owners of type 3. Each such owner $abc$ has a tip $t$ joined to all its vertices in $R$. The [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md) shows that the triangles using just one exceptional edge of this owner are precisely $abt,bct,cat$, called pages. Call $ab$ a position and $ct$ its opposite spoke, and similarly for the other edges. Buying a position and its opposite spoke meets the owner and all its pages.

There are $m$ remaining exceptional owners. Paying all their edges leaves two possible interactions among chosen owners. A **pair demand** uses an edge of each of two chosen owners and an edge of $R$ called its connector. A **three-owner demand** uses one edge from each of three chosen owners. A position is marked if its opposite spoke is packed. When this spoke belongs to a four-clique unit and the edge opposite it in that unit belongs to another unit, this shared edge is the position's label.

## Results

A common vertex cut deals with all three-owner demands. Its cost depends on how often one packed face receives requests on different edges. The key fact is that the requests at one packed face are independent even when a single spoke serves many owners.

* **[Joint cost bound](pair-budget.md).** Let $P$ be the expected minimum cost of covering the pair demands whose two owner edges both cross a fair independent vertex cut. Then $\tau(G)\le2k+m+(11/13)(P-r/18)$. If $m=0$, either at most $2r/9$ pair demands or at most $r/9$ distinct connectors suffices for Tuza. In particular there is no bound on the number or connectivity of the three-owner demands. The [first proof](checkpoint.md) gives the independence lemma and a simpler bound in the absence of pair demands.
* **[Priority for pair demands](priority.md).** Let $u$ count positions opposite unused spokes. When no packed spoke serves two chosen positions we obtain $\tau(G)\le 2k+m+(19u-r)/96$. This allows any number of pair and three-owner demands and arbitrary label sizes. See the [independent review and tests](priority-review.md).
* **[Three matching colors](labels.md).** A second approach allows unrestricted numbers of pair demands. Assign two positions to each demand by [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md). In the third case also record the two auxiliary positions on the third owner. Count each recorded position just once. One sufficient condition for $\tau(G)\le2k+m$ is that no packed spoke serves two recorded positions and each label used in the third case has at most three recorded positions. There is no size restriction on other labels. The proof uses [omission choices for auxiliary positions](third-case.md), [local orders for larger labels](local-order.md) and [a five-for-four exchange ruling out reciprocal arrows](two-cycle.md). The arguments also give the conclusion for acyclic local orders at larger third-case labels and for the stated limited repetitions elsewhere.
* **[Five positions per label](stars/five.md).** Fix the localization witnesses and designate both indicated positions and both auxiliaries when present. If their opposite spokes are distinct and each label has at most five designated positions, $\tau(G)\le 2k+m$. This permits cycles of auxiliary dependencies. The proof uses [stars of positions](stars/omitted-stars.md) and lets each unmatched owner support one omission at either of its designated positions. See the [agent-assisted review](stars/review.md).
* **[Bipartite graphs of positions](pair-bipartite.md).** If each demand has two designated positions of the same label, draw an edge between them. If each label's graph is bipartite, $\tau(G)\le2k+m-3a/800$, where $a$ counts owners with at least one designated position. This allows arbitrary repetitions at packed spokes. The proof also covers certain blocks of labels. If the bipartition keeps every group of positions requesting the same spoke together, the [group calculation](pair-two-groups.md) gives $\tau(G)\le2k+m-a/216$.

The [two-by-two example](pair-review.md#boundary-of-the-argument) explains why the displayed matching estimate cannot simply be applied to larger repeated groups. The construction satisfies Tuza. The general case with only type 3 exceptional owners remains open, as do unrestricted interactions with owners of other types.

## Reproduction

Use Bash, diff and Python 3.10 or later with its standard library and assertions enabled. Run this command from the present directory.

```sh
bash check.sh
```

The [suite](check.sh) compares the [first fee calculation](fee.py), [joint calculation](joint.py), [independent histogram check](pair-audit.py), [two-by-two example](pair-obstruction.py), [block calculation](pair-bipartite.py) and [independent arithmetic check](bipartite-review.py) against their logs. The [label counts](stars/rows.py) and [star audit](stars/audit.py) check the new argument separately. Expect a single line `PASS`. The joint calculation checks 108,598 arrays after sorting edge totals. The independent check keeps all 497,419 labeled arrays. The [priority audit](priority-audit.py) checks request costs, matching omissions and both repairs against its [log](priority-audit.log). These tests supplement the arguments.
