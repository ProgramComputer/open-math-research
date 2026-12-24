# Tuza’s inequality with two arbitrary terminal neighborhoods

**Reviewed partial theorem · 24 December 2026.** The triangle packing–covering inequality holds when deleting two vertices leaves a graph with no induced diamond. The result extends to books and to the ordered families of overlapping pieces specified below. For tight graphs with nonadjacent terminals, some minimum cover contains every spoke of a maximum packing.

**Formal verification is ⬜ None.** The proofs are mathematical. The Python programs check finite cases. [Tuza’s general conjecture](../README.md) remains open. No priority claim is made.

ProgramComputer developed the arguments with Codex assistance. The [blind review of the clique and book proofs](report.md) and [separate review of the ordered extension](glue-review.md) were independent and agent-assisted. Both reports record the scope of review and the editorial follow-up.

[Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) · [Source and literature comparison](context.md) · [Reproduction](#reproduce-the-finite-checks)

## Statement

For a finite simple graph $G$, write $\nu(G)$ for the maximum number of edge-disjoint triangles and $\tau(G)$ for the fewest edges meeting every triangle. Zsolt Tuza’s [published question](https://link.springer.com/article/10.1007/BF01787705#Abs1) asks whether every graph with at most $k$ edge-disjoint triangles has such a cover of size at most $2k$. Taking $k=\nu(G)$ gives the equivalent target

$$
\tau(G)\le 2\nu(G).
$$

Fix two distinct vertices $u,v$ called *terminals*. Their neighborhoods are arbitrary, and $uv$ may be present or absent. Let $J=G-\lbrace u,v\rbrace$ be the *exterior*. An edge from a terminal to $J$ is a *spoke*.

The inequality holds under any of the following successively more general conditions.

1. **[Diamond-free exterior](proof.md).** The exterior $J$ has no induced copy of a four-clique with one edge removed.
2. **[Clique and book components](books.md).** Join two triangles of $J$ when they share an edge. In every resulting component, the union of its triangles’ edges is exactly a clique or a book. A book consists of an edge $ab$ and edges $at,bt$ for a nonempty set of tips $t$ distinct from $a,b$. Edges in no triangle are unrestricted.
3. **[Ordered pieces](glue.md).** Edge sets $F_0,\ldots,F_r$ cover $E(J)$, and each triangle of $J$ lies entirely in at least one piece. The graph with edge set $F_0$ meets condition 2, with the empty graph allowed. For each $i\ge1$, let $V_i$ be the endpoints of the edges in $F_i$. Require $|V_i|\ge5$. Of all pairs in $V_i$, at most one in total is missing from $F_i$ or occurs in an earlier piece. A pair missing from this piece counts even if present elsewhere in $J$.

**Equality for nonadjacent terminals.** Call $G$ tight if $\tau(G)=2\nu(G)$. Under any of the three conditions, if $G$ is tight and $uv$ is absent, there exist a maximum packing $P$ and a minimum cover $W$ such that every spoke used by $P$ belongs to $W$. This is a simultaneous choice for the specified pair $u,v$. It makes no assertion about an arbitrary maximum packing, adjacent terminals or a single choice for all terminal pairs.

## Why the conditions help

A triangle containing exactly one terminal uses a single exterior edge and two spokes. The same spoke may occur in many pieces. Including each packed spoke in the cover lets later pieces ignore it without losing coverage or causing a packing conflict. The [small exceptions](proof.md#processing-the-blocks) can be paired when they meet. Those left unpaired give a strict saving, so none can survive in the tight nonadjacent case.

The [prescribed-edge lemma](glue.md#clique-lemma) lets a clique of order at least five leave one specified edge unused by its packing. Process the ordered pieces backwards and reserve the pair shared with earlier pieces or missing from the current piece. This permits, for example, attaching arbitrarily many large cliques to the same old edge. The condition that every exterior triangle lie in a piece remains essential to this argument.

This addresses the [simultaneous packing and cover question](../connections/polyhedral/README.md#a-different-sufficient-condition) for the stated exteriors. The [matching-deletion argument](../connections/coding/README.md) instead restores a matching of edges. Here restoring the two vertices can introduce arbitrarily many edges at a single vertex. An exterior made of the triangles $123,234,345$ already lies outside the three conditions for this fixed terminal pair. Its single triangle component is neither a clique nor a book, and its seven edges cannot supply a piece on five vertices missing at most one edge.

## Reproduce the finite checks

Use Python 3.10 or later. No third-party modules are required. From the repository root run

```sh
python3 -I -B topics/tuza/two-terminals/verify.py
```

The [runner](verify.py) launches each program in isolation with assertions enabled and compares its output with the reviewed counts. Expect three lines starting with `PASS`. The checks were replayed with Python 3.13.5 on 24 December 2026.

| Program | Range and conclusion |
| --- | --- |
| [Local clique search](local.py) | Orders two through six, up to relabeling. Exactly three configurations have score $-1$. These are the fully available cliques of orders two, three and four. The raw label `FAIL` refers to the extra local spoke condition. |
| [Independent direct check](direct_check.py) | All 33,866 labeled graphs of orders two through six. The 4,418 tight nonadjacent cases all admit the coupling. It also tests 1,936 local book cases and the large-clique budget and partition rules through order 33. |
| [Independent prescribed-edge check](glue_check.py) | All 3,150 neighborhood types at orders five through nine up to permuting the two ends of the prescribed edge and the other vertices separately. Each witness passes the packing, avoidance, cover, cost and spoke tests. |

The [source record](context.md) gives the original statement, related constructions and limits of the GitHub and X searches. The [reviewer’s comparison](report.md#prior-work-and-limits-of-the-comparison) includes a further example separating the hypotheses.
