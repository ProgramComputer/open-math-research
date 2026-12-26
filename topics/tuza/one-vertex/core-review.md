# Independent review of the Tuza core reductions

Agent-assisted mathematical and readability review, 26 December 2026. I read the arguments before running independent finite checks. The reviewed drafts have the following SHA-256 prefixes.

| Draft | Prefix |
|---|---|
| [Bipartite links](bipartite-core.md) | `292037b48c5c` |
| [First failures](first-core.md) | `d50b631e92d1` |
| [Link components](cycles.md) | `64b7bea6a728` |

**Verdict.** The three theorems and the stated corollaries follow under the given assumptions. Both link reductions require the joint assertion on every subgraph of the input. Minimality supplies it after deleting a triangle from a first failure. The one-edge ordering criterion then has no extra hereditary hypothesis. The argument leaves open the existence of an exceptional component with the surviving links. This is a review of partial results, with no Lean or Rocq verification or priority assessment.

## Mathematical checks

1. **The cover budget.** Write $h=\nu(W)$ and $m=|M|$. Appending $M$ at $y$ and extending a cover give $2(h-m)-1\le\tau(B)\le2\nu(B)\le2(h-m)$. In the classified case with $m\ge2$, the proof correctly uses one empty option family when omitting two payments. Only the other family needs suitable unit covers. The nonisolated ends of the exceptional matching edge have disjoint neighbor sets in $J-M$, validating the last minimum vertex cover. In Lemma 3 the option can depend on the minimum cover. Reapplying the argument to $N$ proves that its edges lie on triangles of $B$. This prevents escape through unsupported edges.

2. **An unavoidable edge.** I checked [Shi's Lemma 10.1](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2375-L2413) including its hereditary assumption. The prescribed cover forces $N$ onto pages of $g$, certifying that exactly one endpoint of $g$ lies in $A$. For a free page missing an alternative link edge, two different option tips would force a triangle in $F$ on a free edge. Two such pages would force a triangle in $J$. Once the wheel is identified, a third page cannot prevent augmentation. A unit containing $bp$ and an edge of that page would contain the missing $ab$ or put $pd$ on a triangle of $F$. The final cover test excludes $bp$ from every unit.

3. **Clique rank.** I checked [the classification argument in Section 2](paired-rank.md) at research commit `b38c1a832a63d4e4b8dd395c11df9eb7354ac643`. Its proof agrees with the draft dependency. The conflict test uses only the rank and packing gap. Opposite contacts with distinct tips forbid any outside vertex seeing both sides of the four-clique. With a common tip the resulting five-clique permits just one attachment. For the shared-edge family one must retain the star of contacts when the packed-triangle deletion hypothesis is dropped.

   There is a simplification. If the contacts on a central four-clique form a triangle, pay its three edges in the three separate minimum unit covers. They meet all four central faces. This would give $\tau(B)\le2r(B)$, a contradiction. Thus the first shape in Lemma 5 can be restricted to a nonempty star. The longer list is valid as a necessary condition. For the surviving shapes the cover construction leaves at most a star of supported link edges unpaid. The mark $bp$ can force the central packing to avoid at most one attachment edge, since it belongs to at most one attached unit. If $ap$ is central, any attachment containing $bp$ contains $p$ on its attachment edge. The two restrictions there are compatible.

4. **Five-wheel.** Its missing rim chords cannot occur even as unsupported edges in $B$, since each chord forms a triangle with the center. With one base endpoint outside, adjacent tips would join it to the wheel component. Two rim neighbors outside $A$ preclude a matching of two rim edges. The final forced spoke removes both faces that could use the rim marks. I also checked the independent characterization for packing number two in [Lemma 2 of the elimination proof](near-elimination.md).

5. **First failures.** I checked [Shi's Lemmas 2.1 and 2.2](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L141-L245) and the relevant implications of [Theorem 10.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2491-L2565). Three clique vertices outside $T$ give two exposures already in $R$, excluding an isolated clique component and every singly exposed attachment. In a five-clique missing one edge, deleting two edges at a tip leaves only the other four-clique on triangle support. Deletion cannot activate unused edges. The wheel would need an independent cover of its odd rim. The exceptional component remains connected by shared triangle edges inside any supergraph, so the stopping rule cannot apply.

   For completeness one can bypass the minimum-degree census in the unavoidable-edge argument. For unavoidable $g$, Shi’s Lemma 10.1 gives a classified $R-g$. If it has a clique component, restoring $g$ exposes at most one edge there by the same lemma’s option argument. Otherwise every triangle of $R$ uses $g=uv$. Both arms of each page have multiplicity one in $R$ and must touch $T$. As $T$ is independent in $R$, every tip lies in $T$ and $u,v$ are outside it. Any further vertex has neighbors only in $T$ by multiplicity at least two in $H$. It must see all three, violating the adjacent multiplicity-two prohibition in a four-clique. Now if either $u$ or $v$ misses $c\in T$, the two edges at $c$ in $T$ either have multiplicity one or are adjacent multiplicity-two edges in a four-clique. Otherwise $H$ is a five-clique. This checks the needed exclusion without relying on the density results or their computations.

6. **Link components.** A retained triangle at $y$ uses neither a deleted spoke nor an edge internal to $A$. An option tip adjacent to a vertex of $A$ cannot be a retained neighbor of $y$. This keeps the augmentation and the wheel isolation valid. Every matched edge of the odd cycle meets an isolated edge of $J-M$, giving the required choice of vertex cover. When $m=2$ and $B$ is classified, any supported remaining rim edge would reduce the required spokes from three to two. The reductions to $m\le1$ use only triangle-freeness of $J$ after the second matching is obtained.

## Reproducible local checks

Use Python 3.9 or later with its standard library. From this directory run `python3 core-check.py` with assertions enabled. I obtained the following output with Python 3.13.5.

```text
Lemma 5: shapes, excluded, link subsets, ordered placements 16 4 4002 2076
Lemma 6: wheel matchings, sets of options 45 270
Odd cycles of lengths 5 through 15: maximum matchings 60
```

[The checker](core-check.py) reconstructs the triangles and optimizes by branching on triangle inclusion for packings and on the edge chosen to hit a set for covers. The 16 templates distinguish attachment families and counts of attached five-cliques. Four templates have the triangle of contacts excluded above. The placement test permits either mark outside the specified component. The wheel test tries the possible sets of tips and checks either a cover hitting all options or a packing avoiding the matching and one option. The cycle test checks the indicated lengths only. These finite tests do not establish the classification.

## Readability and integration

The cover budget and second matching give a useful roadmap. The hardest transition is the reuse of the classification without the packed-triangle deletion condition. Retaining the star explicitly and giving the three-contact shortcut make that transition easier to check. I recommend these small clarifications.

* State the hereditary assumption explicitly in both reduction statements. In the component extension apply it to $W$ and specify just one component with an edge, allowing other link components to be nonbipartite.
* Define a first failure as in Shi, with no isolated vertices and minimal by edge count among failing subgraphs. Link the two citations from the beginnings of the statements at lines 167 and 2491.
* In Lemma 4 say that the edges of $J$ form a star, allowing isolated vertices. In Section 6 say that every **unit** lies in one triangle component. A lone edge need not.
* In Lemma 3 put the choice of a minimum cover before the choice of the option. In the wheel case explain why every rim chord is absent. For integration the classification links should use `paired-rank.md`.
