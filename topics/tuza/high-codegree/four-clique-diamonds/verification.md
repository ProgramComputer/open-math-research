# Verification record

**Formal verification.** ⬜ None. The proof uses Hall’s theorem, a finite census of bounded-degree vertex links and graph packing–cover reductions. The primary run recovered every two-center row from its originating domain. Independent, non-blind agent-assisted reviews checked the local-to-global argument, ordinary and tight-site censuses, and all literal two-center reductions. [Proof](proof.md) · [Baseline pair review](bad-pairs/README.md) · [Independent weighted review](review/README.md)

| Check | Exact outcome |
| --- | ---: |
| Ordinary components failing the initial Hall inequalities | 84 |
| One-center exclusions and remaining exceptional links | 30 and 54 |
| Nonempty requesting subsets in the 54 links | 6,410 |
| Worst exceptional supply per requesting spoke | $7/4$ |
| Exceptional–exceptional pairs, book contradictions, literal reductions | 25,760 / 12,493 / 13,267 |
| Ordinary components with a prospective quarter-transfer failure | 2,317 |
| One-center reductions on these components | 1,527 |
| Degree-eleven tight pairs and distinct encoded endpoint sites | 98,321 and 10,482 |
| Tight sites failing initial Hall and excluded parent pairs | 3 and 4 |
| Other tight sites with marked roles in the prospective transfer test | 1,391 |
| Prospective exceptional–ordinary and exceptional–tight comparisons | 75,514 and 133,036 |
| Immediate book contradictions in these two comparisons | 3,236 |
| Weighted pair witnesses with verified budget and complete marked spokes | 205,314 |

The ordinary census generated 15,466,589 connected graphs, of which 14,765,017 passed the local triangle-count filter. The clean primary build used nauty 2.6r12 at commit 30199e042566a365834ae8979cd71ea1d74f0e2d. The primary checker compares the archived marked classes up to isomorphism. [Pinned nauty source](https://github.com/lonnen/nauty/tree/30199e042566a365834ae8979cd71ea1d74f0e2d)

The local replays on 12 December 2026 used Python 3.13.5, Apple Clang 21.0.0 and the nauty `geng` graph generator. The 54 exceptional links have minimum supply-to-demand-count ratios $7/4$, $11/6$, $15/8$ and $17/9$ in 7, 41, 4 and 2 links respectively. Each exceptional component has at least nine vertices and is the entire ambient link. The three order-eight ordinary components needing the prospective quarter test each have a direct reduction. That reduction also works with additional disconnected components.

Both two-center verifiers check actual sets of distinct triangles and selected edges. A candidate returned as undecided by the search contributed no reduction unless a later literal witness passed. Geng supplies the isomorph-free graph census to the two local checks. The two reviews share its graph generation and the archived finite witnesses. Their independent code checks local demand inequalities, rooted graph identities, assignment coverage and the packing–cover arithmetic.

From this folder run

```sh
python3 -B census.py --geng nauty-geng --cxx c++
python3 -B check.py
```

The default second command also rebuilds the tight endpoint site catalogue, including its 15,031,123,968 ordered comparisons. The proof applies in the stated degree and book range. It leaves open both the isolated degree-eleven tight edge and the full triangle packing–covering conjecture.

## Sources and eligibility

Tuza’s 1990 article asks if $\tau(G)\le2\nu(G)$ for every finite simple graph. The degree-eleven, book-five case remains open in the sources screened. The previous capacity statement permitted a clique to use the same edge repeatedly. Requiring five distinct retained edges gives a spanning diamond and turns the question into a simultaneous matching of omissions. Failure of the first local Hall assignment at 84 links motivated the quarter transfer. The review point was a matching for every four-clique or a verified obstruction to this specific transfer. [Tuza](https://doi.org/10.1007/BF01787705) · [Puleo’s reducible sets](https://doi.org/10.1016/j.ejc.2015.03.006) · [Previous capacity theorem](../tight-edge-matching/endpoint-degrees/README.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

On 12 December 2026 we looked for “Tuza”, “four-cliques”, “diamond selection”, “clique representatives”, “bounded edge multiplicity” and “triangle packing–covering”, including GitHub and indexed X pages. A GitHub issue search for `"Tuza" "four-cliques" "diamond selection"` gave no results. We found work on graph-class reductions, general packing–cover ratios and clique counts under degree restrictions. Their conclusions differ from simultaneously choosing a spanning diamond in each four-clique. This search has limited coverage of unpublished and unindexed work. [Gupta’s endpoint reductions](https://arxiv.org/abs/2608.06538) · [Vuong’s general ratio](https://arxiv.org/abs/2612.12882) · [Kirsch’s clique-density bounds](https://arxiv.org/abs/2504.10290v2) · [McKay and Piperno on nauty](https://doi.org/10.1016/j.jsc.2013.09.003)
