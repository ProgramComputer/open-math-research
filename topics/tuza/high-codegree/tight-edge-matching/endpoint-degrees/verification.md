# Verification record

**Formal verification.** ⬜ None. The endpoint-degree theorem has a machine-checked finite graph certificate. Its independent review was agent-assisted and non-blind. The hereditary four-clique inequality has a separate counting proof. Two agent-assisted reviews covered the tight-endpoint deficit and the non-tight link inequality. The independent reviewer also checked the handwritten order-eleven argument, including its two incidence identities, the forced paw and the final leaf contradiction. An enumerative check of the eleven-vertex step tested all 1,170 degree-compatible extensions. [Tight-link review](review/tight-charge/README.md) · [Non-tight link review](review/single-deficit/README.md) [Proof](proof.md) · [Independent endpoint review](review/README.md)

The primary replay on 12 December 2026 used Python 3.13.5, Apple Clang 21.0.0 and the standard patch utility. The first command checked the finite certificates and regenerated the exact domain. The second reconstruction used a separate representation of graph completions and a C++ checker for their coverage.

```sh
python3 -B check.py
python3 -B review/verify.py
```

| Finite step | Outcome |
| --- | ---: |
| Qualifying degree-$(9,11)$ and degree-$(10,11)$ rows | 971 and 115 |
| Reductions using only marks at the two centers | 1,038 |
| Further two-center reductions allowing five-page marks elsewhere | 12 |
| Pairs checked at a common vertex, with four possible numbers of fresh neighbors each | 36 |
| Certificate records in these 144 chambers | 48,597 |
| Distinct conditions after relabeling, summed over chambers | 225,448 |
| Labelled assignments satisfying the pivot page bounds | 314,648,265 |
| Uncovered assignments | 0 |

A provisional research wrapper retained the previous common-neighbor graph after the pivot verifier was refactored. The checked package passes the graph and structural test explicitly through a subclass. All 36 final data files passed both verifiers. During search, bounded packing runs sometimes returned an undecided assignment. The coverage totals above come from exact unions of verified graph conditions. [Recorded independent totals](review/recorded.json)

## Source and scope

The original conjecture is due to Zsolt Tuza, *A conjecture on triangles of graphs*, 1990. On 12 December 2026 we searched for Tuza together with “degree eleven”, “book five”, “six four-cliques”, “endpoints”, “clique incidence” and “triangle transversal”, including indexed GitHub and X pages. The GitHub issue query `"Tuza" "six four-cliques" "endpoints"` found no issue and the repository query `Tuza triangle packing degree` found no repository. These searches have limited coverage of unindexed and unpublished proofs. Puleo gives the general method of reducible sets. Gupta gives low-degree endpoint reductions. Vuong reports a general factor $8/3$ in a December preprint. We found no external proof of the endpoint-degree or subgraph density conclusion in this scope. [Original paper](https://doi.org/10.1007/BF01787705) · [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006) · [Gupta](https://arxiv.org/abs/2608.06538) · [Vuong](https://arxiv.org/abs/2612.12882) · [Broader review](../../../eligibility.md)

For the density argument the literature search also covered “triangle-regular”, “five triangles per vertex”, “bounded degree and clique number” and “four-clique density”. Kirsch studies clique densities under maximum-degree and clique-number bounds. The local lemma here additionally limits the triangles at each vertex. For example the complete multipartite graph with parts of sizes $2,2,1,1$ has maximum degree five and clique number four but has twelve triangles on six vertices. [Kirsch, August 2025 revision](https://arxiv.org/abs/2504.10290v2)
