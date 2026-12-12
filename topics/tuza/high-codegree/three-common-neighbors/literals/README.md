# Independent check of the residual graph reductions

| Regime | Raw boxes | Raw occurrences | Representatives | Branch decisions | Valid literals | Infeasible leaves |
|---|---:|---:|---:|---:|---:|---:|
| Sparse | 266 | 44,064 | 36 | 142 | 328 | 2 |
| Saturated | 54 | 1,090 | 45 | 65 | 144 | 0 |

All 472 literals meet the factor-two budget with equality after allowing for every conditional purchase and the full insurance budget. There are 7,344 packed triangles counted across those literals. Both pruned terminals force at least six triangles on a single edge. The initially incomplete sparse certificate for $(132748902,516528486,519742800)$ was replaced by a separately checked depth-five tree with 10 decisions and 20 valid leaves. [Exact replay counts](replay.txt)

Run `python3 -B literals/check.py` from the topic directory. The checker uses the Python standard library. It reads `canonical.tsv` and `gap-domains.tsv` from both `sparse/` and `saturated/`, accepting either plain files or their `.gz` forms. Each key in `certificates.json` is a triple of wing codes separated by spaces. [Checker](check.py) · [Explicit trees](certificates.json)

**Representative coverage.** I reconstructed each wing from five four-bit tip-contact masks and ten same-wing edge bits. I enumerated every triple in the raw residual boxes. For each simultaneous permutation of the four tips, I sorted the contact masks within each wing and minimized the internal edge word over permutations of slots with equal masks. The three wings can then be sorted by code. Taking the minimum over the 24 tip permutations reproduces the supplied representative and multiplicity tables. All five slots of every wing in the residual triples are occupied. The raw products contribute 44,064 sparse and 1,090 saturated entries, with 36 and 45 representatives respectively.

**Possible ambient edges.** Each pair of centers already has five common neighbors, the third center and the four independent tips. It follows that private neighbors of distinct centers are distinct. The wing data determine all adjacencies internal to a single center’s star. The only undecided edges among the 22 named vertices join private vertices of distinct wings. Every vertex outside the three stars can have neighbors among private vertices and tips. Adding an exterior center neighbor would contradict the given center neighborhoods.

**Branch and literal checks.** A decision node lists fresh cross-wing pairs. The child `none` fixes all of them absent. Child $i$ of `branches` fixes the earlier listed pairs absent and pair $i$ present, leaving the later pairs free. These cases partition the completions. An `impossible` leaf must exhibit an already excessive degree or an edge in at least six triangles in the forced graph.

At a literal leaf the triangles in `P` must use forced edges and be pairwise edge-disjoint. Select all known edges in `X`, every edge in `optional` that occurs, and all genuinely exterior neighbors’ spokes at every tip in `insurance`. The latter purchases cost at most eleven minus that tip’s forced degree. The sum of the known selections, conditional selections and insurance allowances must be at most twice the packing size.

I checked each unpaid packed edge against every named third vertex and one fresh vertex representing any exterior third vertex. If the proposed triangle has no selected side and every missing side is allowed, the verifier adds exactly those missing sides to the forced graph. It requires the resulting graph to violate either the degree bound or the triangle bound on an edge. These violations persist in every completion. This test includes triangles with two missing sides and triangles outside both stars of a private cross-wing pair. Deleting the packed edges therefore leaves a proper subgraph whose cover extends by the selections and whose packing extends by the listed triangles.

As controls, removing insurance at tips 3 and 6 in the all-absent child for code triple $(65640038,449419622,519742800)$ exposes a possible triangle through vertex 6, vertex 15 and an exterior vertex. Removing the optional edge between vertices 10 and 14 in the second present-edge child exposes the named triangle on $3,10,14$. The independent checker rejects both altered certificates.

This agent-assisted review covers the mapping from the emitted raw residuals to the certificates and the validity of their reductions in every permitted ambient completion. The independent product reviewer checked the preceding traversal and the wing prices supplying those residuals. Lean and Rocq coverage is ⬜ None. [Product review](../product-review/README.md) · [Combined verification record](../verification.md)
