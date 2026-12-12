# Verification record

**Formal verification.** ⬜ None. The result is a partial theorem about an edge-minimal counterexample of maximum degree at most eleven and book number at most five. The primary and independent checks use exact graph packings, covers, graph isomorphisms and complete finite site catalogues. [Proof](proof.md) · [Independent non-blind agent-assisted review](review/README.md)

On 12 December 2026 the primary full replay completed in a clean process with Python 3.13.5, Apple Clang 21.0.0 and the standard patch utility. It recovered all 712 archived records and their spoke identities and checked every final reduction. The independent site reconstruction checked all 37,640 one-center exclusions. An independent reviewer reconstructed the catalogues and tested all 64 ordered matchings of the eight final records by backtracking on the two distinguished roles, with the remaining link vertices uncolored. The reviewer also rebuilt and checked the possible identifications outside the common center’s neighborhood. The exact budget and coverage were checked on the resulting graphs.

| Finite stage | Result |
|---|---:|
| Labelled admissible sites | 71,405,479 |
| Site types, retained after the single-center test | 73,032 and 35,392 |
| Core templates and expanded local costs | 20,451 and 36,241,408 |
| Ordered comparisons including twelve relative tip orientations | 15,031,123,968 |
| Comparisons without a template | 623,858 |
| Canonical pairs before and after the six-edge degree-sequence test | 110,811 and 100,119 |
| Pairs with zero, one and two further six-four-clique spokes | 99,407, 704 and 8 |
| Pairs receiving explicit two-center reductions | 704 |
| Residual rows with no reverse occurrence | 6 |
| Remaining rows and distinct final glued graphs | 2 and 4 |
| Uncovered configurations with an adjacent pair of tight edges | 0 |

Each of the 704 literal packings and selections was checked after decoding the two exact center neighborhoods. The count of pairs with one further spoke happens to equal the number with literal reductions. The eight residual rows are determined by their keys rather than by this count. The scan included three cases with a further tight spoke only to a private vertex. Including these three extended the conclusion from edges on a common triangle to edges sharing any endpoint. The primary computations and the review use shared site-price routines at the numerical comparison stage. Both reconstructions check their conclusions against literal graph structures. [Exact catalogue counts](certificates/counts.json) · [Final witness data](certificates/glued.json)

From the topic directory run

```sh
python3 -B check.py
python3 -B review/run.py
```

The second command includes the independent singleton, catalogue and gluing checks. The shorter `python3 -B check.py --residual-only` starts from the archived 712 cases.
