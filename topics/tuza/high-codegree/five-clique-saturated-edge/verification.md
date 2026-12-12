# Verification of the five-clique saturation theorem

**Checked statement.** In an edge-minimal counterexample of maximum degree at most eleven and book number at most five, each five-clique contains an edge in five triangles. The conclusion also bounds the number of five-cliques by the number of edges in five triangles. A minimal counterexample with five-cliques containing these edges remains possible under this theorem. **Formal verification is ⬜ None.** [Proof](proof.md)

The combined replay uses the 66 orbits with no pair repeated in the independently checked earlier contact census. For the 61 orbits where the earlier test succeeds, run its verifier to reconstruct every witness. For the five remaining orbits the new program checks the contact sets, every core edge and packing, the whole link domain and every signed local budget. From this directory run the following commands with Python 3.10 or later and a C++20 compiler.

```sh
python3 -B ../five-clique-pages/verify.py
python3 -B verify.py
python3 -B review-pair/run.py
sh triple-endpoints/run.sh
python3 -B review-whole/run.py
```

For three contacts of size two at a center, the 20,364 slot-graph orbits give 7,244 explicit one-center reductions and 168 retained orbits after structural filtering. For four contacts the same orbit count gives 7,107 reductions and 449 retained orbits. The one-center witness routine is drawn from the earlier independent five-clique intersection review. Nonempty slot-graph products are small once they are projected onto the actual template coordinates. The final product sizes are 36, 8, 2, 9 and 6. The three centers seeing a triple contact need only the explicit purchase of all their unpaid occupied spokes. [Earlier witness implementation](../six-minus-edge/review-mixed/sites.cpp) · [Current replay](replay.txt)

The independent pair-contact reviewer enumerated all $2^{21}$ labeled rim graphs for each degree and regenerated the survivor lists. A second local price formula fixes the purchased spokes and uses matching calculations. Adding achievable price vectors and retaining coordinatewise maxima checks the simultaneous five-wing inequality without the producer’s product partition. The worst optimal template charge is zero for each of the three pair-only profiles. [Reviewer’s argument and implementation](review-pair/README.md)

The separate two-center proof handles the triple contact by using elementary spoke purchases at its three centers. It covers 1,385,637 labeled endpoint links when the edge $34$ has no contact and 1,326,851 when it has a contact. A whole-theorem reviewer reconstructed 2,544 labeled contact families and recovered all 66 orbits, compared their decisions with the earlier matching test, reconstructed all twenty literal packings, and confirmed the five product inequalities. This was an agent-assisted mathematical and computational review. [Broader endpoint proof](triple-endpoints/README.md) · [Independent whole-theorem review](review-whole/README.md)

The earlier five-clique reduction assumed every edge of the ambient graph was in at most four triangles. That argument used the resulting upper bound of three induced edges among four common neighbors and excluded triple contacts. The present proof allows five-triangle edges on spokes and elsewhere in the ambient graph and explicitly handles triple contacts. The nearby external results report the factor two for maximum degree ten and factor $8/3$ in general. On 12 December 2026, searching the terms “Tuza,” “five-clique,” “five triangles,” “triangle transversal,” “saturated edge” and “maximum degree eleven” on the web, GitHub and indexed X pages yielded no independently identified resolution of this local claim. Search-index access and private or unpublished work limit any priority assessment. [Prior book-four reduction](../../five-clique/README.md) · [Kandasamy, v1](https://arxiv.org/abs/2610.15269v1) · [Vuong, v1](https://arxiv.org/abs/2612.12882v1) · [Earlier literature review](../six-minus-edge/literature.md)
