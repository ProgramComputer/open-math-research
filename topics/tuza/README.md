# Tuza triangle packing–covering conjecture

**Status.** The general triangle packing–covering conjecture remains open in the sources searched. Two local reductions have passed independent agent-assisted review. **Formal verification is ⬜ None** for all results here.

For every finite simple graph $G$, Tuza asks whether the minimum number $\tau(G)$ of edges meeting all triangles is at most twice the maximum number $\nu(G)$ of edge-disjoint triangles. [Primary statement](https://doi.org/10.1007/BF01787705) · [Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) · [Eligibility and source checks](eligibility.md)

## Reviewed reductions

- If an edge has four common neighbors inducing a diamond, and each endpoint's link component containing the opposite endpoint has at most six private vertices, the two sets of spokes into those components reduce. Every edge of the ambient graph must be in at most four triangles. The endpoint condition holds for maximum degree eleven. Two explicit core packings handle all 3,620 admissible side patterns. [Proof and reproduction](diamond-neighborhood.md) · [Independent review](review/diamond-independent-review.md)
- Under the same triangle bound, if $x$ has octahedral link and its degree-eleven neighbor $u$ has connected link, then $\{u\}$ or $\{x,u\}$ reduces. The independent audit covers all 111,448 admissible contact patterns, including 716 patterns represented by 56 residual orbits. [Proof and reproduction](octahedral-neighbor.md) · [Independent review](review/octahedral-independent-review.md)

The [current investigation](next-step.md) concerns four-edge common-neighbor graphs. A [failed arbitrary-pair approach](codegree-four-obstruction.md) illustrates the role of the structural hypotheses. [Verification record](verification.json)

## Subcubic replication

The [8,095-graph census](subcubic-links.md) replicated both the three non-WKE graphs and a degree-eleven consequence already in Kandasamy’s supplementary text. Tsujimura subsequently reported a stronger density bound. We stopped work on the subcubic case when the source comparison established this overlap. [Kandasamy’s pinned verification archive](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, arXiv:2611.11128v2, Theorem 1.1 and §1.1](https://arxiv.org/html/2611.11128v2#S1)

## Reproduce the core computation

Python 3.10 or later is sufficient. Build `geng` from the pinned nauty source revision in `verification.json` with `./configure --enable-tls` and `make -j2 geng`, or supply a compatible installed `geng`. Then run from the repository root:

```sh
python3 topics/tuza/code/link_census.py --geng /absolute/path/to/geng --max-order 11 --output-dir topics/tuza/results
python3 topics/tuza/code/petersen_pair.py --output topics/tuza/results/petersen-pair.json
python3 topics/tuza/code/reduction_search.py > topics/tuza/results/codegree-four-blocks.json
```

The computation depends on nauty's graph enumeration for completeness. Its WKE decisions and certificates use exact integer operations. No Lean or Rocq verification of the classification or graph theorem is available.

[Complete-graph pair obstruction](complete-pair-obstruction.md): a written counting argument shows that no pair of vertices in $K_n$ is reducible for $n\geq12$. It includes packings using triangles outside the marked set. Review is pending; this is a limitation of endpoint-pair reductions, not of Tuza's inequality.

## Independent octahedral audit

```sh
python3 topics/tuza/review/octahedral-independent-check.py --geng /absolute/path/to/geng
```

The standalone checker imports no submitted search code. It verifies all six-vertex private graph classes against all 32,768 labeled graphs, then replays reductions on all 111,448 admissible contact patterns. See the [review](review/octahedral-independent-review.md) for exact scope and source/build limits.
