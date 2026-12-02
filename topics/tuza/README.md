# Tuza triangle packing–covering conjecture

**Status:** original conjecture open in the searched sources; one reviewed local reduction lemma and a proposed partial theorem. No full resolution claimed.

**Formal verification:** ⬜ None. No Lean or Rocq theorem is claimed.

For every finite simple graph $G$, is the minimum triangle edge transversal $\tau(G)$ at most twice its maximum edge-disjoint triangle packing $\nu(G)$?

[Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) · [Primary statement](https://doi.org/10.1007/BF01787705) · [Eligibility and source checks](eligibility.md)

This topic is separate from the repository’s earlier polynomial and matroid investigations. Reported external proofs through maximum degree ten are credited in the eligibility record; this project does not claim or formalize those results.

The first investigation concerns the subcubic eleven-vertex links named as an obstruction in Kandasamy’s 2026 degree-ten paper, §6. Its purpose is to test whether local matching reductions can extend uniformly. A finite census by itself is not a partial proof of the full conjecture.

## Current proof attempt

[Proposed partial theorem](subcubic-links.md): if the maximum degree is at most eleven and each edge is in at most three triangles, then $\tau(G)\leq2\nu(G)$. It combines a finite eleven-vertex link classification with the attributed Puleo–Kandasamy reduction mechanism. [Verification record](verification.json). Independent review is in progress.

[Codegree-four obstruction](codegree-four-obstruction.md): an exact local optimization explains why an arbitrary endpoint pair need not reduce. Known minimal-counterexample conditions already exclude this example.

[Next unresolved mathematical step](next-step.md): handle an octahedral degree-six link next to a degree-eleven vertex. The direct matching cases and all 56 residual orbits now have certificates, yielding a [local reduction lemma](octahedral-neighbor.md). Its [independent audit passed](review/octahedral-independent-review.md), with all 111,448 admissible patterns replayed. It is separate from the subcubic-link theorem.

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
