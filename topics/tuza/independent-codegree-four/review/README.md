# Independent review of the independent-common-neighborhood class

**Verdict: accepted as a computationally checked partial theorem.** Every finite simple graph $G$ with maximum degree at most eleven, maximum edge triangle-codegree at most four, and an independent common neighborhood on each codegree-four edge satisfies $\tau(G)\leq2\nu(G)$.

This is an independent agent-assisted, non-blind review. **Lean/Rocq coverage: ⬜ None.** It does not settle Tuza's conjecture for arbitrary graphs or the full maximum-degree-eleven case. No priority conclusion is claimed.

The [peer report](peer-review.md) checks the small-component and singleton prerequisites, lower-codegree spoke certificates, wedge reversal, global pruning, completeness of the chosen three-center sectors, all supplied positive witnesses, ambient extension and the final hereditary-class induction. The review uses separately written matching-first programs and a new colored-graph model census. It imports no producer code and needs no research scratch files.

Reproduce from the repository root with Python 3.10 or later, a C++17 compiler, and nauty `geng`:

```sh
python3 topics/tuza/independent-codegree-four/review/verify.py --geng /absolute/path/to/geng
```

The recorded complete run took approximately 108 seconds. Builds use temporary directories. The [verification record](verification.json) records the checked files, environment, generator hash and all counts. Graph-class generation through order eleven relies on nauty; it is not independently kernel-verified. The tested executable came from a nauty 2.6 source tree and has the SHA-256 recorded there.

The portable replay uses full-component singleton reductions, including three augmented removals, followed by matching-only partial-spoke pair tests at every independent root. It computes the two-type fixed point directly from the 88-type domain. It then regenerates 617,984 fixed-angle glue combinations, 36,364 labelled models and 368 center-fixed isomorphism classes, and directly verifies a transported certificate on every labelled model.

[Pruning data](pruning-data.json) and [explicit positive certificates](certificates.json) are bundled. [Pruning implementation](pruning.py) · [Model generation and certificate replay](models.py) · [Top-level verifier](verify.py)
