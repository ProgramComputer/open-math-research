# A fork where two fixed centers cannot supply a Tuza reduction

There is a 29-vertex graph of maximum degree eleven and book number five in which no packing–cover reduction can mark exclusively edges incident to the original two centers or edges in five triangles. The centers share five neighbors. Together these seven vertices induce a clique with the four edges of a fork removed. Even complete knowledge of the graph leaves the fixed marking rule insufficient.

The graph itself satisfies Tuza's inequality. It has a cover of 31 edges and a packing of 20 triangles. A private four-clique also supplies an explicit reduction using different marks. The general conjecture and the fork case for arbitrary graphs remain open. [Proof and explicit reductions](proof.md) · [Graph and finite checks](graph.py) · [Original conjecture](https://doi.org/10.1007/BF01787705)

**Formal verification.** ⬜ None. An exact C++ enumeration verifies the 17-vertex obstruction on which the proof depends. A separate reconstruction and an agent-assisted review checked the restriction to that induced subgraph. [Verification record](verification.md) · [Review](review.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)
