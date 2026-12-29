# Strong equilibrium in unweighted Max-3-Cut

[Carosi et al., §7](https://arxiv.org/pdf/1810.09278v1#page=12) and [Gogoi, §4](https://arxiv.org/pdf/2610.04948v1#page=15) ask about existence without restricting to maximum cuts. Our proposed counterexample rules out every coloring. Three independent classes of 400 vertices force three different colors on the anchors. The remaining 55 players have only one possible pattern up to relabeling, and 50 of them can deviate together. Each gains one.

The [formal specification](lean/CutClaim.lean) defines payoffs as counts of differently colored neighbors. It asks for a connected simple graph of order 1,255 such that every coloring allows a nonempty coalition whose members all change and strictly improve. The proof supplies this at three colors. The original foundation is the weighted construction of Shi and the use of independent parts in the constructions of Gogoi and AFTD. See [issue #981](https://github.com/ProgramComputer/open-math-research/issues/981) for sources and exclusions.

The independent blind review of the three-color argument passed. Verification of the export and formal scope is in progress.
