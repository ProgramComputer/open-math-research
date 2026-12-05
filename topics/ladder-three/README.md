# Three-edge packings on two-row ladders

On a two-row ladder of length $n$, give weight $t$ to each connected piece with one, two or three edges. Count unordered collections of vertex-disjoint pieces, allowing unused vertices and distinguishing different edge sets.

**Proposed theorem.** For every $n\ge1$ the resulting polynomial has $n$ simple negative zeros, exactly one in each gap between consecutive zeros at length $n+1$.

[Alexandersson’s question, “Two-row ladders”, cap three](https://github.com/PerAlexandersson/RealRooted/issues/2646) · [Research and screening](https://github.com/ProgramComputer/open-math-research/issues/448)

[Proof](proof.md) · [Lean theorem](lean/LadderSolution.lean) · [Independent statement](lean/LadderStatement.lean) · [Exact certificates](checks/)

Stable Lean verification and independent review are in progress.
