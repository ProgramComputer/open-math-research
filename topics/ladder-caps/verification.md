# Lean verification of the finite-cap classification

The [formal specification](classification-lean/CapClassificationIntended.lean) uses one factor of $t$ for each connected, vertex-disjoint piece of the original two-row ladder. It asserts simple negative zeros and strict consecutive interlacing at every positive width exactly when the positive finite cap is at most five. It also asks for a complex zero off the real axis for every cap of at least six.

| Component | Declaration |
| --- | --- |
| Graph against marked transfer | `LadderMark.coeff_markedU_eq_markedAtSizeValue` |
| Finite obstructions, caps six through 265 | `LadderMark.Finite.finite_graph_witness_range` |
| Normalized signed lower bound | `CapSum.actual_lower` |
| Omitted-width upper bounds | `SignedRows.short_outside`, `SignedRows.long_outside` |
| Unbounded obstructions from the original graph | `CapSum.large_cap_witness` |
| Combined theorem at the separately specified type | `FiniteLadderCap.intended` |

Research builds use Lean 4.33.1 and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The native checks of the graph correspondence, signed lower bound, both omitted-width bounds and the original-graph theorem for caps of at least 266 report `propext`, `Classical.choice` and `Quot.sound`. The hosted build uses the tracked [Lean toolchain](../../shared/lean/publication/lean-toolchain) and [dependency manifest](../../shared/lean/publication/lake-manifest.json).

[Graph build](graph/README.md) · [Finite checker](finite-lean/README.md) · [Unbounded cap proof](large-lean/README.md) · [Combined verification](classification-lean/README.md)


Lean 4.36.0 checked the finite range and the original-graph theorem at caps of at least 266. It accepted the combined declaration at research head `ececbf3` with the standard axioms. The export type comparison and independent kernel replay are in progress. [Finite range](https://github.com/ProgramComputer/open-math-research/actions/runs/48939907341/job/150527489460) · [Unbounded range](https://github.com/ProgramComputer/open-math-research/actions/runs/48946096938) · [Combined audit](https://github.com/ProgramComputer/open-math-research/actions/runs/48950820276)
