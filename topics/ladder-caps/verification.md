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

## Publication checks

Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` built `FiniteLadderCap.intended` from the original graph definition. Its exported type is exactly the separately specified `FiniteLadderCap.Intended.statement`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Publication export and type comparison](https://github.com/ProgramComputer/open-math-research/actions/runs/48966739427/job/150617941479)

Both kernels accepted the release export and all 65,303 declarations in its dependency closure. The independent Rust checker was the release-bundled Nanoda at `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. The two jobs verified the export SHA-256 `7634ce38f1b72d28a9b59e00438a8dc008935dab3dce981890d98e2d3472b5f4` before replay. The research and publication builds produced byte-identical tapes. [Lean replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48966739427/job/150619103766) · [Nanoda replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48966739427/job/150619103750) · [Research audit](https://github.com/ProgramComputer/open-math-research/actions/runs/48964981019)

The first combined job built the theorem and stopped at its two-hour limit during export. The checked publication represents finite integer checkpoint literals in blocks and retains the same graph and recurrence obligations. An agent-assisted review regenerated every finite witness sign and checked the large-cap inequalities against the statement. A separate reviewer checked the compact encoding and rebuilt the general integer round-trip theorem. [Initial run](https://github.com/ProgramComputer/open-math-research/actions/runs/48950820276/job/150565014868) · [Blind mathematical review](https://github.com/ProgramComputer/open-math-research/blob/e809898961d9b6cc69e0f159899f0322c0a6fc92/topics/ladder-caps/review/classification-blind.md) · [Independent encoding review](https://github.com/ProgramComputer/open-math-research/blob/e809898961d9b6cc69e0f159899f0322c0a6fc92/topics/ladder-caps/review/compact-jets/README.md)

The source archive contains 286 staged Lean files from the dependency closure at verified `main` commit `e809898961d9b6cc69e0f159899f0322c0a6fc92`. The public ZIP has SHA-256 `fee482df554cab707ad8119f0cacf28433018d949f5d26628e2598654787ed2b`. [Version DOI 10.5281/zenodo.25124472](https://doi.org/10.5281/zenodo.25124472) · [Zenodo record](https://zenodo.org/records/25124472)

## Manuscript verification, December 22, 2026

[Theorem 1 (PDF)](paper.pdf#page=1) · [Source](paper.tex) · [Build and certificate commands](README.md#manuscript-and-certificate-checks)

The [classification theorem](classification-lean/CapFinalClassification.lean) gives the equivalence and a nonreal zero for every larger finite cap. For the additional width bound see [`CapSum.large_cap_witness`](large-lean/CapActualWindow.lean#L13) and [the definition of the integer window](large-lean/CapEndpointWindow.lean#L9). The formal proof uses a recurrence and rational evaluation bounds. The manuscript derives the same obstruction with a pole calculation and six moments. The Lean claim concerns the mathematical result. It does not certify each intermediate analytic estimate.

Tectonic 0.17.0 built the self-contained source without unresolved references or overfull boxes. The [table check](checks/verify_paper.py) matched all 260 pairs with the audit inputs. The [independent sign audit](review/classification-audit.py) regenerated all 260 negative signs. Table 1 uses width eight for cap eight, as in that audit. The earlier [finite table](../ladder-three/classification/witnesses.json) uses width seven. Both witnesses work.

The four scripts in `checks/` for the marked counts, pole, moments and aggregate bounds passed. With Python 3.13.5 and SymPy 1.14.0, [the independent symbolic check](review/check_estimates.py) bounded the normalized pole coefficient between 0.05118 and 0.05120. It also gave a closing error below 0.017803 at cap 266. The manuscript revision changes no formal proof source or archive.
