# Weighted graph equivalence for capped ladders

This package verifies the graph interpretation of the twelve-stage marked transfer used in [issue #450](https://github.com/ProgramComputer/open-math-research/issues/450).

For any commutative semiring, any unmarked component weight $t$, and positive marked size $k$, `LadderMark.coeff_markedU_eq_markedAtSizeValue` identifies coefficient $k$ of `markedU t n` with the weighted sum over selected edge subsets of the original ladder with $n+1$ columns and distinguished components of $k$ edges. A term has weight $t$ to the number of unmarked components. The proof recovers the edge set and its chosen component from the transfer history, preserving multiplicities. The equality is restricted to positive marked size because the transfer may allow isolated marked vertices at degree zero.

`LadderMark.cappedTransfer_eq_original` identifies `cappedTransfer s n` with the original capped packing polynomial `Six.poly s (n+1)` under $3n+1\lt 2(s+1)$. Under this edge budget a selected subset has at most one component above the cap. The identity applies to any cap and width satisfying that bound. The root witnesses and their coverage of the cap range are separate parts of the all-cap classification.

## Lean coverage

- [CapCorrection.lean](CapCorrection.lean) proves the signed correction at $t=-1$ and the edge-count formula. [CapMarkedPolynomial.lean](CapMarkedPolynomial.lean) packages the signed coefficients.
- [LiteralMarkedPolynomial.lean](LiteralMarkedPolynomial.lean) proves the weighted graph correction. [MarkedColors.lean](MarkedColors.lean) separates a chosen component into a connected red piece and a vertex-disjoint white edge set.
- [MarkedLocal.lean](MarkedLocal.lean) verifies the local tables by exact enumeration. [MarkedRun.lean](MarkedRun.lean) encodes literal colored subgraphs in geometric column order. [MarkedRunRed.lean](MarkedRunRed.lean) proves that a successful terminal run of positive marked degree gives a connected red set.
- [MarkedInverse.lean](MarkedInverse.lean) identifies every marked mask bit with incidence to a red edge, recovers every mask and edge choice by re-encoding, and identifies both final exponents. [MarkedReindex.lean](MarkedReindex.lean) reindexes the weighted sum over accepted traces.
- [MarkedStage.lean](MarkedStage.lean) checks the phase-aware initial, transition and terminal weights of the compressed stages. [MarkedCompression.lean](MarkedCompression.lean) groups traces by stage and proves the coefficient equality. [GapBridge.lean](GapBridge.lean) applies that equality to the original capped polynomial.

The key graph and coefficient theorems were checked in Lean. Formal status for issue #450 is partial. This package contains no finite witness computations or analytic tail proof. It has no independent-kernel replay.

## Reproduce

From the repository root, stage into a fresh directory. The script takes the repository root and output directory as optional arguments. It stages existing `Six` and `FreeGraph` files from their topic directories and uses the toolchain and dependency pins from `shared/lean/publication`.

```sh
bash topics/ladder-caps/graph/prepare.sh "$PWD" "$PWD/.ladder-caps-graph"
cd .ladder-caps-graph
lake exe cache get
lake build CapMarkedPolynomial GapBridge
```

The shared pins at the staging revision specified Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The native research build used Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. For an environment with matching native Lean and prebuilt dependency libraries, use a fresh staging directory and run the following from the repository root.

```sh
export LADDER_LEAN_NATIVE_BIN=/path/to/lean/bin
export LADDER_LEAN_NATIVE_PACKAGES=/path/to/compatible/.lake/packages
bash topics/ladder-caps/graph/build-native.sh "$PWD/.ladder-caps-graph"
```

The native script builds every module in [modules.list](modules.list) into a new `obj` directory and reads no prior project objects. The staging inputs for the native check come from repository commit `e55fbe5605de7bb472a61c4167ceb8015b6c1d82`.
