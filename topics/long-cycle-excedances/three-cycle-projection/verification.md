# Verification record for the three-cycle projection

On December 2, 2026, the Python standard-library checker produced 78 positive height-and-aspect bounds and verified all 615 pairs left by the other six boxes. The unbounded box starts at $n=500$. The least lower bound among the direct checks is at $(251,63)$ and exceeds $12647/10^6$. Run `python3 -B boxes.py` in this directory to repeat the calculation. [Budget computation](boxes.py)

For the research checks, Lean is pinned to 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. In an environment with that mathlib on `LEAN_PATH`, run the following from a copy of the topic directory.

~~~sh
lean -DwarningAsError=true -o ThreeCycleCosineFloor.olean ThreeCycleCosineFloor.lean
lean -DwarningAsError=true -o Subdivision.olean Subdivision.lean
lean -DwarningAsError=true -o PointedCycleExp.olean PointedCycleExp.lean
~~~

All three commands passed on macOS arm64. The four declarations `companion_kept_square`, `weighted_cosine_floor`, `commonSubdivision_first` and `commonSubdivision_sum` print only `propext`, `Classical.choice` and `Quot.sound`. The first two give the lower bound on a perturbed companion product and a weighted cosine sum. The second file identifies the bin of each integer subcell and proves the soundness of a binwise upper bound. The complete application to the original adjacent permutation rows is pending.

The pointed exponential theorem `pointed_truncated_cycle_exp` expresses row size times a finite exponential-formula coefficient as a sum with one distinguished cycle. That theorem, `coeff_cyclePoint`, and `cyclePoint_pow` also printed only the three axioms listed above. The separate mathematical reviewer checked the multiplicities independently from labeled permutations and replicated both scalar minima for the preceding 120-exponent version at commit `90f1954`. [Pointed series](PointedCycleExp.lean) · [Review](https://github.com/ProgramComputer/open-math-research/pull/410#pullrequestreview-6159115090)

The hosted build at `59dc8da22968f7e5459aa9c46aeab9a82efcd951` replayed twelve project modules with the bundled Lean checker. Its endpoint `RepositoryQuotientAudit.original_three_cycle_projection` identifies the signed projection for the original old and successor enumerators whenever $2\le k\le n<4k$. It accounts for the four-cycle term when $n+1=4k$. The endpoint printed `propext`, `Classical.choice` and `Quot.sound`. Run `python3 verify_lean.py --plan` for the dependency closure, then use the setup and compile commands in the hosted log. The sign of this projection over the full range still requires an integrated proof. [Original equality](OriginalThreeCycleProjection.lean) · [Hosted build and replays](https://github.com/ProgramComputer/open-math-research/actions/runs/46980061322)

At `d8ef4aed6f2a5743caf17e49cc4e102c5ee41067`, the research build checked the complete first-companion sum on its physical cycle support, the two competing triple-product bounds, the signed successor boundary, all 146 rounded radial entries, the antitonicity of both radial tables and the rational subdivision geometry. I compared all 37 source and staged digests in the run with this commit. The 20 previously supplied modules also matched their current research sources. All seventeen topic modules replayed with the bundled checker. The 34 topic declarations in the axiom audit reported only the three standard axioms above or no axioms. The complete arithmetic sign estimate for these consecutive rows is still outside this Lean package. [Pinned build](https://github.com/ProgramComputer/open-math-research/actions/runs/46984346283) · [Complete verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/46984346283/artifacts/15662310137)

The report archive has SHA-256 `9338512a72f106353e22f12edf9087aad129304079d86eb2f97b98c658007b8a`. The extracted log has SHA-256 `dfb671940b763ad9dca0db437b98b3481cbc9d42015de98819819ee8b3edf7da`.
