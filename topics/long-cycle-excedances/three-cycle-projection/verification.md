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
