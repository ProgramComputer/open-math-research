# Aspect-eighteen verification

Lean checks `RepositoryQuotientAudit.original_intermediate_aspect18_interlacing` for $1000\le n<10000$, $50\le k\le454$ and $18k\le n\le20k$. Its old and successor polynomials are the literal original permutation enumerators at sizes $n,n+1$ and the same cutoff. The check proves strict negative-root interlacing after division by the common zero, with old quotient degree $n-2$, and weak interlacing before division. This covers the stated aspect-eighteen theorem. The all-cutoff verification remains partial. An independent agent reviewer checked the scope, root orientation and pair count. [Lean declaration](OriginalIntermediateAspect18Interlacing.lean) · [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#permutations-with-long-cycles) · [Scope review](https://github.com/ProgramComputer/open-math-research/pull/414#pullrequestreview-6160835607)

## Pinned build

The Linux build passed at commit `4d0212d0eab4e157c24a2d8d34ec7a93cbf4e3e8` with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and supplying project `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The build and axiom checks use these exact pins. [Build](https://github.com/ProgramComputer/open-math-research/actions/runs/46988302535) · [Raw report](https://github.com/ProgramComputer/open-math-research/actions/runs/46988302535/artifacts/15665539292)

The reconstruction matched the 315 tracked source and staged-input hashes, including the recorded compiler ports, and all 328 regenerated module hashes. Lean's bundled checker replayed 23 entry points, including the generated ledger and the final theorem. All 62 named declarations used only `propext`, `Classical.choice` and `Quot.sound`. The raw report has SHA-256 `e8e0cb5235666ef16b7cac89739fbfd54c417c16851b0d04c5eba706c8ed9d17`.

Run the following commands from the verified checkout with Lean 4.33.1 on the path and a fresh build directory.

~~~sh
python3 -B topics/long-cycle-excedances/aspect-18/generate_amplitude.py
python3 -B topics/long-cycle-excedances/aspect-20/middle/minor-residues/check_boxes.py --aspect18
python3 -Bu topics/long-cycle-excedances/aspect-18/check.py /tmp/omr-aspect18-proof
~~~

The half-open slab $18k\le n<20k$ contains 203,790 old size and cutoff pairs. Counting the rows at $n=20k$ would include 405 pairs already in the aspect-twenty theorem.

~~~python
assert sum(
    max(0, min(9999, 20*k-1) - max(1000, 18*k) + 1)
    for k in range(50, 455)
) == 203790
~~~
