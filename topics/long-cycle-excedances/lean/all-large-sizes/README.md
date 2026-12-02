# Large sizes for all minimum cycle lengths

Let $E_{n,k}(t)$ count the permutations of $[n]$ with every cycle of length at least $k$, by the number of strict excedances. For compatible lower and upper sizes $n,n+1$ at the same cutoff, Lean proves that the complete root lists of $E_{n,k}(t)/t$ and $E_{n+1,k}(t)/t$ are simple, strictly negative and strictly interlacing. Restoring the common simple zero gives weak interlacing of the original rows. [Alexandersson’s original statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

**Formal verification**　🟩 Full · Lean 4 for the two stated ranges. The checked theorems cover every $k\ge8$ and $n\ge\max(k,10000)$, and every $k\ge5000$ and $n\ge k$. At cutoff $5000$, the pair $(9999,10000)$ is handled by first split, with two cycles already possible in the successor. At larger cutoffs, every $n<10000$ is in the one-cycle range of the lower row. [Case split](OriginalAllLargeSizes.lean) · [First-split proof](../early-sector/README.md) · [Verification and review](verification.md)

The middle ranges meet at $n=4k$ and $n=48k$. An old size at a boundary always compares with its successor at the same cutoff. [Small-aspect source](../small-aspect-interlacing/OriginalSmallAspectInterlacing.lean) · [Bounded-aspect verification](../angular-interlacing/verification.md) · [Wide-aspect source](../fourier-wide-interlacing/RepositoryWideInterlacing.lean)

## Statement comparison

A second specification filters the permutation sum by the least positive period of each label. It expresses both original polynomials as $t$ times nonzero scalar multiples of products of linear factors. The factor lists are strictly increasing, strictly negative and alternate, with the successor supplying both outer roots. These products account for every root with its multiplicity. [Specification in terms of cycle lengths](LiteralCycleLengthStatement.lean) · [Comparison declarations](AllLargeOriginalComparison.lean)

The added finite-criterion source states that the strict original comparison for all $k\ge8$ is equivalent to its restriction to $8\le k<5000$ and $k\le n<10000$. Its composed audit is pending. The finite criterion is a reduction for the original claim in this cutoff range. [Criterion source](AllLargeOriginalComparison.lean) · [Composed audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46905439332)

## Reproduction

Run from the repository root. The plan lists the source hashes, compatibility patches and frozen imports. The production command needs a fresh output directory, the pinned Lean 4.33.1 compiler on the path and network access for the locked dependencies. The common-pin driver uses mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Build driver](check.py) · [Common dependency verification](../common-pin/check.py)

~~~sh
python3 -B topics/long-cycle-excedances/lean/all-large-sizes/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/all-large-sizes/check.py /tmp/long-cycle-large-sizes-build
~~~
