# Large sizes for all minimum cycle lengths

Let $E_{n,k}(t)$ count the permutations of $[n]$ with every cycle of length at least $k$, by the number of strict excedances. This research build compares the rows at lower size $n$ and upper size $n+1$, with one fixed cutoff $k$. It targets strict interlacing of the complete lists of negative roots after dividing both rows by $t$, and weak interlacing of the original rows. [Alexandersson’s original statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

The combined Lean replay is pending. The two statements under verification cover every $k\ge8$ and $n\ge\max(k,10000)$, and every $k\ge5000$ and $n\ge k$. The second follows because $n<10000$ at these cutoffs implies $n<2k$. At $n=2k-1$ the successor can already have two cycles. The first-split theorem includes that pair. [Case split](OriginalAllLargeSizes.lean) · [First-split proof](../early-sector/README.md)

The middle ranges meet at $n=4k$ and $n=48k$. An old size at a boundary always compares with its successor at the same cutoff. [Small-aspect source](../small-aspect-interlacing/OriginalSmallAspectInterlacing.lean) · [Bounded-aspect verification](../angular-interlacing/verification.md) · [Wide-aspect source](../fourier-wide-interlacing/RepositoryWideInterlacing.lean)

## Statement comparison

A second specification filters the permutation sum by the least positive period of each label. It expresses both original polynomials as $t$ times nonzero scalar multiples of products of linear factors. The factor lists are strictly increasing, strictly negative and alternate, with the successor supplying both outer roots. These products account for every root with its multiplicity. [Specification in terms of cycle lengths](LiteralCycleLengthStatement.lean) · [Comparison declarations](AllLargeOriginalComparison.lean)

## Reproduction

Run from the repository root. The plan lists the source hashes, compatibility patches and frozen imports. The production command needs a fresh output directory, the pinned Lean 4.33.1 compiler on the path and network access for the locked dependencies. The common-pin driver uses mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Build driver](check.py) · [Common dependency verification](../common-pin/check.py)

~~~sh
python3 -B topics/long-cycle-excedances/lean/all-large-sizes/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/all-large-sizes/check.py /tmp/long-cycle-large-sizes-build
~~~
