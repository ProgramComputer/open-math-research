# Completing the bounded range from middle intervals

Let $E_{n,k}$ count permutations of $n$ labels whose cycles all have length at least $k$, by strict excedances. Put $P=E_{n,k}/t$ and $Q=E_{n+1,k}/t$. The Lean theorem reduces the original interlacing statement for $251\le n<10000$, $8\le k$, and $2k\le n\le20k$ to one interval in each middle angular cell. It uses the checked signed exterior roots on both sides of size 1000. [Original-row criterion](OriginalIntermediateSignCompletion.lean) · [Exterior roots below size 1000](../../small-row-windows/README.md) · [Exterior roots from size 1000](../all-aspect-exterior/IntermediateOrderedExterior.lean)

Write $H=\lfloor7\sqrt{n}/20\rfloor$ and $y_j=\exp(-\pi\cot(j\pi/n))$. For each $H+1\le j<\lfloor n/2\rfloor$, supply an interval $[l,u]$ strictly inside $(y_j,y_{j+1})$. The old row must have a zero at $-l$ if $l=u$, or opposite signs at $-l$ and $-u$ if $l<u$. The successor must satisfy

$$
(-1)^j Q(-l)>0,\qquad (-1)^j Q(-u)>0.
$$

An analytic proof can take $l=u$ at its signed old root. An exact finite certificate can instead give four polynomial signs at the two dyadic endpoints. The successor signs on the facing endpoints of consecutive windows are opposite. Continuity puts a successor zero strictly between them. Reciprocity, the checked central sign, and the degrees $n-2$ and $n-1$ complete the count. This argument allows the two types of evidence to meet at any rank. [Mixed windows](IntermediateMixedWindows.lean) · [Half-axis degree and reciprocity argument](../finite-halfaxis/RepositoryStrictHalfWindows.lean)

The reviewed ledger contains 541,199 gaps. In the range $251\le n<1000$, $k\ge8$, $4k\le n<20k$, exactly 540,468 of them occur, spread over 82,261 pairs with a nonempty ledger. This tally was obtained after verifying all 22 compressed hashes and the uncompressed stream SHA-256 `8f8115d4f203840560dd74f7cf12654d0bca00561c8ff473f27ed6af3f20a73e`. An independent integer replay now proves strict placement of both dyadic endpoints inside the stated cell for every one of these 540,468 records. Across all cutoffs, a boundary depends only on the reduced fraction $j/n$. Taking the tightest adjacent dyadic bounds for each fraction reduces all 1,080,936 comparisons to 12,795 distinct angular enclosures. A separate 320-bit Arb calculation passed before this integer replay. Lean now verifies the real angular enclosures for the 12,795 distinct fractions. Using the enclosure and sign witnesses at each original rank and proving the analytic signs in the other cells remain part of the formal completion. [Angular certificates and exact coverage](angular-fences.md) [Integer placement checker](check-phase-placements.py) · [Ledger and independent integer replay](../../intermediate/witness-ledger/README.md) · [Bounded-aspect argument](../../bounded-aspect/README.md)

### Why the integer enclosures are rigorous

The checker represents each real interval by two integers in units of $2^{-384}$. Machin’s identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and the alternating arctangent series enclose $\pi$. Sine and cosine use their alternating Taylor series on $[0,1]$. At each step the recurrence rounds the positive term in both directions and bounds the alternating remainder by the first unused term. Positivity of the sine lower bound permits division to enclose $x=\pi\cot(j\pi/n)$. For $e^{-x}$, halve $x$ until its upper bound is at most one. The positive exponential series has tail at most twice its first unused term, since subsequent ratios are at most one half. Inverting the positive enclosure and repeatedly squaring with outward rounding recovers the desired exponential. Comparing the resulting interval to the exact extremal dyadic endpoints gives both strict inequalities.

## Reproduction

With the repository research pin Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, run the following from the repository root with a fresh output directory.

```sh
python3 -B topics/long-cycle-excedances/lean/angular-interlacing/check-phase-placements.py
python3 -B topics/long-cycle-excedances/lean/angular-interlacing/check-mixed.py --plan
python3 -Bu topics/long-cycle-excedances/lean/angular-interlacing/check-mixed.py /tmp/long-cycle-mixed-windows
```

On 2 December 2026 the focused Linux build at `b013cbd5187730da11f396a256ed661fab96c979` compiled all 140 repository modules. The bundled Lean checker replayed five modules, including the original-row endpoint, and all nine audited declarations used only standard Lean axioms. The exact pins were Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and supplying permutation development `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The raw report in artifact `15643533412` has SHA-256 `013456461cb0d70fa0e75597dd5178cef0326789c9382cdd7f970491ee34d54c`. The endpoint remains conditional on the specified intervals. Full Lean verification of all cutoffs is pending. [Hosted build and axiom audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46947558550)
