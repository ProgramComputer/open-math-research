# Original coefficient increment from the two-cycle threshold

Fix $1500\le k$ and $2k\le n$. For every positive color count $p$,
the normalized acceptance increment, multiplied by $p$, lies between
zero and $p/(n+1)+(57/100)/\sqrt{k}$.
[Acceptance theorem](OriginalIntermediateGridPeak.lean)

For $n\le10000$ and $4p^2\le n$, let
$\alpha_m=[t^p]E_{m,k}(t)/p^m$ for the original minimum-cycle
permutation enumerator. Then

$$
-10^{-6}\le p(\alpha_{n+1}-\alpha_n)
\le \frac{p}{n+1}+\frac{57}{100\sqrt{k}}+10^{-6}.
$$

For $d=k-1$, the binomial modal mass is bounded by two fifths
of the reciprocal standard deviation. The two square-root ratios
are at most $1001/1000$ and $99/70$. Their product with two fifths
is $99099/175000<57/100$. The existing unimodal grid estimate,
literal insertion coupling, and color-transform error transfer
this bound to the original coefficients. The result is an absolute
increment estimate. Relative comparisons with a central old
coefficient are a subsequent obligation.
[Mode bound](../../color-load-bounds/IntermediateBinomialPeak.lean) · [Original coefficient theorem](OriginalIntermediateStep.lean)

## Verification

Lean 4.33.1 compiled 47 repository modules, replayed the three changed
modules, and audited 10 declarations in the hosted run. The source and
staged compiler-input hashes of all 47 matched the local driver plan.
The two new endpoints
`RepositoryQuotientAudit.intermediate_acceptance_step_two_cycles` and
`RepositoryQuotientAudit.original_intermediate_normalized_step_two_cycles`
use only `propext`, `Classical.choice` and `Quot.sound`.
[Hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46915120186)

The tested commit is `dc9c5eabbb19f64c946e41d77e68ae5bbf4482a1`.
Lean is pinned at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Bowen Zuo's
supplying cutoff-six project at
[`46dc6e9`](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554).
The hosted log SHA-256 is
`dd7c1826ae1c40a24a4edb3c04236d1bc34639d25f86c2d928e35408188f77ff`.
[Log artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46915120186/artifacts/15622949120)

With Lean 4.33.1 and Lake on the path, run the driver from the
repository root. The authenticated import archive is optional.

~~~sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-small-aspect-coefficient-step.py /tmp/small-aspect-coefficient-step
~~~
