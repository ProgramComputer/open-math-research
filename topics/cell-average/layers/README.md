# A degree recurrence, uniform rank and positive initial layers

Partial results for [Cui, Ding and Wu, Conjecture 3.2, §3.7, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026. **⬜ None** for these results. The [existing formal reduction](../lean/README.md) does not verify these calculations.

## What the tests do

The [proposed all-degree argument](../assembly/README.md) bounds a determinant on spatial grids. Can one dispense with the grids and establish positivity directly? In total degrees $k=2n,2n+1$ and at any fixed weight ratio $0<t<1$, start with the maximizing square root $q$ and the auxiliary polynomial $B$ from [the continuation proof](../central/path.md), with the [even modification](../central/bend/bend.md) as needed.

**Algebraic test.** [Proposition 1](layers.md) is a sufficient test for obtaining a positive rule at the optimum on squares. It also characterizes positive rules supported on the full set of simple intersections when the leading forms are coprime. After a fixed choice of $B$, one tests a sequence of real symmetric matrices of order at most $n+1$. The common roots need not be located numerically.

**Initial rank.** The [even proof](evenrank.md) and [odd proof](oddrank.md) remove the first potential obstruction to that approach. With $t=(1-|\theta|)/(1+|\theta|)$ they exclude a common projective zero of the top homogeneous parts. Thus the shifted leading forms are independent through degree $2n$ in the case $\deg B=n+1$. Indeed a homogeneous relation would require a multiplier of $q_n$ of degree at least $n+1$. They also establish the initial rank required by the recurrence.

* For even $n\ge4$ the proof covers $0<t\le1$ and $0\le e\le t/n$. Section 3 treats the [effective choice](../central/effective-even/horizontal.md) separately. This distinction is necessary since that choice exceeds $t/n$ at $n=256,t=1$. The [rank review](rank/review.md) also handles $n=2,e=0$.
* For odd $n\ge3$ the proof covers $0<t<1$ and the exchanged degree $n$ second row at $t=1$. The latter has a different quotient dimension.

## How many layers are positive?

Suppose the half degree $n$ is odd and the directional weights are equal. Here both equations have degree $n$, and the full test reaches $2n-2$. The layers refer to the additional polynomial degrees used to test the quotient. The following two arguments are independent of the spatial grid estimates.

* For every odd $n\ge3$, [Theorem 1](first.md) proves positivity through $n+1$. The new matrix has a symmetric and an antisymmetric part under exchange of the two axes. Interpolation controls the first and weighted squared differences control the second. At $n=3$ this already reaches the full quotient.
* For some absolute $c>0$, [Proposition 1](growing-sharp.md) proves positivity through $n+\lfloor c n^{1/4}\rfloor$. The [underlying argument](growing.md) first gives the sixth-root range. It works in cosine coordinates. Two cancellations reduce the error in the new moments enough for the fourth-root range. The constant is unspecified.

The [first-layer review](check/review.md), [growing-layer review](check/growing-review.md) and [fourth-root review](check/sharp-review.md) are independent agent-assisted checks. In the last proof the review caught a wrong coefficient. The corrected formula uses $2j+1$ from $C_j-C_{j-2}$. The reviewer checked the correction. The earlier drafts identified by the review digests precede the explanatory additions about the paired rows, the last entry, parity, small orders, and notation and link adjustments.

**What remains.** We need positive definiteness in the later layers for a suitable choice of the auxiliary polynomial, uniformly in $n,t$. At $n=6,t=1,e=4/9$ the first two new layers are positive, yet the third has a negative diagonal entry. Another choice passes at that same degree and weight. The [independent review](review.md) gives this exact obstruction to early stopping. It does not contradict the square conjecture.

## Reproduction

Use Python 3.13.5 with assertions enabled. For the rank and recurrence tests, only the first two programs require SymPy, version 1.14.0 in our runs. From this directory run

```sh
python3 -B evenrank.py
python3 -B oddrank_uniform.py
python3 -B rank/verify_rank.py
python3 -B check.py
```

The first two checks expand fixed polynomials after partitioning the integer quadrant. Expect two passes for even orders, including the example, then 21 and six regions for the odd estimates. The [separate rank checker](rank/verify_rank.py) uses integer interpolation and a different partition. It checks four, 36 and nine regions. The [layer checker](check.py) reconstructs the quotient moments independently. Expect ten successful examples and two verified failures for specific auxiliary polynomials. All four programs passed.

The independent agent-assisted [rank report](rank/review.md) and [recurrence report](review.md) record the reviewed source identities. The floating-point exploratory scripts mentioned in the working note were not used to certify a sign. The exact examples above replace those probes for reproduction.

**Editorial record.** The reports give the pre-edit hash of `layers.md`. The installed SHA-256 is `aa5eb70d65ae77dd34676ade4cf7ddeeb026efd409fff98294b2c25e5384e735`. Integration moved the inverse recurrence into display math, removed indentation inside an equation and clarified the status of the note and the exploratory script. The formulas and proof are unchanged. The two rank arguments and all four checkers retain their reviewed contents.

### Positive layers at equal weights

Use Python 3.13.5 with assertions enabled. Install SymPy 1.14.0 and mpmath 1.3.0. Run these checks from this directory.

```sh
python3 -B first_checks.py
python3 -B check/coefficients.py
python3 -B check/moments.py
python3 -B growing_checks.py
python3 -B check/growing-identities.py
python3 -B check/sharp-identities.py
```

The first two programs verify the polynomial inequalities by different exact methods. Expect 692 positive coefficients in the spectral test and 851, 861 and 816 in the three regions of the zero-shift test. The next program reconstructs the first layer numerically for odd $n$ from three through fifteen. It is a regression test only. The last three programs check algebraic identities with exact arithmetic. Expect two, five and seven passes, respectively. The optional exploration `python3 -B frpoly.py` illustrates the failure of a coefficient comparison before partitioning the domain. All seven programs ran successfully. Only the uniform proofs establish positivity.
