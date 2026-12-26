# A degree recurrence and a uniform rank theorem

Partial results for [Cui, Ding and Wu, Conjecture 3.2, §3.7, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026. **⬜ None** for these results. The [existing formal reduction](../lean/README.md) does not verify these calculations.

## What the tests do

The [proposed all-degree argument](../assembly/README.md) bounds a determinant on spatial grids. Can one dispense with the grids and establish positivity directly? In total degrees $k=2n,2n+1$ and at any fixed weight ratio $0<t<1$, start with the maximizing square root $q$ and the auxiliary polynomial $B$ from [the continuation proof](../central/path.md), with the [even modification](../central/bend/bend.md) as needed.

**Algebraic test.** [Proposition 1](layers.md) is a sufficient test for obtaining a positive rule at the optimum on squares. It also characterizes positive rules supported on the full set of simple intersections when the leading forms are coprime. After a fixed choice of $B$, one tests a sequence of real symmetric matrices of order at most $n+1$. The common roots need not be located numerically.

**Initial rank.** The [even proof](evenrank.md) and [odd proof](oddrank.md) remove the first potential obstruction to that approach. With $t=(1-|\theta|)/(1+|\theta|)$ they exclude a common projective zero of the top homogeneous parts. Thus the shifted leading forms are independent through degree $2n$ in the case $\deg B=n+1$. Indeed a homogeneous relation would require a multiplier of $q_n$ of degree at least $n+1$. They also establish the initial rank required by the recurrence.

* For even $n\ge4$ the proof covers $0<t\le1$ and $0\le e\le t/n$. Section 3 treats the [effective choice](../central/effective-even/horizontal.md) separately. This distinction is necessary since that choice exceeds $t/n$ at $n=256,t=1$. The [rank review](rank/review.md) also handles $n=2,e=0$.
* For odd $n\ge3$ the proof covers $0<t<1$ and the exchanged degree $n$ second row at $t=1$. The latter has a different quotient dimension.

**What remains.** We need positive definiteness in the later layers for a suitable choice of the auxiliary polynomial, uniformly in $n,t$. At $n=6,t=1,e=4/9$ the first two new layers are positive, yet the third has a negative diagonal entry. Another choice passes at that same degree and weight. The [independent review](review.md) gives this exact obstruction to early stopping. It does not contradict the square conjecture.

## Reproduction

Use Python 3.13.5 with assertions enabled. Only the first two programs require SymPy, version 1.14.0 in our runs. From this directory run

```sh
python3 -B evenrank.py
python3 -B oddrank_uniform.py
python3 -B rank/verify_rank.py
python3 -B check.py
```

The first two checks expand fixed polynomials after partitioning the integer quadrant. Expect two passes for even orders, including the example, then 21 and six regions for the odd estimates. The [separate rank checker](rank/verify_rank.py) uses integer interpolation and a different partition. It checks four, 36 and nine regions. The [layer checker](check.py) reconstructs the quotient moments independently. Expect ten successful examples and two verified failures for specific auxiliary polynomials. All four programs passed.

The independent agent-assisted [rank report](rank/review.md) and [recurrence report](review.md) record the reviewed source identities. The floating-point exploratory scripts mentioned in the working note were not used to certify a sign. The exact examples above replace those probes for reproduction.

**Editorial record.** The reports give the pre-edit hash of `layers.md`. The installed SHA-256 is `aa5eb70d65ae77dd34676ade4cf7ddeeb026efd409fff98294b2c25e5384e735`. Integration moved the inverse recurrence into display math, removed indentation inside an equation and clarified the status of the note and the exploratory script. The formulas and proof are unchanged. The two rank arguments and all four checkers retain their reviewed contents.
