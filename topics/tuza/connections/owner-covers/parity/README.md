# When fair payments fail for a tree of leg pairs

**[Reviewed](review.md) obstruction and conditional result.** For a maximum packing of triangles with a private page on one base of every owner, the [pure type-one question](sources.md) asks if buying those bases and at most one additional packed edge per owner on average always suffices. A distribution paying every leg with probability at most half would be enough. This stronger plan fails even when the pairs of legs to be covered form a tree with isolated vertices and just one more triangle needs covering.

* [The tree family and the exact marginal bound](spine.md) give an infinite family of maximum packings. The first has seven owners. The optimal maximum marginal is $5/9$ there, yet five legs together with the seven bases suffice. Proposition 2 tests arbitrary fair laws when every remaining triple meets at most two pair components.
* [The affine coupling test](affine.md) allows individual payments to differ. It tests whether affine functions of the type 3 cut bits and extra independent bits meet the specified triangle requirements and cost target. Its linear step verifies a proposed choice of parity equations. The search over those choices can be exponential.
* [Source comparisons](sources.md) distinguish the obstruction from earlier examples. Neither Candidate T1 nor [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343) is settled here.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for research, writing and checks. No priority claim.

## Reproduction

Use Python 3.10 or later with assertions enabled, the standard library, and a shell with diff. From this directory run each check.

~~~sh
python3 -B spine.py | diff -u spine.log -
python3 -B check.py | diff -u check.log -
~~~

Expect no output from either comparison.

The [family checker](spine.py) reconstructs all triangles for even $r$ from 4 through 20 and tests the stated distribution. For $r=4$ it also computes the packing number by including or excluding triangles and searches every subset of the 14 legs. The [log](spine.log) records 2,384 covers in 16,384 subsets, with minimum cost five both on the spine and overall.

The [parity checker](check.py) compares pointwise coverage with the subset identity for all 4,368 ordered lists of one through three affine forms in three bits. It checks the linear test against enumeration for 5,489 systems with two adjustable positions, two parameter bits and up to three distinct equations, including rows with zero left side. For 171 families of one or two constraints on two adjustable positions and three given core positions, it compares all attainable cost balances and the individual marginal test against direct enumeration. Two auxiliary bits suffice in this last enumeration because two affine forms have at most two linearly independent coefficient vectors on the auxiliary bits. The [log](check.log) also records the two worked examples.

These finite checks supplement the general written arguments.
