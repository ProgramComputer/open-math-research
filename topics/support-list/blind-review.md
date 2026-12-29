# Blind mathematical review of the support-list counterexample

**Verdict on 2026-12-29.** Pass. The proposed example disproves Conjecture 4.7 as printed. I found no mathematical gap. This agent-assisted review began with fresh context and an anonymized argument. I recorded the verdict before seeing a manuscript, formalization, prior verdict or attribution of the argument. The SHA-256 digest of the reviewed argument is `70104fd415fb6a5598d4a8c59f005591c2827c619dfd9f09faed42987dcdb552`.

## Scope and source

I read the rendered pages of Endre Csóka, *Limit theory of discrete mathematics problems*, arXiv:1505.06984v3, 20 June 2017. [Problem 4.1 and Conjecture 4.2, p. 18](https://arxiv.org/pdf/1505.06984v3#page=18) specify a uniform random subset of $k$ distinct indices and a nonnegative real allocation of unit total weight. Success means the sum on the subset strictly exceeds $d$. [Conjecture 4.7 and footnote 5, p. 20](https://arxiv.org/pdf/1505.06984v3#page=20) together with [the displayed list on p. 21](https://arxiv.org/pdf/1505.06984v3#page=21) require an optimum among the listed uniform allocations for every instance. The surrounding discussion and Figure 5 concern limits. The quantified conjecture itself has no asymptotic restriction.

For $n=22$, $k=3$, $d=5/33$ we have $1\le k\le n$ and $0<k/n<d<1$. The four expressions before rounding are $33/5$, $-33/23$, $99/5$ and $528/23$. The largest integers strictly below them, with the second odd and the fourth even, are $6,-3,19,22$. In particular the negative entry cannot serve as a support size. Including the constants and the shifts of $n$ and retaining only feasible sizes gives

$$
\lbrace 5,6,7,8,11,12,14,15,16,17,18,19,20,22\rbrace .
$$

There is no rounding ambiguity at these parameters. No input to rounding is integral. Also, $j/s=5/33$ with $1\le s\le22$ would require $33$ to divide $s$. Thus even a non-strict threshold would give the same counts for these uniform allocations. The source's distinction between supremum and maximum does not affect the argument. One feasible point strictly beating every proposed optimizer suffices.

## Independent check

I wrote [independent.py](independent.py) using rational weights and unordered triples. It checks feasibility and sums the three weights directly for each of the $1540$ subsets, independently of the binomial argument. A permutation of the coordinates induces a bijection of the subsets, so a prefix of each size covers every possible placement of that support.

Run `python3 independent.py` in this directory with Python 3.8 or later and the standard library. I ran it with Python 3.13.5. The successive counts for sizes $1$ through $22$ were

```text
210 400 571 724 860 980 350 448 552 660 770 880 988 364 455 560 680 816 969 0 0 0
```

I also checked the proposed analytical count. For a fixed required number of hits, enlarging a prefix preserves each winning triple. In the ranges 1 to 6, 7 to 13 and 14 to 19 the requirements are respectively one, two and three hits. The corresponding endpoint counts are $1540-560=980$, $78\cdot9+286=988$ and $969$. At size $12$ the count is $66\cdot10+220=880$. Larger sizes than $19$ require four hits. Hence size $13$ is the unique maximizing size among uniform supports, and it beats the best listed probability by $8/1540=2/385$.

The winning allocation itself has the form allowed in Conjecture 4.2. No comparison with every nonuniform allocation was made. The example neither settles Conjecture 4.2 nor determines the unrestricted optimum, even for this instance.

## Readability of the submitted argument

The proof is short and the three thresholds make the calculation easy to check. For a standalone presentation, state the optimization problem, show the four unrounded values and the legal list explicitly, and explain monotonicity by nesting prefixes within each range. These details make the negative odd rounding and the jump between ranges transparent. The comparison with all listed sizes should come before any discussion of the unrestricted optimum. This review covers the mathematical argument and independent arithmetic. It makes no claim about formal coverage.

## Additional blind review of the 37-site example

**Verdict on 2026-12-29.** Pass for all three finite support-list conjectures below. The second anonymized argument, with SHA-256 digest `98824483e158221b61dff88510c72be9cd49e12578330c3f3146929ebde54bc8`, arrived after the first verdict. I checked it against the primary sources and recorded this additional verdict before receiving the formalization or manuscript. There is no mathematical gap.

I compared the rendered statements in Endre Csóka's three versions.

* [2017 symposium proceedings, Problem 4.1 and Conjecture 4.2, printed p. 138](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=138), [Conjecture 4.5 and footnote 5, p. 139](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=139).
* [arXiv:1505.06984v2, 12 October 2016, Problem 3.1 and Conjecture 3.2, p. 4](https://arxiv.org/pdf/1505.06984v2#page=4), [Conjecture 3.5 and footnote 2, p. 5](https://arxiv.org/pdf/1505.06984v2#page=5).
* [arXiv:1505.06984v3, 20 June 2017, Problem 4.1 and Conjecture 4.2, p. 18](https://arxiv.org/pdf/1505.06984v3#page=18), [Conjecture 4.7 and footnote 5, pp. 20–21](https://arxiv.org/pdf/1505.06984v3#page=20).

All three formulations ask for a listed optimum for every finite admissible instance. They use the same strict success event and the same rounding conventions. The 2017 proceedings and v3 have identical lists. Version 2 also permits $n-r$ with $r$ in $\lbrace 24,21,18,15,13,12,9\rbrace$. For example, the 22-site comparison above cannot refute v2 because $22-9=13$.

In the second example $0<6/37<11/64<1$. Substituting the parameters into the four rounded entries gives $64/11,-32/21,384/11,800/21$ before rounding. The required predecessors are $5,-3,34,37$. The last predecessor must be odd since $37$ is odd. The short list therefore has precisely the feasible sizes

$$
\lbrace 5,7,8,11,14,17,20,23,26,27,30,31,32,33,34,37\rbrace .
$$

Version 2 adds $13,16,19,22,24,25,28$. Neither list includes $29$. No threshold tie occurs because $64j=11s$ would imply $64\mid s$. No input to rounding is integral.

I wrote [independent37.py](independent37.py) to enumerate the six-element index subsets for every support size. It scales the allocation and threshold by the positive integer $64s$, then adds the six scaled weights directly. It uses the binomial coefficient only to verify the total number of sampled subsets. Run `python3 independent37.py` with Python 3.8 or later and the standard library. My run with Python 3.13.5 checked $2{,}324{,}784$ subsets per size, or $86{,}017{,}008$ evaluations. The unique best uniform size was $29$, with $1{,}425{,}060$ wins. Size $5$ attained the largest remaining count, $1{,}418{,}592$, on both lists. This gives a strict probability advantage of $7/2516$.

For a short hand check, the minimum required number of supported indices rises from one through six on successive ranges ending at $5,11,17,23,29,34$. Within each range nesting the supports preserves every win. The respective endpoint counts are $1{,}418{,}592$, $1{,}370{,}974$, $1{,}363{,}536$, $1{,}377{,}838$, $1{,}425{,}060$ and $1{,}344{,}904$. At size $28$ the count is $1{,}261{,}260$. Sizes above $34$ cannot win. In particular, the two competing values have transparent derivations.

$$
8\binom{29}{5}+\binom{29}{6}=1{,}425{,}060,\qquad
\binom{37}{6}-\binom{32}{6}=1{,}418{,}592.
$$

The first counts subsets meeting the support in five or six positions. The second excludes the subsets avoiding a support of size five. This endpoint comparison and a separate line for size $28$ would make the proposed hypergeometric calculation easier to verify on paper. The example refutes each strengthened list. It leaves the unrestricted optimum and the original Kikuta–Ruckle conjecture undecided.

## Blind manuscript and infinite-family review

**Verdict on 2026-12-29.** Pass for mathematical correctness and readability. I read the anonymized TeX manuscript (SHA-256 `1e255cfd71d380ded4424cb3586efe9dd7559e0c7094b253ee7f0de037ed50f9`) independently of the Lean sources, after recording both finite verdicts. I checked the two examples and the stronger family theorem. The argument establishes exactly the claimed uniqueness among uniform support sizes. I found no substantive error.

### Family argument

Let $m\ge6$, $n=6m+1$ and $k=m$. The interval from $m/(6m-1)$ inclusive to $(m-1)/(6m-7)$ exclusive has positive width $1/((6m-1)(6m-7))$. The right endpoint of the block requiring $j$ hits is the greatest integer strictly below $j/d$. For $j<m$ this quotient is strictly above $6j-1$ and below $6j$. For $j=m$ it is strictly above $6m-2$ and at most $6m-1$. This gives the manuscript's endpoint sizes, including the lower threshold where strict rounding matters. The proposed sample at the last site of each prefix witnesses strict improvement over every smaller size in the block. There are enough empty sites since $n-s_j=6(m-j)+2$ for $j<m$ and $n-s_m=3$.

For transitions through $j=m-2$ there are six new sites. A loss requires exactly $j$ old hits and zero new hits. A gain requires $j-h$ old hits and $h+q$ new hits, with $h,q\ge1$ and $h+q\le6$. These patterns partition the changes and leave $\ell-q$ hits in the remaining group, where $\ell=m-j$. The loss count is positive. The two binomial ratios have rising denominators starting at $5j$ and $5\ell-3$, as printed. The factors in $F_h$ increase weakly for $j\ge h$ and its earlier values are zero. The $q=1$ term proves $G_h>0$. The coefficient identities below give $G_h(y)>G_h(y+1)$ at each positive integer $y$. Hence the gain-to-loss ratio increases weakly as $j$ increases. Once a difference is positive, all later six-site differences are positive. This permits ties before the first increase without affecting uniqueness of the final winner.

I checked the three endpoint probabilities by counting patterns on prescribed sites. With $z=n-m$, a pattern specifying $u$ particular sampled and $v$ particular missed sites has probability

$$
\frac{\binom{n-u-v}{m-u}}{\binom{n}{m}}
=\frac{m^{\underline{u}}z^{\underline{v}}}{n^{\underline{u+v}}}.
$$

The relevant events are missing all five occupied sites, missing all three empty sites, and missing at least seven of eight empty sites. The two positive differences in the manuscript give $P_{m-1}>P_1$ and $P_{m-1}>P_m$. Together with the sign comparison this rules out every earlier endpoint as well as the exceptional five-site transition. The largest fixed support is $26$, and neither list allows offset eight. The odd predecessor has negative argument. The last parity argument exceeds $n$ because $nd>m$ and $2d<1$, so its predecessor of parity $n$ is at least $n$. The remaining two rounded sizes are $5$ and $n-3$. Thus no permitted size attains the uniform maximum.

### Independent polynomial verification

I ran the manuscript's `python3 verify.py` and obtained its stated counts and coefficients. I separately wrote [independent_family.py](independent_family.py). Run `python3 independent_family.py` with Python 3.8 or later and the standard library. It evaluates the printed coefficients against exact rational values from binomial counts. For $r=6-h$ the numerator and denominator of $G_h$ have degree at most $r$ after collecting terms. Clearing both denominators in the first difference gives degree at most $2r$. I checked each identity at $2r+1$ distinct nonnegative integers. The marked-site formula bounds the degree of each cleared endpoint difference by eight. I checked nine distinct inputs per endpoint difference. All seven identities passed with Python 3.13.5. Polynomial uniqueness makes these checks exact for the entire domain.

### Readability

The introduction motivates the choice of support, explains both threshold endpoints, and gives a useful roadmap. The worked examples make the block reduction concrete before the proof uses it for arbitrary $m$. The gain and loss partition explains the ratio before the factorial notation carries the argument. The special last transition, the scope of uniqueness and the difference between the two source lists are clear. No external theorem or formal proof is needed to follow the manuscript.

Three optional edits would help a first reading. Call the four variable entries the four rounded entries, since the shifts also depend on $n$. Point out that $m=6$ in the family gives the 37-site example, with $6/35\le11/64<5/29$. For readers unfamiliar with sampling without replacement, the marked-site formula above explains the factors in the endpoint calculation. I found no substantive readability objection.

## Lean statement and proof review

**Verdict on 2026-12-29.** Pass for the complete 37-site disproof of both lists. I built the four anonymized modules from source with Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) using the supplied local mathlib environment. I then imported `Resolution`, inspected the elaborated statement and definitions, and ran `#print axioms Alloc.resolution`. The report contained exactly `propext`, `Classical.choice` and `Quot.sound`. The following commands give the build order with the configured Lean executable and its search path including this directory.

```sh
lean SupportClaim.lean -o SupportClaim.olean
lean Split.lean -o Split.olean
lean Counts.lean -o Counts.olean
lean Resolution.lean -o Resolution.olean
```

The reviewed input hashes are SHA-256.

```text
6957723f299a674d8a3e3b13e044fef27d9afd494b642c29c45ec45729e4bfd3  SupportClaim.lean
7cae81f2981feddb27c936dca7ed72fd3d08594172d0096da7f9990812cfd8b3  Split.lean
cc23fb9850c53801113576d5c58b3226d7960ee8902b66b969f05eca1bd3d25d  Counts.lean
d206a52903227215d589bc306ca24811232a820b4a8d7a55afba5851b87d80fe  Resolution.lean
```

The exported theorem `Alloc.resolution : Alloc.Claim` specializes the negation of the list assertions to $(37,6,11/64)$. I compared the following details with the original definitions.

* `valid` allows every nonnegative real allocation of total one on the 37 sites. Values of the function outside `range 37` affect neither validity nor winning. `wins` counts precisely unordered six-subsets whose sum strictly exceeds the threshold. Optimizing this count is equivalent to optimizing probability because each count has the same positive denominator $\binom{37}{6}$. The comparison in `optimal` ranges over all valid real allocations.
* `equal s` is the prefix allocation of the source, with indices shifted down by one. `below` tests $s<x\le s+u$ with $u=1$ or $2$ and the residue test is imposed for $u=2$. This exactly implements the strict predecessors as a membership test. A negative predecessor cannot satisfy the test at a feasible size. I inspected `Alloc.published` with explicit types and confirmed that $2\cdot6-37$ uses real subtraction. The short list and all seven extra shifts in `earlier` match the sources. The union in `Claim` is redundant but accurate because `earlier` already includes `published`.
* `fiber` proves the bijection splitting each sample at its support. The proof of `count` uses `mass`, `win_iff`, this bijection and the binomial identity to derive the finite sum from the actual subsets. `Resolution` checks feasibility at size $29$, its omission from both lists and the strict comparison with every other allowed size. The arithmetic uses kernel reduction. The contradiction applies the defining optimality comparison to the feasible size $29$.

This theorem suffices to refute all three universal support-list statements. It does not formalize the separate 22-site example, the infinite-family strengthening or a determination of the optimum over all allocations. The original Kikuta–Ruckle conjecture remains outside the claim. My checks covered the Lean build, source correspondence and axiom audit. Independent kernel replay and the separate export comparison belong to the publication verification record.

## Coordinator response

The revision calls the four entries rounded, explains why the 37-site example is the case $m=6$ and gives the marked-site probability before the endpoint comparison. It adds credits and a formal scope section. See the [verification record](verification.md) for the clean checks.
