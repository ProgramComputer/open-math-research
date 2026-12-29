# Real zeros for almost all binomial bound lists

**Reviewed partial theorem · [Issue 442](https://github.com/ProgramComputer/open-math-research/issues/442)**

**Formal verification** ⬜ None. The proof is on paper. The two Python checks use exact arithmetic.

In [Per Alexandersson’s companion conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2641), choose an integer $`j_i`$ between $`0`$ and $`d_i`$ in each row, with weight $`\binom{d_i}{j_i}`$. Multiply the weights and let the exponent of $`t`$ count distinct positive values chosen. Is the resulting polynomial always real-rooted? **The general question remains open.**

## Results

- **[Theorem 1](density.md#1-statement-and-main-idea).** For $`n\ge4`$ and $`D\ge2`$, the fraction of ordered lists in $`\{0,\ldots,D\}^n`$ whose polynomial fails to have $`n`$ simple negative roots is at most $`C n^6\log^2(D+1)/D`$ for an absolute constant $`C`$. The fraction tends to zero even when $`n`$ grows, provided $`n^6\log^2(D+1)=o(D)`$. This counts lists. It gives no proportion over graphs.
- **[Proposition 7](density.md#5-rays-and-a-failed-approach-to-the-universal-conjecture).** For fixed $`n`$ and bounds growing in distinct positive proportions, strict concavity of the interval scores gives eventual simple negative roots and the exponential rate of each root magnitude. The proof identifies a finite family of possible equality sets.
- **[Proposition 8 and the finite example](density.md#5-rays-and-a-failed-approach-to-the-universal-conjecture).** Deleting the bound 11 from $`(3,8,11,17)`$ breaks interlacing, although both polynomials have simple negative roots. There are such examples in every degree from five onward as well. Disjoint stars realize these as failures of last-vertex interlacing for ordered forests. This leaves open the possibility of inserting bounds in increasing order.

The [proof](density.md) compares each coefficient with the best partition of the sorted bounds into intervals. If a list with minimum and gaps at least four fails the root test, two distinct partitions must have nearly equal scores. [Section 4](density.md#4-measuring-near-ties) bounds the probability of these near ties by varying two adjacent bounds while keeping their product fixed.

## Reproduction

Use Python 3.10 or later with assertions enabled. Both scripts use only the standard library. From this directory run

~~~sh
python3 -B check_scores.py
python3 -B review/verify.py
~~~

The [first check](check_scores.py) prints the score tables and the two coefficient vectors. The [independent check](review/verify.py) recomputes the coefficients and signs by a different recurrence and brackets the optimal scores using rational arithmetic. It also tests 118 small forest profiles by direct enumeration and 168,454 path splices. Both commands must end in PASS. See the [independent output](review/audit.txt). The proof of the density bound requires no computation.

## Review and credits

ProgramComputer used OpenAI Codex for research, writing and verification. A separate agent with fresh context checked the statement, argument, readability and exact examples. The [review report](review/review.md) records the verdict and suggestions. The [historical manifest](review/frozen.txt) identifies the inputs before revisions. Its hashes describe the review copy.

The revised proof expands the sign test and the estimates at each scale, explains why the maxima inherit the derivative bounds, and specifies the growth parameter in the root limits. It also gives the forest interpretation and clarifies that the equality sets are individually smooth. These edits preserve the reviewed statements. The [source and search record](scope.md) distinguishes this result from earlier work on bounded entries and acyclic orientations.

29 December 2026 UTC · Research branch.
