# Independent statement comparison for the total degree conjecture

**Agent-assisted review, 26 December 2026.** The two formal statements are equivalent. This check proves no instance of the conjecture and supplies no counterexample. It covers the ordinary total degree space only.

## Source and independence

Shumo Cui, Shengrong Ding and Kailiang Wu state [Conjecture 3.2 in §3.7, printed p. 20 of arXiv:2212.05045v1, 9 December 2022](https://arxiv.org/pdf/2212.05045v1#page=20). I read the source, wrote and compiled [OriginalOCAD.lean](OriginalOCAD.lean), then saved its [SHA-256 digest](independent.sha256) before opening the project’s Lean files on this conjecture. The digest is `33038337538a3fd7c0d4fbf09fbbafb3965bffa67cf9ff316a9cc8f755afd250`.

For each positive integer $k$ and each real $-1\leq\theta\leq1$, the authors ask whether the infimum over all polynomials of total degree at most $k$ nonnegative on the closed reference square equals the infimum over squares of polynomials of total degree at most $\lfloor k/2\rfloor$. They also require a nonzero polynomial $q$ of that smaller degree bound whose square attains the first infimum. The constant polynomial $1$ has cell and paired edge means equal to $1$, so its ratio is $1/2$ even at the endpoint weights. The attained value in the claim must therefore be finite.

The independent statement uses finite lists of monomials with real coefficients. A list represents the sum of its terms, so repeated exponent pairs and cancellations are allowed. A witness must evaluate to a nonzero value somewhere in the real plane. Over the infinite field of real numbers this is equivalent to requiring a nonzero polynomial. The degree bound on each listed term admits every polynomial of the specified degree by its monomial expansion.

The normalization follows [§3.3, p. 11](https://arxiv.org/pdf/2212.05045v1#page=11) and [equation (3.20), p. 12](https://arxiv.org/pdf/2212.05045v1#page=12). The mean of $x^n$ on $[-1,1]$ is $(1-(-1)^{n+1})/(2(n+1))$ by evaluating its antiderivative at the endpoints and dividing by the interval length. Products of these means give the cell mean of each monomial. The vertical edge pair fixes $x=\pm1$ and has weight $1+\theta$. The horizontal pair fixes $y=\pm1$ and has weight $1-\theta$. These polynomial formulas define the averages in Lean. Their derivation from ordinary integrals is the elementary calculation above.

[The quotient in Lemma 3.20, p. 16](https://arxiv.org/pdf/2212.05045v1#page=16) sends every vanishing denominator to positive infinity, including for the zero polynomial. [Equation (3.47), p. 17](https://arxiv.org/pdf/2212.05045v1#page=17) specifies attainment. `OriginalOCAD.AtDegree` uses `WithTop ℝ` and requires a common real greatest lower bound for both sets, attained by the stated square.

## Checked equivalences

[CompareOCAD.lean](CompareOCAD.lean) proves the following two equivalences.

- `OriginalOCAD.claim_iff` connects `CellAverage.Claim k θ` and `OriginalOCAD.AtDegree k θ` at every natural degree and every weight in the closed interval.
- `OriginalOCAD.totalDegreeQuestion_iff` connects `CellAverage.TotalDegreeQuestion` and `OriginalOCAD.Conjecture32P` with the original positive-degree quantifier.

The proof translates every bounded list to a table functional and constructs a list for every functional satisfying the inductive degree predicate. It checks evaluation, the expanded square, the cell mean and each pair of edge means. It proves exact membership equivalences for all finite ratios. In particular, deleting positive infinity from either set loses no finite value. The existing area and boundary nonnegativity lemmas give a lower bound of zero for the real ratio sets. The witness provides nonemptiness when converting between the two formulations. This rules out using a default real infimum for an empty or unbounded set.

## Reproduction

Use Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, with the local prebuilt Mathlib environment. The available Mathlib checkout at tag `v4.37.1` reports `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The local environment combines two sparse caches. The first cache lacks Git HEAD metadata, so this check does not certify the provenance of all prebuilt dependencies.

From this directory, use the saved [source hashes](comparison.sha256) to check the seven modules. For the complete rebuild, see [the verification record](verification.md). Its script builds the independent statement before the reduction.

```sh
shasum -a 256 -c independent.sha256
shasum -a 256 -c comparison.sha256
```

All seven source hashes matched and all seven modules rebuilt successfully in a fresh directory with warnings treated as errors. The seven rebuilt `.olean` files matched the original outputs byte for byte. Both equivalence theorems reported only `propext`, `Classical.choice` and `Quot.sound`. This comparison is separate from any independent-kernel replay or publication check.
