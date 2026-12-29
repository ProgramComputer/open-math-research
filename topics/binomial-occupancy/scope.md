# Statement, prior work and search limits

## Primary source

Per Alexandersson posted [RealRooted issue 2641](https://github.com/PerAlexandersson/RealRooted/issues/2641) on 23 November 2026. The section “Companion conjecture (all orientations)” asks whether every list of nonnegative bounds $`d_i`$ gives a real-rooted polynomial

$$
\sum_{0\le j_i\le d_i}\left(\prod_{i=1}^n\binom{d_i}{j_i}\right)t^{\lvert\lbrace j_i:j_i>0\rbrace\rvert}.
$$

The posted evidence covers 377 bound multisets with maximum at most six and sum at most sixteen. A different section reports last-vertex interlacing for acyclic orientations through six vertices. We test the stronger extrapolation to arbitrary ordered forests. The finite evidence is unaffected.

A proof for every bound list would also settle the forest case, because every orientation of a forest is acyclic and disjoint stars realize every list up to initial zero rows. The [density theorem](density.md) isolates a necessary condition for an exceptional list with well-separated bounds. It leaves the universal question open. The [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/442) gives the initial assessment and next questions.

## Related results

- [Alexandersson, 2 December, Theorem 3](https://github.com/PerAlexandersson/RealRooted/issues/2641#issuecomment-7353916891) reports the companion result for maximum bound three.
- [lenkacos-dot, 26 December](https://github.com/PerAlexandersson/RealRooted/issues/2641#issuecomment-8088779372) gives a proposed extension to arbitrary multiplicities with maximum bound five and mentions a separate draft for degree at most three. **External proof reported, independent check pending.** This package does not use these claims.
- [Cinna Davis with GPT-6.2 Astra](https://itsdavis.com/solved-conjectures/results/alexandersson-graphical-dist/) gives a disproof for acyclic orientations on graphs with cycles. The [source discussion](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/results/alexandersson-graphical-dist/sources.md) explicitly distinguishes the all-orientations question. Dependence on a shared edge in the triangle construction prevents using the same random experiment for independent rows.
- [RealRooted issue 2640](https://github.com/PerAlexandersson/RealRooted/issues/2640) treats uniform choices with interlacing along sorted prefixes. The binomial weights in issue 2641 depend on the value chosen, so the number of already occupied values alone does not determine the weight added by another row.

## Search record

On 29 December 2026 UTC, the initial GitHub issue and code searches used the phrases below. GitHub’s index missed even relevant upstream comments. Direct retrieval of issue 2641 and its two comments established their scope.

~~~text
"graphical dist" "orientations"
"binomial" "occupancy" "real-rooted"
"2641" "Alexandersson" "orientations"
"Pascal" "occupancy" "real-rooted"
~~~

Web searches covered the author and issue number, unequal coupon probabilities, real zeros of distinct-value polynomials, occupancy stability and ordered forests. The initial direct X Latest search in Chrome returned no results for the following query.

~~~text
("graphical dist" OR "binomial occupancy" OR "Alexandersson") ("all orientations" OR "distinct positive" OR "earlier neighbours")
~~~

Before submission on the same date we reread the primary issue and checked GitHub issues, comments and code for the density and deletion claims. The six follow-up queries were

~~~text
"binomial occupancy" "interlacing"
"graphical dist" "deletion"
"all orientations" "earlier neighbours" "interlacing"
"2641" "Alexandersson" "companion"
"210424689625"
"binomial occupancy" "interval" "density"
~~~

The fifth query uses a coefficient of the explicit quartic. The relevant hits were the original issue, the earlier acyclic result and this repository. A [Meyniel discussion](https://github.com/1337isnot1337/solved-conjectures/issues/2026) also uses the term “binomial occupancy” for a coupling in a cop-number argument. The matching passage contains no polynomial root assertion. Additional web searches combined the author with “earlier indegrees”, “last vertex”, “forest”, “density”, “Monge” and “interval partition”, and checked the same quartic coefficient.

On 29 December 2026 UTC we repeated the X Latest search directly in Chrome with the following query.

~~~text
("binomial occupancy" OR "graphical dist" OR "Alexandersson") ("deletion" OR "real-rootedness" OR "interlacing" OR "2641")
~~~

The displayed [announcement by Kolin Huang](https://x.com/KolinHuang/status/2128338651000213721) links to a [claim about consecutive noncrossing Chow polynomials](https://github.com/kolinhuang0427/open-math-results/blob/040cd3f933af12f7255a40838c64ea6a3754badf/targets/alexandersson-2609.05131-prob10.1/PROOF.md). Its statement concerns Problem 10.1 of a different paper and does not address the binomial list polynomial.

We found no earlier proof of the density estimate, overlapping deletion example or full companion resolution in these searches. Searches used ranked subsets of public results and have incomplete coverage. This is not a priority claim.
