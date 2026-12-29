# Independent review of the binomial occupancy density argument

29 December 2026 UTC. Fresh agent-assisted mathematical and readability review of the [draft](../density.md) for [issue 442](https://github.com/ProgramComputer/open-math-research/issues/442). I took no part in developing the proof. The SHA-256 of the draft was `c3a0f3ea307da7e6d8131348661f133d09e3703bf3676be32d6626020f822244`. I checked all three files in the supplied [manifest](frozen.txt).

**Verdict.** The density theorem, the fixed-direction result with its root limits, and both obstructions to deleting an arbitrary row pass mathematical review. I found no gap requiring a change of claim. The general companion conjecture remains open on this evidence. No Lean or Rocq coverage is claimed or checked.

## Statement and scope

I checked Per Alexandersson’s [RealRooted issue 2641](https://github.com/PerAlexandersson/RealRooted/issues/2641), dated 23 November 2026, under “Companion conjecture (all orientations).” For every earlier-neighbour count $`d_i`$, choosing $`j_i`$ incoming edges among the $`d_i`$ edges ending at that row gives exactly the binomial weight. Each edge belongs to just one such row. The exponent counts distinct positive values of $`j_i`$. Adding initial zero rows has no effect, so disjoint stars realize every profile by placing the leaves first. This matches the draft. The source asks about real-rootedness for every profile. The draft proves a quantitative proportion for ordered profiles and a stronger zero conclusion there. It does not give a proportion over graphs or prove real-rootedness for all profiles.

When the centre corresponding to the removed row is deleted, its neighbours become isolated vertices. One may order that centre last without changing the polynomial, since different centres are nonadjacent. Thus both obstructions also apply to last-vertex interlacing for ordered forests. The issue reports finite evidence for last-vertex deletion in the acyclic setting. These examples refute an extrapolation of that evidence, leaving the stated finite observations intact.

## Proof audit

1. **Block optimizer and coefficients.** On the common open interval the second derivative of the summed entropy is $`-\sum_i(1/y+1/(d_i-y))\lt 0`$. The derivative tends to opposite infinities at the ends. The individual maxima bound the optimizer even when the largest individual maximum lies beyond the common domain. Inverted adjacent labels can be swapped because $`\binom{r}{v}/\binom{r}{u}=\prod_{j=u+1}^v(r-j+1)/j`$ increases in $`r`$ for $`u\lt v\le r`$. Sorting preserves the number of occupied positive values. For a block split across a gap of four the optimizers differ by at least two, so rounding down yields distinct positive labels. Integrating the logarithmic singularity costs at most $`\int_0^1-\log x\,dx=1`$. Together with the binomial mode estimate these observations imply both sides of Lemma 2, including $`k=0`$ and $`k=n`$.

2. **Exchange.** In Lemma 3, extending a positive block to the right preserves its common domain. When $`y\gt z`$, the middle optimizer $`z`$ is feasible in the left block because $`z\lt y\le d_a`$. When $`y\le z`$, the middle optimizer is feasible on the extended right block. In both cases the changed rows move toward their individual maxima. For $`a=0`$ only the right positive interval matters. Lemma 4 splices two valid paths. Their new lengths are $`(j-1)+1+(k+2-j-1)=k+1`$ and $`j+1+(k-j)=k+1`$. The $`j`$th vertices still differ when $`A_j=B_{j+1}`$. This last point is necessary for the near-tie claim.

3. **Sign test.** Put $`q_i=a_{i-1}/a_i`$. The strict coefficient test gives $`q_{i+1}\gt 4q_i`$. At $`t=-\sqrt{q_iq_{i+1}}`$ each adjacent term has relative magnitude $`\sqrt{q_i/q_{i+1}}\lt 1/2`$. Both outward tails alternate and decrease. The central sign survives, and the test points are strictly ordered in absolute value. Together with zero and a sufficiently negative test point, they yield exactly $`n`$ simple negative roots. Failure of a coefficient inequality bounds the score deficit by $`10n\log(D+1)+\log4`$. Neither of the two paths in Lemma 4 can score above $`M_k`$, proving Lemma 5.

4. **Continuous perturbation.** Before excluding any samples, each perturbed labelled coordinate is uniform on $`[0,L)`$. On the separated event its order is unchanged. The score for each partition can only increase. Increasing all parameters by one gives an upper bound on that increase by comparing the new optimum with the feasible old value $`y-1`$. Here $`y\ge 5/2`$ for positive blocks, so the small-$`y`$ case is unnecessary. The increase is at most $`n(\log L+1)`$ and the same holds for the maximum. The two partitions are therefore within $`16n\log L`$ after perturbation. Estimating a superset in the unconditional continuous cube is valid.

5. **Separation along the curve.** Differentiation at the unique interior optimum gives $`-\log(1-z/r)`$. For the first cut the lower bound is $`\log 2`$ in the positive block and the derivative vanishes in the zero block. With $`s`$ fixed, $`u=s^2/v`$ decreases and $`v`$ increases. Once another coordinate lies between them, adjacency cannot return. The two labels thus keep fixed ranks on the allowed interval. For a split the derivative is at least $`(1-u/v)\log2`$. For a join it is nonpositive by convexity, including a zero block where the derivative vanishes. To pass to a maximum, take a maximizing split at the left parameter and apply its lower increment bound. Every join score is nonincreasing, so its maximum is too. This proves the asserted length estimate even where maximizers switch.

6. **Counting two distinct positive gaps.** If the cut after zero agrees, equal cut counts force at least two distinct differing gaps. For fixed $`k`$, ordered labels and scale $`H`$, integrate the length estimate using $`2s/v\le2`$. If the second gap is disjoint, the probability of the necessary event among the remaining coordinates is at most $`4\binom{n-2}{2}H/L`$. If the second gap shares a coordinate, the eligible $`s`$ have length at most $`8(n-2)H`$. Thus the two contributions together are bounded by

$$
\frac{4E}{H\log 2}
\left(4\binom{n-2}{2}\frac{H}{L}+8(n-2)\frac{H}{L}\right)
=\frac{8(n-2)(n+1)E}{L\log2}.
$$

This argument integrates over all remaining coordinates in the first case. It requires no independence after conditioning on a near tie. There are fewer than $`n^3`$ choices of $`k`$ and the pair, and $`O(\log L)`$ scales. Since $`E=16n\log L`$, the bound is $`O(n^6\log^2 L/L)`$. The initial exclusions and the first-cut estimate are smaller.

7. **Directions and root limits.** The implicit function theorem gives real analytic block scores on the open ordered cone. Every distinct pair of partitions differs at some cut. The preceding directional derivative test then gives a regular level set for that pair. This is a statement about each equality set separately, since their union may have intersections. Uniqueness of the maximum and Lemma 4 imply strict concavity. For fixed $`n`$ and $`d_i(N)/N\to r_i`$, take $`D_N=\max_i d_i(N)=O(N)`$. The minimum and gaps eventually exceed four. Homogeneity of $`f_r(y)`$ under joint scaling and continuity of a finite maximum now give the coefficient limits. The largest term of the $`k`$th elementary symmetric sum of reciprocal magnitudes is $`1/(x_1\cdots x_k)`$, which establishes the claimed root limits.

8. **Deletion obstructions.** The entropy upper bound uses $`\max_y(f_r(y)+y\log x)=r\log(1+x)`$ at $`y=rx/(1+x)`$. The proposed vectors have product one, so the linear terms cancel. I checked their bounds and also verified the table by a separate method detailed below. The smaller second ratio for the larger profile gives a strictly larger limiting second root magnitude on the exponential scale. This violates weak interlacing. After appending $`10b`$, every block joining that row to an older row has common label at most $`b`$, well below the new optimum $`5b`$. Its entire partition scores below the new singleton alone, by $`4\cdot10^{10}\lt 2^{10}9^9`$. Thus the new exponentiated maximum for $`k\ge1`$ is $`2^{10b}`$ times the old one for $`k-1`$. The largest old ratio is at most $`2^{2b}`$. The prefixed ratio strictly dominates it and shifts the violation by one. For the finite example the signs at the common test point and the other listed points certify one quartic root and two cubic roots to its right. All roots are simple and negative. This too violates weak interlacing.

## Independent reproduction

Use Python 3.10 or later with assertions enabled. In this directory run

~~~sh
python3 -B verify.py
~~~

The [independent checker](verify.py) produced [this output](audit.txt) under Python 3.13.5, ending in `PASS`. I also reran the original `check_scores.py` successfully.

- The independent coefficient recurrence visits positive labels in order. For each label it chooses a subset of rows still unused, multiplies their binomial weights, and raises the degree by one exactly when that subset is nonempty. Rows left over receive zero. This reproduced both coefficient vectors and all test signs. Exhaustive edge orientations on 118 small star profiles checked the recurrence for sorted lists of one through four entries in $`[0,4]`$ with sum at most 12.
- For the two profile tables, rational bisection brackets the unique zero of $`\prod_i(r_i-z)-z^m`$ for each block of length $`m`$. At this zero, $`\exp B=\prod_i(r_i/(r_i-z))^{r_i}`$ by cancellation of the first derivative. The last product is increasing in $`z`$, so rational brackets give rigorous enclosures. Prefix optimization over the final block checks all partitions, independently of the draft’s chosen dual vectors. In particular $`2310.227\lt \exp M_2(1,2,3,6)\lt 2310.228`$.
- Every pair of endpoint lists for $`2\le n\le10`$ and $`1\le k\lt n`$ passed the two path length and distinctness tests. Among 168,454 pairs, 66,691 had equal right endpoints at the splice. This finite check supplements the paper proof only.

## Readability

The opening roadmap and the change of variables present the essential insight well. For a standalone paper I suggest stating $`q_i`$ in the sign test, giving the fixed-scale bound above, and explaining why the split and join maxima inherit the difference bounds. Introduce $`D_N`$ in the direction argument and remove “then” after “Under strict concavity” in the root-limit sentence. The brief forest interpretation above would help readers distinguish the obstruction to arbitrary deletion from the original real-rootedness question. These are exposition improvements. They do not affect the verdict.
