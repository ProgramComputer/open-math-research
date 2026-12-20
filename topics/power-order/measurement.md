# Pair pruning for square-root completion costs

On 75 synthetic 20-job instances, the proposed test added **1,625 pair orders** to the 9,403 obtained from Theorems 1 and 3 of [Bansal, Dürr, Thang and Vásquez](https://doi.org/10.1007/s10951-015-0466-5). The number of subsets visited by exact dynamic programming fell from 23,901 to 11,466. Both rules retained the same unique minimizing schedule in each instance. An unrestricted search confirmed all 75 optima and the 75 optima for the corresponding 12-job prefixes.

This diagnostic for [issue #580](https://github.com/ProgramComputer/open-math-research/issues/580) uses $\beta=1/2$, an endpoint of the speed-scaling range discussed on [p. 2 of arXiv v5](https://arxiv.org/pdf/1304.6188v5#page=2). Its scope is the deterministic single-machine model. The counts give no estimate of A* runtime, energy savings or performance under uncertain resource availability. The finite checks alone cannot establish the conjecture.

## Reproduction and counts

Run `python3 pair_orders.py` in this directory. The [script](pair_orders.py) uses only the standard library and was checked with CPython 3.13.5.

For an independent check of the optima, run the [C++ checker](check_orders.cpp) with a compiler supporting 128-bit unsigned integers and `__builtin_ctz`. We used Apple Clang 21.0.0.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror check_orders.cpp -o /tmp/check_orders
python3 -I pair_orders.py --orders | /tmp/check_orders
~~~

Each row sums 25 instances. The last column counts the unrestricted subsets checked in C++. The Python script also visits them for 12 jobs and reports `skipped` for this column for 20 jobs. For each cap $M$, reset Python's random generator to seed 13046188. For each instance, draw 20 distinct integer Smith ratios uniformly without replacement from $[100000,M]$, then 20 processing times uniformly with replacement from $[1,100]$. Multiply each time by its ratio to obtain the weight. The 12-job tests use the first 12 generated jobs before optimization. This design borrows the 20-job size and processing-time range from [§8.1, p. 17](https://arxiv.org/pdf/1304.6188v5#page=17) and uses a discrete uniform distribution in place of the authors' lognormal ratios.

| Ratio cap | Jobs | Prior pairs | Proposed pairs | Added | Prior subsets | Proposed subsets | Unrestricted subsets checked |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 125000 | 12 | 852 | 1002 | 150 | 2879 | 1822 | 102400 |
| 125000 | 20 | 2548 | 2941 | 393 | 14461 | 7972 | 26214400 |
| 200000 | 12 | 1038 | 1302 | 264 | 1669 | 840 | 102400 |
| 200000 | 20 | 3067 | 3779 | 712 | 6934 | 2364 | 26214400 |
| 800000 | 12 | 1345 | 1499 | 154 | 770 | 502 | 102400 |
| 800000 | 20 | 3788 | 4308 | 520 | 2506 | 1130 | 26214400 |

The script verifies that both sets of direct orders are transitive on these inputs. Each added order therefore compares a pair left incomparable even after closing the prior rules under transitivity.

## Integer pair tests

Write the two jobs as $(a,x)$ and $(b,y)$ with processing time first. Put $s=a+b$. Rationalizing the two square-root increments in [equation (2), p. 8](https://arxiv.org/pdf/1304.6188v5#page=8) shows that the first order strictly wins at start time $t$ exactly when

$$
\frac{x}{y}\gt R(t)=\frac{a}{b}\frac{\sqrt{t+s}+\sqrt{t+a}}{\sqrt{t+s}+\sqrt{t+b}}.
$$

The logarithmic derivative of $\sqrt{t+s}+\sqrt{t+c}$ is $1/(2\sqrt{t+s}\sqrt{t+c})$. Thus $R$ increases for $a\lt b$, decreases for $a\gt b$, and tends to $a/b$. For $a\le b$ both rules use [Theorem 1, p. 9](https://arxiv.org/pdf/1304.6188v5#page=9) with $xb\gt ya$. The sampled Smith ratios are distinct. Equal times give $R(t)=1$ and the heavier job must go first, since swapping the two leaves all other completion times unchanged.

For $a\gt b$, the prior rule adds the [Theorem 3, p. 13](https://arxiv.org/pdf/1304.6188v5#page=13) requirement $x/y\ge(a/b)^{3/2}$, equivalently $x^2 b^3\ge y^2 a^3$ by positivity. The proposed rule uses just $x/y\gt R(0)$. This follows from the prior requirement because $(\sqrt{s}+\sqrt{a})/(\sqrt{s}+\sqrt{b})\lt\sqrt{a/b}$ when $a\gt b$. Both require $x\gt y$. Put $d=x-y\gt0$. Strict adjacency at zero says $d\sqrt{s}+y\sqrt{b}\gt x\sqrt{a}$. Squaring these positive sides gives

$$
2dy\sqrt{bs}\gt h,\qquad h=x^2a-d^2s-y^2b.
$$

This holds automatically for $h\lt0$. Otherwise both sides are nonnegative and the test is $4d^2y^2bs\gt h^2$. The script rejects threshold ties and checks inclusion of all prior orders.

## Exact optimization check

As in the [subset graph of §8, pp. 15–16](https://arxiv.org/pdf/1304.6188v5#page=15), choosing the last job $j$ of $S$ costs $w_j\sqrt{\sum_{i\in S}p_i}$ plus the optimum on the remaining set. The search tries every job with no remaining successor. Removing such jobs from the full set visits exactly the downward-closed subsets, since one can reach any such subset by repeatedly deleting a maximal job outside it. Counts include the empty and full sets.

For each integer completion time $t$, set $D=2^{64}$ and $r=\lfloor\sqrt{tD^2}\rfloor$ by integer square root. The interval $[r,r+1]$ encloses $D\sqrt{t}$. The program weights and sums these bounds with integers, accepting a minimum only if its upper bound lies strictly below every competing lower bound. It aborts on overlap with the best candidate. Induction on subset size certifies uniqueness, and comparing the minimizing permutations checks equality of the exact radical sums.

The C++ checker takes only jobs and proposed permutations. It computes lower bounds for **all** subsets without any order constraints, using $D=2^{48}$. For each prefix of a submitted permutation it requires that the prefix upper bound strictly beat the lower bound for every other choice of last job. Any distinct permutation has a last differing position. The two prefixes ending there contain the same set, and the common suffix costs the same. This proves strict optimality. Time never exceeds 2,000. Squared candidates are below $2^{108}$, and summed costs are bounded by $20\cdot80000000\cdot2^{54}\lt2^{86}$. The checker reported `150 unique optima certified over 78950400 unrestricted subsets`.
