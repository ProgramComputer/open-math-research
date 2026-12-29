# Independent blind review of the three-period inventory example

**Agent-assisted review, 29 December 2026.** I reviewed the anonymized manuscript, rendered PDF and integer checker against the primary sources. I recorded my mathematical judgment before receiving the ten Lean files. I had no part in developing the argument. This report assesses correctness, exposition and the scope of the formal statement. It does not certify publication priority or report a separate kernel run.

**Judgment.** The example answers the finite-horizon iid question posed by Gallego and Scheller-Wolf. Every optimal decision calls for an order on two open stock intervals separated by an open interval where every optimum waits. The same example disproves preservation of nondecreasing capacity-step differences by the dynamic program. The written proofs of stability of the order decision under small demand perturbations and minimality of the three-period horizon are sound. I found two local wording issues, described below. Neither changes the proof.

## Model and source comparison

I checked [Gallego and Scheller-Wolf (2000), §2, p. 605, equations (1)–(3)](https://www.sciencedirect.com/science/article/pii/S0377221799003148/pdfft?md5=01a280b6cac857b872bb5f29d401bcf2&pid=1-s2.0-S0377221799003148-mainext.pdf#page=3) and [§6, p. 613, immediately below Fig. 3](https://www.sciencedirect.com/science/article/pii/S0377221799003148/pdfft?md5=01a280b6cac857b872bb5f29d401bcf2&pid=1-s2.0-S0377221799003148-mainext.pdf#page=11). Section 2 asks for optimal decisions for all real initial stocks. Section 6 raises both the possibility of separated ordering intervals and the preservation of nondecreasing $G_n(x+C)-G_n(x)$. An example with one action sequence along a single reachable trajectory would be inadequate. Comparing optimal decisions for several initial stocks at the same horizon is appropriate.

The published model orders from $x$ to $y\in[x,x+C]$ before demand. The order arrives immediately. The next stock is $y-D$, including any backlog, and the period ends with the corresponding holding or backlog charge. Substitution of $y=x+q$ in the source equations gives the manuscript's $Q_n$. In particular, the unit cost is $cy-cx=cq$, the fee applies exactly when $q>0$, and only future costs carry the discount. The zero terminal value agrees. For the proposed instance $C=3$, $K=5$, $c=1$, $p=17$, $h=2$, $\alpha=1$. Thus $p>c$ and $c+h>0$. Each demand independently takes values $2,9$ with probabilities $24/25,1/25$, giving finite mean $57/25$. No assumption in §2 excludes this law or binds orders to integers. The [2016 corrigendum](https://doi.org/10.1016/j.ejor.2016.02.041) addresses a case in the proof of Lemma 4.1. The example needs no step from that lemma.

[Rossi, Chen and Tarim, Definition 6, p. 544](https://www.pure.ed.ac.uk/ws/files/376590298/RossiEtal2023EJOROnTheStochasticInventoryProblem.pdf#page=5) gives the downward-closure property used here. Their [Example 3 and Tables 2–3, pp. 547–548](https://www.pure.ed.ac.uk/ws/files/376590298/RossiEtal2023EJOROnTheStochasticInventoryProblem.pdf#page=8) use four different demand laws. The present three-period common law addresses the stationary restriction. It also rules out bounded two-point iid demand as a sufficient restriction in their [§8 discussion](https://www.pure.ed.ac.uk/ws/files/376590298/RossiEtal2023EJOROnTheStochasticInventoryProblem.pdf#page=13). The [publisher's preview of Chan and Song (2003)](https://www.sciencedirect.com/science/article/abs/pii/S0377221702002564) confirms the bounded discrete iid assumption. [Gallego and Toktay (2004), Theorem 1](https://pubsonline.informs.org/doi/pdf/10.1287/opre.1040.0153) concerns the restricted choice of waiting or ordering to capacity. In the example partial orders are available in every period, so this is outside the restricted theorem.

## Reconstructing the real optimization independently

I wrote [check_affine.py](check_affine.py) without importing the supplied checker. It uses rational piecewise affine functions throughout, including when the optimizing stock is nonintegral. Starting from $f_0=0$, I used the source transform

$$
G_n(y)=y+\sum_{d\in\lbrace 2,9\rbrace } \Pr(D=d)
\left(\max\lbrace 2(y-d),17(d-y)\rbrace +f_{n-1}(y-d)\right).
$$

With $n$ periods remaining the required stock intervals are $[1,3]$ for $n=3$, $[-8,4]$ for $n=2$, $[-17,5]$ for $n=1$ and $[-26,6]$ for $n=0$. Indeed, one transition from $[a,b]$ stays in $[a-9,b+1]$. For $x\in[a,b]$ all feasible post-order stocks are in $[a,b+3]$.

A slope change in $G_n$ can only come from a knot of $f_{n-1}$ or the penalty kink at zero, shifted by either demand. For any fixed start, a minimum of $G_n$ over $[x,x+3]$ occurs at an endpoint or a knot. When minimizing with the setup fee, count $G_n(x)-x$ as the cost of waiting. The paid value at the limit $q\downarrow0$ is higher by five. It cannot improve the waiting cost.

For a varying start, split its interval at all knots $t$ of $G_n$ and all points $t-3$. On each piece the costs of waiting, ordering three, and ordering to each reachable knot are affine in $x$. A knot on the boundary of this range gives either an already included full order or a cost dominated by waiting. Computing all pairwise crossings on each piece therefore gives the exact lower envelope, without a grid approximation or an assumption about rounding. The knot counts, including the two ends of each domain, were $3,6,8$ for $G_1,G_2,G_3$ and $5,9,5$ for $f_1,f_2,f_3$.

| Stock | Unique best positive quantity | Best positive cost minus waiting | Optimal first quantity | $15625 f_3(x)$ |
|---|---|---|---|---|
| $1$ | $3$ | $-457/25$ | $3$ | $641025$ |
| $2$ | $2$ | $1/25$ | $0$ | $624775$ |
| $3$ | $3$ | $-1/25$ | $3$ | $553275$ |

For each paid branch I compared every reachable knot with both ends, including the right limit at zero. In every case a single positive point gave the strict lowest value among these candidates. An affine segment can only give additional minimizers if both its endpoints tie, which rules out any hidden real minimizer. All 60 printed action costs and all 15 row minima agreed with the independent calculation. The scaled values $15625G_3(y)$ for $y=2,5,3,6$ were $656025,586275,600775,522025$, respectively. Thus the cost of a full order over waiting changes from $67/125$ at stock two to $-1/25$ at stock three. Subtracting the same setup fee from both values proves the claimed strict drop in $\Delta_C G_3$. The conditional comparison on manuscript p. 5 also checks out. Demand nine gives a saving of $145$ at either stock. Demand two gives added costs of $33/5$ and $6$, respectively.

### Reproduction

Use Python 3.9 or later with assertions enabled. Both scripts use only the standard library. Run the following from the directory containing this report, replacing the two paths with the corresponding files if they are stored elsewhere.

```sh
python3 check_affine.py paper.tex
python3 verify.py
```

I ran both with Python 3.13.5. The first command checks the original two-table TeX layout after completing the real optimization. It reports agreement on all 60 entries and 15 minima, then prints `All real-order checks passed.` Omitting the TeX path runs the independent real optimization and the exact first-decision checks alone. The second command prints the two tables and confirms agreement of the dynamic program and all 16,384 deterministic integer policies for each start.

## Review of the written proof

**Integer certificate.** Multiplying the expected charge by 25 gives $\ell$-branch slopes $-425,31,50$ and intercepts $969,57,-114$. The two expressions at each breakpoint agree. Adding the scaled unit purchase cost gives slope $-400$ below two, so an integer shortage of at least one makes paying the scaled fee $125$ worthwhile. This yields equation (4). The first post-order integer levels $1,\ldots,6$ give exactly $-8,\ldots,-3$ and $-1,\ldots,4$ after demand. The gap at $-2$ in the first table is correct. The checker's path weights $24^j$ sum to $25^3$ over the eight demand paths. Its action indices at each of the seven nodes depend only on already observed outcomes. It enumerates all deterministic integer policies and checks the three root rows. It prints the intermediate rows, which I separately compared. Its enumeration alone has no force for nonintegral actions, the shorter horizon theorem, or perturbations.

**Common-shift rounding.** Fixed demand histories give a finite tree. Using the same shift for every pre-order and post-order stock makes each rounded difference a feasible order, commutes with subtraction of each integer demand, and preserves a prescribed integer first order. Choices remain nonanticipating. Uniform averaging preserves each stock, each order quantity and every affine-on-unit-interval penalty, including on negative stocks. A setup fee can disappear but cannot be created. The nonnegative discount factors preserve this comparison. At an optimum there can be no positive-length part of the shift partition on which the integer plan is suboptimal. Uniqueness of its first integer quantity then forces the same first real quantity by averaging. At stock two, on the proportion $\theta$ of shifts that retain a positive order, the integer excess cost is at least $1/25$. On the complement the original plan additionally paid five at the root. The lower bound $\theta/25+5(1-\theta)$ is uniform even for arbitrarily small real orders.

**Intervals and demand stability.** For any fixed order, changing initial stock changes the period charge by at most $17$ times the change. Taking infima over the same feasible actions preserves a uniform Lipschitz bound, hence the three-period bound is $51$. The cost comparison of two actions can change at twice that rate. A strict stock radius $1/2550$ leaves positive margin because $102/2550=1/25$. Compare a full order with waiting at one and three, and all paid orders with waiting at two. Existence follows from compactness and the downward jump at zero. The three resulting open intervals are disjoint, and no tie convention can restore one ordering interval.

For a replacement demand coupled with mean absolute error at most $\eta$, a fixed-action cost changes by at most $17n\eta+e_{n-1}$, with $e_0=0$. This bound is uniform in stock and order, so taking minima gives $e_3\le102\eta$. The indicated decisions persist whenever $\eta<1/5100$. In fact any positive radius less than $(1/25-204\eta)/102$ works simultaneously at all three starts. Uniform noise on $[-10^{-4},10^{-4}]$ gives mean absolute displacement $1/20000$, keeps demand nonnegative, and gives an iid law with a bounded density when sampled independently. This conclusion concerns the presence of an order, without a guarantee that its amount stays exactly three.

**Minimality.** For finite convex $g$ both $H_g(t)-g(t)$ and $g(x+C)-H_g(x)$ are nondecreasing because their inner extrema run over a common set of fixed-step forward differences. Using $t=x+C$ and adding gives the required difference property. If $H_g(z)=g(z)$, the first difference is nonpositive, so it vanishes everywhere to the right of $z$. Otherwise the convexity of $m_g$ follows by taking convex combinations of minimizing feasible quantities in $[0,C]$. Since $m_g\le H_g$, this proves the one-sided chord inequality with slack $\lambda K$ in both cases.

The linear correction $-cx$ preserves both properties. Translation, expectation, discount by at most one and addition of the convex current cost propagate them from $H_{G_1}$ to $G_2$. Different independent demand laws cause no change in these steps. At any ordering stock $x$ with optimal post-order level $y>x$, the chord argument gives $G(z)\ge G(x)\ge K+G(y)$ for $y-C\le z<x$. If $y-C=x$ the needed inequality at $y-C$ is already the assumed optimal comparison. For $z<y-C$ monotonicity of the capacity-step difference makes a full order at least as good as waiting. If this order ties waiting, either it is optimal or some strictly better positive order attains the minimum. The proof includes $K=0$, zero discount and ties. At $C=0$ there is no positive order. This proves minimality for the stated no-terminal-cost model.

## Exposition and legibility

I inspected all seven rendered pages. The two tables fit on the same page and their bold minima are legible. The equations, references and section headings are readable, with no visible clipping, missing symbols or unresolved references. The initial capacity explanation and later conditional savings calculation make the unusually close comparisons intelligible. The proof roadmap, numbered lemmas, concrete scaled example and explicit distinction between integer enumeration and real actions suffice for graduate readers. I found no need for added machinery.

I recommend two wording corrections.

1. At the start of §3.2, separately rounding order quantities changes future stocks and may change costs. The interval of feasible future quantities remains $[0,C]$ regardless of stock. Explain instead that separate rounding can move the stock across a penalty kink and invalidate cost averaging.
2. In §4, specify that the uniform margin $1/25-204\eta$ concerns a full order versus waiting at one and three, and every positive order versus waiting at two. A positive order arbitrarily near three can have cost arbitrarily close to the optimum at one or three. The last two sentences of §4 give the correct intended scope.

Two optional clarifications would make the argument even easier to follow. In §5 call $G_n$ the transformed post-order cost, since it includes more than the continuation value. In §2 one sentence can justify measurable policies for the continuous perturbation. For $0\le r\le C$, the smallest optimal quantity is at most $r$ precisely when the minimum over $[0,r]$ equals the unrestricted minimum. Both values are continuous in stock by the same uniform Lipschitz argument. Thus these sublevel sets are closed and the selector is Borel measurable.

## Lean statement and proof scope

After recording the initial judgment I read all ten supplied Lean sources, including `OrderClaim.lean` and `Resolution.lean`. My scope assessment applies to `Inventory.resolution : Inventory.Claim`. The SHA-256 digests of the reviewed statement and final theorem files start with `6c6dd794a778ad6a` and `68ef92773156c9f3`, respectively. I did not run a separate Lean build, axiom audit or independent kernel replay.

* `Plan` makes each real quantity before branching into the two continuation trees. `legal` imposes $0\le q\le3$ recursively. For a fixed initial stock the tree encodes every deterministic contingent choice because demand history determines all states and prior actions. The optimization thus includes stock-based policies. Conversely, independent branch minimization gives the source Bellman recursion. Randomizing cannot improve a minimum over deterministic policies.
* `cost` charges $q$ and a fee of five exactly at nonzero legal orders, applies the correct backlog and holding rates to $x+q-d$, and uses the same probabilities $24/25$ and $1/25$ at every node. This exactly encodes iid paths and zero terminal cost at discount one. `optimal` compares against every legal real tree.
* `optimum` proves attainment for each real start. `Claim` includes this at horizon three and constrains every optimum on all three open bands of radius $1/2550$. It also supplies witnesses for the stated center costs, forces root quantity three at one and three and forces zero at two through the middle band. It refutes `continuousOrder` using the order at three and the inaction at two.
* `postValue` adds $y$ to the optimal cost under a forced zero root at stock $y$. This recovers exactly $G_3(y)$ because $c=1$ and the forced zero root incurs no setup. `drops` certifies the two excess costs and strict decrease for steps $2\to5$ and $3\to6$.
* The supporting files derive lower bounds by affine interpolation between adjacent integer endpoints, with a separate treatment of zero and paid orders. Subtracting the initial stock removes the transformed unit cost. These inequalities apply to arbitrary real policy trees. The explicit witnesses give matching upper bounds, and fixed-plan Lipschitz bounds give the intervals. I found no restriction of the final claim to integer actions or to sampled stocks.

The formal statement covers the full original finite-horizon iid counterexample and failure of the increasing-difference condition. It does not purport to formalize the general common-shift rounding lemma, stability across different demand laws, or the one- and two-period theorem. Those conclusions rest on the written proofs reviewed above.

## Editorial response and reproduction

Both requested changes are in the manuscript. Separate rounding can cross the penalty kink and change the expected cost. Every future order still has the same feasible interval. The perturbation bound now names precisely the comparisons it preserves. The paper calls $G_n$ the transformed post-order cost and justifies measurability of the smallest minimizer through its sublevel sets.

The coordinator reran `python3 check_affine.py paper.tex` against the revised manuscript, reproducing the 60 entries and 15 minima. The [independent program](check_affine.py) is included. The manuscript build checks the references that have working links. The Gallego–Toktay publisher link rejected the automated request, so the bibliography prints the Crossref-verified DOI. The [verification record](verification.md) documents the separate Lean build and kernel replays.
