# Blind review of the line-feeder counterexample

**Agent-assisted independent review, 27 December 2026.** I reviewed the anonymous manuscript and all four rendered pages against the primary sources. I recorded the mathematical judgment and readability assessment below before opening the formal sources. I did not consult any previous assessment.

## Mathematical verdict

**Pass.** Theorem 1 disproves the exact line conjecture of Aveklouris, Vlasiou and Zwart under the stated simplified AC equations. The same fixed network, class, utility, rate cap, station caps and voltage bounds work for both populations. The third station's **per-vehicle** optimum rises strictly while the number of uncharged vehicles increases at every station. The proof establishes uniqueness of the optimal rates for each of the two problems, including the relaxation. I found no mathematical gap. Corollary 3 also passes as a separate paper result.

### Target and attribution

I checked [Definition 6.1 and the paragraph after it, pp. 12–13](https://arxiv.org/pdf/2004.05637v1#page=12) against [§§2.2–2.4 and equations (2.1)–(2.7), pp. 3–6](https://arxiv.org/pdf/2004.05637v1#page=3). The comparison requires $p_{ij}(y)\ge p_{ij}(z)$ for all coordinates when $0<y\le z$. The indexed bounds in (2.5) allow different lower limits. Section 6.1 discusses a branching tree and distinguishes the line case. The conjecture concerns the allocation map itself, so we do not have to construct two states on one stochastic trajectory. Proposition 6.2 uses monotonicity as a sufficient hypothesis. The counterexample does not decide convergence.

The manuscript correctly distinguishes the [earlier general AC question in Definition 2](https://arxiv.org/pdf/1711.05561v1#page=5) from the [later definition](https://arxiv.org/pdf/1711.05561v3#page=5). Aveklouris's [thesis, p. 135](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=146) states the line conjecture, [§5.12](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=183) studies two load nodes and [p. 176](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=187) discusses a common voltage floor. The [2022 article, pp. 154–156](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=5) retains the model. I found a Lipschitz conjecture there and no line monotonicity conjecture. The dated arXiv citation is appropriate. Attribution here concerns the sources and scope of the question. I made no independent priority search.

### Reconstruction from the model

- With $R=X=1$ the two loss terms on an edge coincide. In (2.3)–(2.4) the subtree at station $i$ contains the edges **after** its incoming edge. Thus $x_i-d_i$ equals the downstream loads starting at $i$ plus twice the sum of the subsequent edge losses. Subtracting adjacent balances gives the manuscript's three load identities. The last balance starts the reverse substitution, so this step loses no constraint.
- I obtained the following values directly from the positive voltage vectors and the original subtree sums. The losses are for each of the active and reactive components separately. The final column gives both sides of the three balances in their path order.

| Middle voltage | Loads | Edge losses | Receiving-end balances |
|---|---|---|---|
| $195$ | $(216,3510,576)$ | $(242,441/2,9/2)$ | $(4752,4095,576)$ |
| $196$ | $(432,3136,768)$ | $(242,200,8)$ | $(4752,3920,768)$ |

Each edge block is an outer product of its two endpoint voltages, so it is positive semidefinite of rank one. The voltages respect the common feeder value and each station's bounds. Both rows have positive integral populations below $2000$, loads below $4000$ and positive rates below $10$. Dividing the loads by the respective populations recovers every entry of Theorem 1. The common square-root utility is strictly increasing and strictly concave on the nonnegative half-line, twice differentiable at positive rates and has derivative tending to infinity at zero.

For any relaxed competitor the determinant inequality gives $`x'_i\le\sqrt{d'_{i-1}d'_i}`$. The arithmetic–geometric mean inequality now bounds the cross term as claimed, even for a negative cross entry. The coefficient of $d'_1$ after substitution is

$$
\frac{AU}{2a}+\frac{(A+B)b}{2a}-2A=\frac{D_1}{2a}.
$$

The other coefficients are $D_2/(2b)$ and $D_3/(2c)$. The original profile attains equality edge by edge. I obtained $(-656,0,-2076)$ and $(-4984,0,-276)$ for the two triples of numerators. The endpoint floors and the vanishing middle coefficient give a global upper bound for each priced sum.

For each station the rate satisfies $k\sqrt p=48$. Expanding the square gives the exact utility comparison for all $q\ge0$, including zero. The positive population weights force every square to vanish if the total objective ties. This proves uniqueness of the rates without assuming convexity of the rank-one problem or invoking a general exactness theorem. The ratio at the last station is $1936/1521$, with $4\cdot1936-5\cdot1521=139>0$.

### Extensions and scope

Solving $D_2=0$ gives $A=(4Bb-(B+C)c)/a-B$, yielding both displayed formulas in Corollary 3. For $t\ge192$, $A\ge B/2$ implies $D_1\le B(3j-50)/2<0$, and both $D_3$ values start negative and decrease. The scaled prices are positive integers. With $p_i=k_i^{-m}$ the derivative is $k_i$ for the relevant utility. The logarithm uses the positive domain with the stated extended value at zero, consistent with the proportional-fairness example on p. 5 of the preprint.

I checked the strict count increases. At station 1 both factors increase. The station 2 products for exponent one have the same constant $576$ times the respective middle voltage, and exponent two adds a larger factor for the second row. At station 3 the differences $4\cdot39^m-3\cdot44^m$ are $24$ and $276$. The last price falls in each construction. The common parking and load limits may be chosen after fixing each pair. The largest relative voltage drop is $46/(t+46)$ and tends to zero. The data vary across pairs. No conclusion follows for a single common floor, the linearized model, unrestricted AC power flow or empirical charging performance.

## Readability and presentation

**Pass with minor suggestions.** The price-first explanation gives a useful roadmap. The load equation, the intermediate lemma and the two tables let a reader verify the proof by hand. The named variables and scales are manageable, and I found no hidden optimization argument. The PDF has legible tables, equations and references on all four pages, without visible clipping or overlaps.

Two short additions would make the construction easier to reproduce. First, give the formula for $A$ above when introducing the price table and explain that the common factor $48$ makes $n_i=L_i(k_i/48)^2$ integral for these rows. Second, include one coefficient collection such as the $d'_1$ computation above to motivate the factors $2a,2b,2c$. These are exposition suggestions only. For precision, “examples as in (1)” in Corollary 3 could say “counterexamples to (1).”

## Formal coverage after the independent mathematical review

**The Lean statement covers the full disproof.** I inspected the five supplied Lean sources and the verification script. This was a source and statement comparison. I did not run a build, inspect exported bytes or reproduce kernel or axiom audit results.

- In `EQuestion.lean`, `EV.Counterexample` quantifies over one shared valid grid and admissible utility, two positive integral populations within parking bounds, their rates and voltage data. It requires componentwise weak ordering and a strict reversal in at least one coordinate. A three-station one-class instance with unit resistances and reactances is enough to refute the universal quantifier in Definition 6.1.
- `EV.Balance` expands the original subtree loads and both loss sums, before eliminating any variables. `EV.Feasible` enforces the station and rate limits, voltage intervals, balances and edge determinant inequalities. The positive diagonals make the scalar determinant tests in `EV.PSD` and `EV.RankOne` equivalent to the source's matrix conditions. `EV.Optimal` requires rank-one feasibility and objective dominance, including equality forcing identical rates, for **every real** feasible competitor in both programs. This implements (2.5) and (2.6) directly. Equation (2.7) changes variables by multiplying by positive counts and adds no constraints.
- `ERoot.lean` and `EDeriv.lean` establish the nonnegative square-root specification, monotonicity, strict concavity, both derivatives by difference quotients on the positive domain and divergence of the first derivative at zero. `ESupport.lean` proves the balance reduction, edge bound and utility comparison. `EV.old_optimal` and `EV.new_optimal` in `EResolution.lean` prove the two exact rate optima from the displayed network, counts, utility and profiles. They use the edge inequalities and the endpoint floors directly.
- The type of `EV.resolution` states the existential violation. Its proof supplies the concrete rows and chooses the third coordinate. Strict growth of every count and the factor exceeding $5/4$ follow by arithmetic on the displayed values. They are not separate conclusions in that exported type. The manuscript accurately describes this distinction by claiming formal existence of a violation. Neither the general price-family argument nor Corollary 3 is needed for that result, and the extension is explicitly paper-only.

## Response to the review

The revised manuscript now solves explicitly for the first price, explains why the factor $48$ gives integer counts, shows the coefficient of the first diagonal after substitution, and describes Corollary 3 as counterexamples. We rebuilt the four pages, inspected the tables, formulas and page breaks, and checked the citation targets. The statements and Lean sources are unchanged.
