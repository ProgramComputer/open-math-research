# Independent review of the heterogeneous routing result

**Verdict — pass.** At each fixed positive total demand, equal user demands maximize equilibrium social cost in the heterogeneous parallel-link game of Brun and Doncel. I found no gap in the proof of this statement or in the characterization of all demand vectors attaining equality. Equal demands need not be the only maximizer.

I conducted this blind, agent-assisted mathematical review on 21 December 2026. I read the published question and reconstructed the proposed argument from the eleven anonymized Lean files. I had no role in developing the proof and received no earlier verdicts.

## Which question is answered

Olivier Brun and Josu Doncel, [*On the Inefficiency of Atomic Splittable Routing Games over Parallel Links*](https://doi.org/10.1007/s10479-025-06648-y), *Annals of Operations Research* **356** (2026), 203–226, [§6.3, p. 223](https://link.springer.com/content/pdf/10.1007/s10479-025-06648-y.pdf#page=21), ask whether the maximum of $D_K$ still occurs at equal demands when the two link types have different latency functions. I checked their definitions in §§2.1–2.3, pp. 207–211, and the fixed-total formulation in §3.1, equation (8), p. 212.

In `MixedQuestion.lean`, nonnegative rows are feasible strategies with demands given by row sums. Their total equals the sum of the column loads $x_j$. Replacing row $u$ by $z$ leaves load $x_j-X_{uj}+z_j$ on link $j$. Thus `Nash` compares precisely the unilateral reallocations of the row's demand, and `cost` is the authors' aggregate expression $\sum_j x_j f_j(x_j)$ for the sum of user costs. The surrounding hypotheses supply nonnegativity. The definition of `Symmetric` requires equal demands and equilibrium without assuming equal routes.

Taking $f_j=c_i\phi_i$ on links of type $i$ absorbs the positive coefficient into the latency. The strictly increasing, convex, continuously differentiable part of Assumption 1 on each type supplies `Regular`, with a right derivative at zero. The result needs neither the normalization at zero nor a second derivative nor Assumptions 2–5. It covers the exponential and shifted-power pair in §6.3, arbitrary finite positive numbers of users and links, and even zero individual demands when the total $T$ is positive. It imposes no fixed ranking of link types.

## Reconstruction of the comparison

**1. First-order conditions.** In `MixedBase.lean` and `MixedDeviation.lean`, write

$$
g_j(t)=f'_j(t),\qquad m_{uj}=f_j(x_j)+X_{uj}g_j(x_j).
$$

Moving a small amount from any link used by $u$ to any other link gives the right derivative equal to the difference of the two marginals. Hence each link used by $u$ minimizes $m_{uj}$. Conversely, the supporting line of $f_j$ bounds the change in user cost below by $(z_j-X_{uj})m_{uj}+g_j(x_j)(z_j-X_{uj})^2$. The derivative is nonnegative, and the linear terms sum to a nonnegative quantity because the old row uses only minimizing links. This verifies both directions of `nash_iff`, including entry at zero load.

**2. Balanced loads.** Put $A_j(t)=f_j(t)+t g_j(t)/K$ and $S_j(t)=f_j(t)+t g_j(t)$. The first is continuous and strictly increasing since $g_j$ is nonnegative and nondecreasing. In `MixedBalance.lean`, inverting each $A_j$ on $[0,T]$ with prices clipped to its range gives continuous loads. At price $\min_j A_j(0)$ their sum is zero. At $\min_j A_j(T)$ one link carries $T$ and the sum is at least $T$. The intermediate value theorem gives $y$ of total $T$ with a common minimum $p$ of $A_j(y_j)$ on all positive links. Splitting each $y_j$ equally gives a Nash equilibrium by the first-order conditions.

**3. Two orderings at an arbitrary equilibrium.** In `MixedPrices.lean`, suppose $f_i(x_i)\le f_j(x_j)$. Every user satisfies $m_{ui}\le m_{uj}$, by marginal minimality when using $i$ and by nonnegativity of the derivative term otherwise. Averaging gives $A_i(x_i)\le A_j(x_j)$. If $x_j\gt 0$, choose one user of $j$ and retain the full inequality $m_{uj}\le m_{ui}$ for that user. For every other user the derivative terms alone satisfy $X_{uj}g_j(x_j)\le X_{ui}g_i(x_i)$, either by subtracting the ordered prices from marginal minimality on $j$ or because $X_{uj}=0$. Summation counts each unit price once and yields $S_j(x_j)\le S_i(x_i)$. This last step needs only one user of $j$.

**4. Strict comparison.** In `MixedComparison.lean`, whenever $x_i\lt y_i$ and $y_j\lt x_j$, balance and strict increase give $A_i(x_i)\lt A_j(x_j)$. The first ordering forces $f_i(x_i)\lt f_j(x_j)$, and $x_j\gt 0$ allows the second ordering. Thus each gaining link has social marginal at least as high as every losing link. Subtracting the largest losing marginal from all marginals leaves the weighted sum $\sum_j S_j(x_j)(y_j-x_j)$ unchanged and makes every term nonnegative. If $x\ne y$, conservation ensures a losing link exists. On each changed link, the remainder above the tangent at $a=x_j$ for $b=y_j$ equals

$$
a\bigl(f_j(b)-f_j(a)-g_j(a)(b-a)\bigr)+(b-a)\bigl(f_j(b)-f_j(a)\bigr)\gt 0.
$$

The first term is nonnegative by convexity, and the second is strictly positive even if one endpoint is zero. Summing proves strict increase in social cost whenever the load vector changes. No common support is required.

**5. Every symmetric equilibrium.** In `MixedUnique.lean`, if two equilibria have equal row sums and some aggregate loads fall, some user decreases its total on the set of falling links and compensates outside that set. Its marginal falls strictly on a link where it decreases flow and rises weakly on a link outside where it increases flow. Marginal minimality on the first link before the change and on the second afterward contradict these inequalities. Reversing the comparison gives identical loads. Thus the symmetric equilibrium constructed above can be replaced by any symmetric equilibrium, as required by `Mixed.resolution` in `MixedResolution.lean`.

## Equality and boundary cases

I checked both directions of `Mixed.classification` against `MixedBand.lean`, `MixedNecessary.lean` and `MixedSufficient.lean`. Strict comparison identifies equality exactly with load $y$. For $J=\lbrace j:y_j\gt 0\rbrace$, set $w_j=1/g_j(y_j)$ on $J$ and zero elsewhere. The supporting line at $y_j\gt 0$ gives $y_jg_j(y_j)\ge f_j(y_j)-f_j(0)\gt 0$. Hence $W=\sum_j w_j\gt 0$ because $T\gt 0$.

At load $y$, any two links' marginal vectors across users are ordered componentwise in one direction by their unit prices. Equal averages on $J$ therefore force equality for each user, including users who omit some active links. The common user marginal on $J$ cannot exceed the marginal on an unused link, since the average there is at least $p$ and the vectors are comparable. Subtracting $p$ from the user's common marginal and summing its shares gives exactly the shift and allocation

$$
s_u=\frac{d_u-T/K}{W},\qquad X_{uj}=\frac{y_j}{K}+s_u w_j.
$$

Thus the required conditions are nonnegative shares and $p+s_u\le f_j(0)$ on each unused link. Conversely, when these hold and $\sum_u d_u=T$, the shifts sum to zero, the displayed shares have the prescribed rows and columns, and the marginal conditions hold. These weak inequalities include boundary ties. For a single demand they define an interval, with no entry constraint when every link is used. The demand vectors must also satisfy the total constraint.

As a check on ties, take $K=2$, $T=1$, $f_1(t)=(1+t)^2$ and $f_2(t)=8e^t$. The balanced loads are $(1,0)$ and $p=6$. For any nonnegative split of total one, the first-link shares are exactly $d_u$, with marginal $4+4d_u\le 8$. Every split therefore attains cost four, including the endpoint where the sole positive user is indifferent at the margin. This is a direct example of the classification.

## Limits of this review

The formal target `Mixed.Claim` gives an equal-demand equilibrium and compares every feasible Nash profile of that total with every such symmetric equilibrium. This proves attainment and the fixed-total upper bound directly. It does not separately construct equilibria for every asymmetric split. The paper already takes equilibrium existence as known. For the paper's positive normalized latencies, equation (1) has a positive optimum depending only on $T$ and the network, so division preserves the comparison and the supremum in equation (9) can be restricted to equal demands. This ratio deduction is a mathematical corollary outside the stated Lean theorem. The argument does not locate or guarantee attainment of an optimum over varying totals.

I inspected the Lean definitions, theorem statements and proof steps at source level. I found no proof placeholders or added axioms in these files. I did not compile them, inspect an axiom report, compare an exported statement or replay a kernel. Those checks require a separate verification record.
