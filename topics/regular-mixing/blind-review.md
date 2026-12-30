# Independent blind review of the two-rule contraction theorem

The reports appear in chronological order. The first formal review concerns the 24-module version. The [second formal review](#second-formal-addendum-on-convergence-and-the-liminf-objective) covers the 27-module release and the explicit limiting objective.

30 December 2026 · Agent-assisted review of the anonymized manuscript dated 29 December 2026

**Verdict. Both assertions in the review question pass.** The proof gives one phase-zero floor word and one stationary deterministic threshold, each optimal from every initial law for the specified strict contractions. Both prescriptions attain the same limiting average. The bound on the limsup of the expected average covers history-dependent and randomized policies in the distribution-state process. I found no mathematical gap. The paper is readable for a graduate student. I recommend making one standing sign assumption more visible and give two smaller exposition suggestions below.

I had no part in developing the proof. I reviewed the anonymous question, paper, LaTeX and finite checker, and consulted the linked mathematical sources. This is a judgment on the mathematical argument and exposition. The packet contained no formal proof or exported statement. I make no judgment here on Lean or Rocq coverage, priority or publication readiness.

## Exact scope and original definitions

I used the printed pages of Dinard van der Laan, [Tinbergen Institute Discussion Paper 2010-036/4, 23 March 2010](https://papers.tinbergen.nl/10036.pdf). The PDF page number is two more than the printed number.

- In [§2.1 and (1), pp. 5–6](https://papers.tinbergen.nl/10036.pdf#page=7), each available rule can prescribe state-dependent actions. The selector fixes a sequence of those rules. For distribution $(p,1-p)$ the expected reward before the transition is the inner product with the rule's reward vector. Multiplication of that row by $P_j$ gives first coordinate $P_j(2,1)+p(P_j(1,1)-P_j(2,1))$. Summing expected immediate rewards gives the expectation in (1), with time shifted by one. Every finite real reward vector is bounded. In two states the forbidden slopes $+1$ and $-1$ correspond exactly to the identity and the deterministic exchange. The other matrices have one recurrent class and that class is aperiodic, including a possible absorbing singleton.
- [Section 5, (9), p. 17](https://papers.tinbergen.nl/10036.pdf#page=19) uses the distribution itself as state with deterministic transitions given the rule. [Equation (16), p. 20](https://papers.tinbergen.nl/10036.pdf#page=22) takes the supremum of the liminf expected average. The manuscript's upper bound is stronger. It does not assert optimality against a selector that can observe the realized hidden state.
- [Definition 27 and (28)–(29), pp. 28–29](https://papers.tinbergen.nl/10036.pdf#page=30) require strict discrepancy below one for every contiguous block. The proposed word is (28) with phase zero and zero-based indexing. It meets the strict bound even at integral $m\theta$, since the count then equals $m\theta$. [Definition 35 and Condition 36, p. 35](https://papers.tinbergen.nl/10036.pdf#page=37) allow either assignment of the sides and either tie convention. The second coordinate is $1-p$, so it adds no further threshold type. One empty side at a boundary realizes a constant rule.
- [Theorem 33, pp. 33–35](https://papers.tinbergen.nl/10036.pdf#page=35) addresses eventual regularity for monotone branches satisfying the composition comparison. In the notation of (35), the slopes in [Theorem 38, pp. 37–39](https://papers.tinbergen.nl/10036.pdf#page=39) are $a+b-1$ and $c+d-1$, both in $[0,1)$. That theorem assumes Condition 36 and uses a further composition inequality for its regularity conclusion. [Section 7.1, pp. 40–41](https://papers.tinbergen.nl/10036.pdf#page=42) raises the threshold issue and possible weakening of hypotheses. The new assertion is a precise proposed extension. It establishes Condition 36 throughout the strict-contraction range, including negatives, and constructs a common optimal regular word. It does not settle extensions to more states or rules. I would retain the manuscript's distinction between this formulation and the source's discussion.

## Reconstruction and checks of the proof

**Closing and normalization.** A prefix of length $N$ contracts by at most $\rho^N$ and has a unique closing law. The difference in cumulative reward from any other start is bounded by $D_0\sum_{i=0}^{N-1}\rho^i$. This gives (3) separately for every realized action string. Taking expectation before the limsup is justified directly. No interchange of expectation and limit or assertion about a sample path having its policy's expected value is needed. The same estimate permits changing the initial law of any fixed tail. For a common fixed point, each cycle starts there, so a pure rule suffices.

When the fixed points differ, the normalized interval is compact, contains $[0,1]$, and can extend beyond either endpoint. Its orientation reverses when $v<u$. Subtracting $t(x'-x)/(b-1)$ cancels the $\mathsf R$ slope and leaves (4). Summing changes of $x$ and $x^2$ gives (5) and (6), including $S\ge0$ even if individual terms are negative. Consequently $\lambda\le0$ is settled by a pure rule. On swapping labels $x$ becomes $1-x$ and $\lambda$ becomes $\lambda(1-b)/(1-a)$, so its sign is unchanged.

**Both slopes nonpositive.** The endpoints $aM,M$ form the alternating orbit. I checked $H(aM)=M$ and $H(M)-aM=(1-b^2)(1-aM)>0$. The closed invariant interval contains the cycles by contraction. The bounds $S\le kM$ and $S\le\ell M$ follow respectively from the upper endpoint and (5) at the lower endpoint. Pairing gives a convex comparison with the pure and alternating means. The threshold at $1/2$ sends the upper branch to $x\le0$ and the lower branch to $x\ge1$ even outside the invariant interval. This includes either or both zero slopes.

**One nonpositive slope.** For an independent check of the main inequality in Lemma 5, let $h=x_{i-1}$, $x=x_i$, $d=h-x$, $u=b^{L_i}$ and $\phi=(1-u)/(1-au)$. Substitution of $x=1-u+auh$ gives the one-step identity

$$
x-\phi-\frac{a}{2(1-a)}\big((1-x)^2-(1-h)^2\big)
=\frac{a d^2}{2(1-a)}
\frac{1+a-a(x+h)}{1-a-ad}.
$$

The denominator $1-a-ad=(1-ah)(1-au)$ is positive on $[a,1]$. Since $x\ge ah$ and $h\ge a$, the numerator $1+a-a(x+h)$ is at least $(1+a)(1-a^2)>0$. Thus the right side is nonpositive. The subtracted terms telescope, proving the comparison including $a=0$ and zero gaps. Weighting by $1+L_i$ and adjoining $B=\lim J(L)$ gives a maximum. If a pure rule ties it, that rule suffices. Otherwise a single exceptional letter in a period $m=L+1$ is realized up to rotation by density $1/m$ or $(m-1)/m$ as required by the original labeling.

For the threshold, $y=1-x$ crosses from $y>D$ into $(bD,D]$. The next complement lies between $1-a+aD$ and $1-a+abD$. The first inequality in the return test must be strict, the second weak. Cross-multiplying the two endpoint fractions in (10) gives the positive factor $(1-b)(1+ab^L)$. The lower endpoint is less than one since $b^L(1-a(1-b))\le b(2-b)<1$. This also covers $L=1$. An initial point already on the $\mathsf W$ side is sent to $x\le0$. Otherwise repeated $\mathsf R$ crosses in finite time, even from below zero. All later gaps are exact.

**Positive slopes.** The complement recurrence gives (13) with a uniform error at most $a^h$ after $h$ terms on $[0,1]$. The mean of the sum of $r$ consecutive gaps on a cycle is $r\ell/k$, with multiplicities even for $r>k$. The piecewise linear interpolation of $b^h$ is convex, so Jensen's inequality gives the bound in the correct direction after subtraction and multiplication by the positive $\lambda$. The uniform error controls continuity away from zero. At zero, $\theta X(\theta)$ tends to zero because $0\le X\le1$. Pure choices cover both endpoints.

For any regular tail the open and closed blocks between the indicated occurrences give $(d-1)\theta<r<(d+1)\theta$, with the empty open block harmless. Thus $d-r$ takes the two stated neighboring integer values, or just one in the integral case. Telescoping the positions gives mean $r/\theta$ for $d$, so the empirical mean of $b^{d-r}$ has precisely the required interpolated limit. The uniform truncation bound and the frequency of $\mathsf W$ then give $U(\theta)$. No periodicity assumption enters this argument. A maximizing floor word therefore supplies the reverse bound on the supremum of cycle means even if the maximizing density is irrational.

**Threshold for positive slopes.** In the nested images defining $x(t)$, adding an earlier update can only shrink the image. The last $j$ choices count $\lceil j\theta-t\rceil$ occurrences of $\mathsf W$, so the strict inequality $j\theta>r-1+t$ correctly gives the distance in Lemma 10. Each term of (14) accounts for all later factors. Both letters appear infinitely in the past, giving $0<x(t)<1$. For $t<1-\theta$, the preceding count differs from the cutoff count for some $j$. In the rational case $j=q-1$ gives the right boundary exactly. In the irrational case the small rotation argument supplies this $j$ from a nonempty open interval. A strict change in one distance is enough since all weights are positive. The upper side is weak, which keeps the phase-zero reference on the threshold at equality.

Entry into $K$ holds from both exterior sides by monotonicity and the two branch limits. At a disagreement the lower output is at least $H(F(z))$ and the higher input's output is at most $F(H(z))$. The difference of these bounds is $(1-a)(1-b)>0$, so the order flips and the excess letters alternate. This applies to arbitrary starting times in the trap, including overlapping blocks of the same trajectory. For nonintegral $m\theta$ both adjacent integer counts recur in the reference tail, forcing every test count into that pair. For rational $\theta=p_{\ast}/q$ opposite deviations in length $q$ are impossible. In each residue class the sum of the first $k$ deviations has absolute value at most one for every $k$ by the comparison for blocks of length $kq$. At most one exception per residue survives. Discarding finitely many exceptions gives the strict discrepancy condition for every length. This step is necessary because a non-strict error bound of one alone would not prove regularity.

**Examples.** In Example 7 the listed pre-action coordinates reproduce $8/63>2/21$ at density $2/3$. The irregular word has a block of three ones, impossible in a regular word of that density. Every regular word there has exactly two ones per length-three block and is a rotation of the repeated pattern $011$. The example refutes a fixed-density assertion, leaving the optimized-density theorem intact. In Example 13 the quadratic identity and the two Cauchy inequalities give the upper bound $1/3$. The orbit $1/3,2/3$ attains it with the stated weak tie.

## Exposition

I inspected all 11 rendered pages. The paper separates the two information models early, states both quantifiers clearly, and motivates the reduction to cycles before the algebra. The sign split, two examples and distinct proofs of realization and comparison make the central argument accessible. The displayed steps in Lemmas 5 and 9 are adequate to reconstruct the two most consequential calculations. I saw no missing glyphs, clipped equations or unresolved cross-references.

1. **Repeat the sign hypothesis at the start of §4.** The assumption $\lambda>0$ is explicit after Lemma 3 and remains in force, so this is an exposition issue. It is easy to miss when reading Lemma 8 alone. For example, give the two maps of Example 13 rewards $-p$ and zero. The period $0011$ earns $-3/10$ while the regular $0101$ earns $-1/3$. The claimed upper bound at fixed density would reverse for negative $\lambda$. A short reminder that a pure rule has already settled $\lambda\le0$ avoids this reading.
2. At the start of §2.1 add one sentence that placing the two fixed points at zero and one turns each update into multiplication of the distance to its own fixed point. This explains both the use of complements and the later gap expansion.
3. In Example 7 mention the length-three block argument above. This makes the implication for all regular schedules of that density immediate. The two uses of $t$ for a reward slope and later a phase are locally understandable. Renaming the former is optional.

The historical discussion of increasing-branch itineraries is consistent with [Dance and Silander, Assumption A2 and Theorems 12 and 14](https://www.jmlr.org/papers/volume20/17-185/17-185.pdf#page=24). The manuscript proves what it needs directly. I checked the DOI metadata for [Altman, Gaujal and Hordijk](https://doi.org/10.1145/347476.347482), [Granados, Alsedà and Krupa](https://doi.org/10.1137/140996598) and [van der Laan's journal article](https://doi.org/10.1017/S0269964811000039). My source comparison uses the dated discussion paper. I did not assume identical wording or numbering in the journal version.

## Reproduction and limits

I used Python 3.13.5 with standard library only, assertions enabled. In the anonymous packet run

```sh
python3 -B test_cycles.py
```

I obtained 42,480 normalization checks, 73,710 positive, 131,040 nonpositive and 196,560 mixed cycle cases (401,310 total), 3,195 positive threshold paths, 1,440 single-gap returns and 656 nonpositive steps. The cycle total is $49\sum_{n=1}^{12}2^n$. In the mixed return check, the endpoints tested are those of the closed crossing interval for $y$. The choices of $D$ are its allowed lower endpoint and an interior value.

In this report's directory run the separate [exact checker](independent.py).

```sh
python3 -B independent.py
```

Expected output follows.

```text
Original-coordinate examples passed
Mixed-slope one-gap identities 6156
Mixed-slope full crossing intervals 90
Positive-slope densities and pairs 135 admissible block paths 1122
```

This checks the examples from the original probability and reward data, the sign illustration, the single-step identity for gaps 0 through 26 and the image of each entire crossing interval for selected gaps through 31 with exterior starts. For three positive slope pairs and every reduced interior denominator through 12, it sums (14) as a periodic series. It partitions the whole trap at the threshold through $3q$ steps, retaining the correct endpoints, and checks subblock discrepancies and signs of exceptions at length $q$. These finite checks are corroboration only. The general limit, irrational cases, optimality and uniformity over policies follow from the arguments above.

### Reviewed versions

SHA-256 of each item at the time of review follows.

```text
862f2ca37acac446471f9ce0ecad587512ce5cd97b2c764efce25bb45283dcb2  10036.pdf
a22f28dca2288d60d0bf4dea5b00fd03c9d54ec84d6c9d78411a3530c00d222e  paper.pdf
eca82f5c2c5d2f7ec671c32d15cb162a0f43064c41eb12b99f05f4149921c298  paper.tex
b560324dbb19971bc16e053afd6de0e6fd107bc5fdd96d8f89ec16aa278e76a3  test_cycles.py
c81c5cc4dac386ce9dd7020aa473ee9254584e0fd967ed9abdf1c3931cc706fa  question.md
```

# Formal coverage addendum for the two-rule contraction theorem

30 December 2026 · Independent agent-assisted source review following the [blind mathematical review](#independent-blind-review-of-the-two-rule-contraction-theorem)

**Verdict. The declared statement of the export theorem covers the full deterministic schedule assertion in the question.** I found no missing mathematical case or weakened quantifier in the Lean sources. The statement includes a uniform finite-horizon form of convergence and optimality. The threshold assertion and the formulation in terms of randomized policies remain outside this formal theorem.

This was a source comparison only. I examined all 24 anonymized Lean files following the initial blind verdict. I did not build Lean, inspect an export, run an independent kernel, or obtain an axiom report. The source includes two `#print axioms` commands. I found no local axiom declarations, admitted proofs or placeholders. Those observations do not certify the build or its dependencies.

## Claim comparison

The endpoint is `IndependentRegular.resolution` in `Resolution.lean`, lines 37–38. Its declared type is precisely `IndependentRegular.Claim`, defined separately in `IndependentRegular.lean`, lines 45–52. The separate statement imports Mathlib alone. `CompareRegular.lean` proves the conversion from `Mixing.Claim`. `Resolution.lean` supplies the required proof of `Mixing.Claim`, leaving no such premise in the endpoint.

- The kernel has one argument for the action and two for the old and new state. Each argument has two values. The value `true` denotes rule 1 for the action and state 1 for either state argument. Each row is nonnegative and sums to one. Contracting requires $|P_j(1,1)-P_j(2,1)|<1$ for each rule separately. Rewards are four unrestricted real numbers. This includes equal slopes, reversed order, zero or negative slopes, coinciding fixed points, ties and reducible matrices satisfying the stated contractions.
- The schedule has type $\mathbb N\to\lbrace \mathrm{false},\mathrm{true}\rbrace$. The recursion starts at $p$ and uses the current choice to update the first coordinate of the row distribution. The total sums the current distribution's expected reward before each of the first $n$ transitions. This is the deterministic distribution recursion in the question and implements the expected reward in [van der Laan, (1), p. 6](https://papers.tinbergen.nl/10036.pdf#page=8) through its [distribution-state model, p. 17](https://papers.tinbergen.nl/10036.pdf#page=19). The formal model starts from that recursion. It does not construct an underlying stochastic sample space.
- One schedule $w$, one real density $\theta\in[0,1]$ and one real gain $g$ are chosen before the tolerance, starting law, horizon or competitor. `ZeroPhase` uses integer floor differences starting at zero. `Regular` counts every contiguous block, with strict discrepancy less than one at that same $\theta$, including the harmless empty block. Both match [Definition 27 and (28), pp. 28–29](https://papers.tinbergen.nl/10036.pdf#page=30). The conversion establishes the discrepancy again from the mechanical witness, avoiding any mismatch between separately existential densities in the internal statement.
- For each $\varepsilon>0$ one finite real $B$ works for all $0\le p\le1$, all $n\ge0$ and all deterministic competitors $v$. The upper bound also applies to $w$. For positive $n$ the resulting estimates are

$$
g-\varepsilon-B/n \le S_n(p,w)/n \le g+\varepsilon+B/n,
\qquad S_n(p,v)/n \le g+\varepsilon+B/n.
$$

Given $\delta>0$, take $\varepsilon=\delta/2$ and $n>2|B|/\delta$. This gives convergence to $g$ uniformly in $p$ and an eventual uniform upper bound $g+\delta$ for every competitor. Thus $w$ maximizes the requested liminf simultaneously for every $p$. This argument unpacks the formal inequalities. The endpoint does not use named convergence or limsup operators. It allows $B$ to depend on $\varepsilon$, so it does not assert the sharper fixed additive error of manuscript equation (3) at zero tolerance.

A random distribution-state policy also produces a deterministic word for each realization. The uniform upper estimate can therefore be averaged on paper. Expectations over random policies, the existence of a stationary threshold, and its attainment of this gain are not statements of `IndependentRegular.resolution`. Full coverage applies specifically to the deterministic schedule assertion.

## Review of the alternate proof

The proof controls arbitrary finite prefixes directly. It need not identify the manuscript's series for the maximizing density.

1. **Normalization and contraction.** `Laws.lean` and `Dynamics.lean` bound the change of cumulative reward for a fixed word by the reward Lipschitz constant divided by $1-\rho$, times the distance between starts. `Normalize.lean` multiplies by the fixed-point separation, so it works even when the separation vanishes or changes sign. Its linear potential contributes a uniformly bounded final term. `Resolution.lean` transfers a common estimate at zero to every initial law, with the same additional constant for every competitor.
2. **Other signs and relabeling.** `Pure.lean` uses the change in a squared complement when the normalized reward coefficient is nonpositive. `Alternation.lean` uses a linear potential on the invariant interval and compares the two pure means and alternation. `MixedStep.lean` proves the signed one-gap residual identity reconstructed in the first review. `Mixed.lean` accounts for the unfinished final gap and shows that any rate above the limiting pure rate reduces the maximum search to finitely many gaps. `Periods.lean` includes the unfinished period in the error. `Coding.lean` and `Reorder.lean` restore the exact lower floor convention after interchanging rules. They prefix a suitable letter to the complemented optimizer and bound its effect, while the competitor comparison uses the full bijection of complemented words.
3. **Convex window costs.** For nonnegative slopes the three arrays in `Windows.lean` are the product, a first difference and a cost. For length $k+1$, the cost increment from count $j$ to $j+1$ is the first-difference array at $(k,j)$. Its increments are nonnegative products. The chord through adjacent counts therefore lies below the cost at every integer count. The two adjacent counts chosen in `WindowChord.lean` contain every mechanical block count, including at densities zero and one. Negating the cost gives an affine upper bound attained on those blocks. `Sliding.lean` bounds the aggregate discrepancy between counts in windows of length $k$ and $k$ times the prefix count by $k^2$, independent of the horizon and word. Windows extending beyond the horizon therefore cause only a bounded error.
4. **Telescoping and truncation.** `WindowShift.lean` identifies the initial loss as $(1-x_i)$ times the action bit. Increasing the window length by one separates off the cost with nonnegative coefficient $(1-a)(1-b)^2$ and a difference of consecutive boundary terms. The difference telescopes. With $r=(1+\max(a,b))/2$ and $c=1/(r-b)$, `Decay.lean` and `Residual.lean` bound the remaining loss per step by $(1+c+c^2)r^k$. The choice gives $0<r<1$ and $r>b$ even when $a=b$ or a slope is zero. `Optimization.lean` chooses a finite truncation to fit the tolerance, then propagates the affine bound back to length zero. No summation over infinitely many boundary errors or exchange of limits is required.
5. **Selecting one density.** `Support.lean` defines affine upper estimates $uX_n+nv+B$ in the prefix count $X_n$, together with near attainment at a fixed density. `Envelope.lean` takes $g$ as the infimum of feasible constant rates. A single near-attainment estimate at zero gives nonemptiness and a lower bound. For $u>0$ a feasible estimate imposes a lower endpoint $(g-v)/u$ on the desired density. For $u<0$ it imposes an upper endpoint. Combining any pair of opposite slopes with positive weights cancels the count, so each lower endpoint is at most each upper endpoint. The bounds $0\le X_n\le n$ handle the interval endpoints. Taking the supremum of zero and all lower endpoints produces a density independent of tolerance. Near attainment there gives the lower estimate at $g-\varepsilon$, and the infimum supplies the competing upper estimate at $g+\varepsilon$. This closes the possible quantifier gap between choosing one optimizer and choosing a different word at each precision.

## Reviewed source identity

The SHA-256 values of `IndependentRegular.lean` and `Resolution.lean` respectively were

```text
e92f2ded08216a040cf16e2b197da0fb766125e938f77cc19ea4946146123c63
44955d232f2e6c174cbb7cc48c9be724cf7d1574c34f206512094b360b9f8ab0
```

In the supplied directory of 24 source files, the following command identifies the full set.

```sh
export LC_ALL=C
shasum -a 256 *.lean | shasum -a 256
```

The resulting digest was `0ee2f6d0426ad4b6afb21f08e556952245fa1755ec9e50bb47a73d59975c94e8`.

# Second formal addendum on convergence and the liminf objective

30 December 2026 · Independent agent-assisted source review following the [blind review](#independent-blind-review-of-the-two-rule-contraction-theorem) and [first formal addendum](#formal-coverage-addendum-for-the-two-rule-contraction-theorem)

**Verdict. The declared theorem `AverageControl.resolution` covers the entire deterministic schedule assertion, including explicit convergence and liminf optimality.** I found no mathematical gap in the three added modules. The earlier finite-horizon estimates remain part of the new conclusion. The new modules formalize the passage from those estimates to the limiting criterion that the first report explained in prose.

## Statement and quantifiers

`AverageClaim.lean` imports only `IndependentRegular`. Its separate specification `AverageControl.Claim`, lines 31–43, keeps the stochastic kernel, strict contractions, arbitrary real rewards, zero-phase floor word and strict discrepancy condition of the original statement. The proof in `Resolution.lean`, lines 10–13, takes the same $w,\theta,g$ from `IndependentRegular.resolution` for all conclusions. No choice of schedule, density or gain depends on the initial law, tolerance, horizon or competitor.

For each $p\in[0,1]$, the new conclusion includes the usual $\varepsilon,N$ definition of convergence of $S_n(p,w)/n$ to $g$, equality of its liminf to $g$, and an upper bound $g$ on the liminf of every deterministic competitor. Competitors need not have a limiting average or a limiting frequency. Although the convergence clause places $N$ after $p$, the retained prefix estimates are uniform over $p$ and all competing words.

The deterministic total already sums the expected immediate rewards under the pre-action distribution. Thus the liminf follows expectation, as in [van der Laan, equation (1), p. 6](https://papers.tinbergen.nl/10036.pdf#page=8) and the [distribution-state formulation, p. 17](https://papers.tinbergen.nl/10036.pdf#page=19). The theorem starts from this distribution recursion. It does not construct the hidden random chain. The stationary threshold and the expectation over randomized distribution-state policies remain paper-only.

## Checks of the limiting argument

1. **Positive horizons.** Lines 14–27 of `Resolution.lean` apply the common bounds at $\varepsilon/2$. Choosing $K>B/(\varepsilon/2)$ and $n\ge K+1$ ensures $n>0$ and $B<n\varepsilon/2$. This gives $g-\varepsilon<S_n(p,w)/n$ and $S_n(p,v)/n<g+\varepsilon$ simultaneously for all $v$. Taking $v=w$ proves the two-sided convergence estimate. The division convention at $n=0$ cannot affect these tails.
2. **Meaning of liminf.** `AverageClaim.lean`, lines 27–29, defines the real supremum of all eventual lower bounds. For each starting index $N$, the lower bounds of that tail are precisely the numbers at most the tail infimum. Taking the union over $N$ and then the supremum gives the standard liminf. The proof checks that the set used by `sSup` is nonempty and bounded above, avoiding reliance on any default value for an ill-posed supremum.
3. **Existence and upper bound.** In `BoundedMeans.lean`, `law_unit` proves that the law stays in $[0,1]$ by stochasticity. Then `floor_total` bounds every total below by $n$ times the smallest of the four rewards. This makes the set of eventual lower bounds nonempty from horizon one, even for negative rewards. For any competitor, an eventual lower bound $y>g$ contradicts the eventual strict upper estimate at $\varepsilon=y-g$ by taking the maximum of the two starting indices. Hence $g$ bounds the set above, and `csSup_le` gives the claimed competitor inequality.
4. **Attainment.** If the chosen word's supremum were $s<g$, the lower estimate at $(g-s)/2$ would make $(g+s)/2$ an eventual lower bound larger than $s$. Lines 47–55 use `le_csSup` with the established upper bound to rule this out. This step does not require $g$ itself to be an eventual lower bound.

The new endpoint uses an explicit sequence definition of liminf. It does not state a library equivalence with `Filter.liminf` or a separate limsup theorem. Neither is needed for the specified deterministic criterion. This was a source comparison only. I did not build the sources, inspect an export, run a second kernel or obtain an axiom report. The source requests `#print axioms AverageControl.resolution`. I found no new local axiom or admitted proof.

## Reviewed source identity

I checked SHA-256 for the added files and the renamed earlier endpoint.

```text
9357a57dd85b28b7282c02a8e38c0928fc9f71bb703587ab2a49490088d6c2db  AverageClaim.lean
f89937de005039b2f17a2ed6912f5f3061e912afdb07db8ecc3f4326ab0cac02  BoundedMeans.lean
8869a4934715e8858272e570eecb04683a840d4536f4b74bc448d13fd41b2718  Resolution.lean
44955d232f2e6c174cbb7cc48c9be724cf7d1574c34f206512094b360b9f8ab0  UniformOptimum.lean
```

Run the following in the supplied 27-module directory. The first command after the locale setting hashes the full manifest. The second reconstructs the earlier manifest by removing the three additions and restoring the earlier filename in the manifest only.

```sh
export LC_ALL=C
shasum -a 256 *.lean | shasum -a 256
shasum -a 256 *.lean |
  sed -e '/  AverageClaim.lean$/d' -e '/  BoundedMeans.lean$/d' \
      -e '/  Resolution.lean$/d' -e 's/  UniformOptimum.lean$/  Resolution.lean/' |
  sort -k 2 | shasum -a 256
```

The two digests were

```text
ac6d9303e2b71a29dfe2f2ea316b282ca7031aac5054e542a80a00b31dd9b2d0
0ee2f6d0426ad4b6afb21f08e556952245fa1755ec9e50bb47a73d59975c94e8
```

The second digest matches the first addendum. All 24 earlier modules agree after the rename.

## Coordinator response

The [final manuscript](paper.pdf) now repeats $\lambda>0$ at the beginning of Section 4, explains the normalization at the fixed points and the length-three block test in Example 7, and separates the reward slope from the phase. Section 1.2 makes the subtraction of the convex costs explicit. The [second reader](reader-review.md) checked this revision. The [verification record](verification.md) distinguishes the formal schedule guarantee from the written threshold and randomized-policy arguments.
