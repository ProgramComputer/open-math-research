# Blind follow-up review of the quadratic dominant-strategy result

**Independent agent-assisted review.** I read the anonymous manuscript before examining the sixteen Lean files. I had reviewed the earlier anonymous mathematical argument but took no part in developing it. This follow-up concerns the supplied text and formal source. I did not run a Lean build, check axioms, replay an export, compare a compiled declaration with an independent export, or inspect a rendered PDF. The SHA-256 digests at the end identify the files reviewed.

## Manuscript and source comparison

**Mathematical verdict.** The manuscript settles the quadratic case of Christodoulou and Gairing’s question. In finite unweighted atomic congestion games with nonnegative coefficients and degree at most two, the maximum ratio of the cost of a weakly dominant profile to a positive optimum is $13972870/6233467$. The construction attains the maximum with 326 players. The minimum player count, strict supremum without attainment and seven-player limitation of the two endpoint tests are also correct. The proof does not depend on a formal build or numerical approximation.

I used the published [definitions, p. 10:5](https://dl.acm.org/doi/epdf/10.1145/2841229#page=5) and [question, §5, p. 10:13, above (15)](https://dl.acm.org/doi/epdf/10.1145/2841229#page=13) that I checked in the ACM reader at the first review. The [10 December 2013 manuscript, pp. 6–7 and 17](https://www.csc.liv.ac.uk/~gchristo/Giorgos%20Christodoulou_files/CG13pos.pdf#page=17) poses the same question. The article’s Theorem 5.3, the earlier Theorem 5.2 and the journal equation (15) are distinguished correctly. The cited [affine precedent, ESA 2005, p. 67, (3)](https://doi.org/10.1007/11561071_8) has the stated role.

The manuscript fixes the same opponents in the two costs being compared. This matches the use of Definition 2.2 in (15). It permits indifference at every opponent profile, uses the worst dominant profile and explicitly requires positive optimum for a ratio. The cost inequality remains valid for zero optimum. Higher degrees and the cost of arbitrary Nash profiles fall outside the claim.

### Argument and changes since the initial review

- The deviation polynomial counts the common users in the load but cancels their own cost differences. Forcing the tested player’s action avoids conditioning on a null event. Independent opponent choices give exactly the stated two means and variance, including the vacuous cases of empty groups. Inter-resource independence is unnecessary.
- The seven-player example now precedes the test weights. Its individual gaps follow from $k(6-k)\binom6k=30\binom4{k-1}$ on the interior and the uniqueness of the polynomial coefficients after the change of variables. The formula averaging over an $m$-subset correctly gives load $a+y-b$. The eight costs and seven gaps match my separate exact enumeration from the initial review. In particular the comparison profile is optimal. This rules out the sharp bound from the two journal inequalities alone.
- The displayed summed inequality now makes the sign of the deviation term unambiguous. The first three tight equations reduce to the displayed normalized expressions. The fourth is $24933868a-22786138=0$. This determines a candidate. The separate integer inequality and attaining construction prove its optimality without needing any assumption about the selection of tight rows.
- The substitutions, constants and strict comparisons in the four integer ranges agree with the arithmetic I checked in the first review. The reasons for $w=4x-11y$ and the split at $y=120$ are now stated. The two zeros in the nine-row table and the zero on $w=-1$ exhaust the possibilities with positive $x$. The case $x=0$ allows all constant terms and only loads $y=0,1$ for the other powers.
- The three successive cancellations give the stated positive vector of weights. Permutations act transitively on the distinguished player and the set of opponents choosing the first action. This justifies one difference per count. Its vanishing for all counts follows by polynomial uniqueness. The ratio of the two costs and the upper bound against every comparison prove optimality. At positive-cost equality every active monomial has zero slack. The vanishing weighted $r$ and $p-q$ sums then force the large disjoint row, proving the minimum size. Strict dominance makes the first test strictly negative at an optimal comparison distinct from $D$, so the private-cost perturbation approaches an unattainable supremum.
- The finite grouping argument for arbitrary resource sets is valid when both comparison costs are finite. Each nonempty group has finite coefficient sums by nonnegativity and positive integer load on at least one side. The comparison uses only hybrids of the two profiles. The text appropriately limits this extension.
- The supplementary explanation now supplies the missing reasoning behind the cubic discriminant check, the finite range, the interpolation grids and the independent potential calculation. The instructions distinguish the Python versions and expected results.

### Readability

The prior substantive recommendations were addressed. The opening motivates dominance, the roadmap explains how the three tests and the matching example fit together, and the early worked example shows exactly why a third test is necessary. The numerical choices, congruence and exceptional strip are sufficiently explained for a graduate reader. The proof stands independently of the software. I see no remaining mathematical or readability blocker.

One small wording change would improve precision in the first paragraph. The lower bound on the worst price of stability is the equilibrium cost **divided by a positive optimum**. A cost by itself has units and can be rescaled. In the publication copy, replace any anonymization placeholders in the script and source links. The two DOI links here point to Crossref metadata. Canonical DOI links would take a reader directly to the articles. The anonymous copy cannot establish final byline, credits, link completeness or PDF layout.

## Lean source and mathematical scope

**Statement verdict.** `Congestion.Claim` gives an exact specification of the **finite weak-dominance inequality and sharpness** asked for here. `Congestion.resolution` declares this same proposition and supplies both conjuncts. The target covers the price itself by a universal upper bound and a matching positive-optimum witness. It does not purport to formalize every clause of the longer manuscript theorem. I found no discrepancy in the mathematical meaning of the supplied source.

### From the published model to the formal definitions

1. In `CongestionClaim.lean`, a resource subset is its Boolean membership function. A profile chooses one such function per player. The arbitrary predicate `allowed` represents the original player-specific strategy families. The existence of a legal dominant profile provides an action in every family, so allowing a game structure with an empty family creates no loophole. The upper bound also allows the harmless empty player type. All finite player and resource sets admit encodings in the indicated universes. A decidable equality on the finite player set allows deletion of the tested player.
2. `Game.coeff` has natural indices, while `cost` sums precisely over `range 3`, the powers zero through two. Any nonnegative triple of real coefficients extends by zeros at unused indices. `seen` counts one plus the selected resource’s other users. Multiplication by `bit (a e)` charges that quantity only if the tested action includes the resource. Thus `cost g i a s` is the cost after substituting action $a$ for player $i$ against the other players of $s$. The own coordinate of $s$ is irrelevant. `total` is the sum over players with their actual actions.
3. `Dominant` requires the numerator profile to be legal and compares its action against every allowed alternative for every legal profile. Every legal opponent assignment extends to such a profile by using the dominant action in the omitted coordinate. This is the original quantifier over arbitrary opponents. It does not restrict them to two profiles or to equilibria.
4. The first conjunct of `Claim` compares that profile to **every** legal profile in **every** finite game. The positive integer multipliers are in the right direction. In any admitted game the finite nonempty set of legal profiles contains a minimizer. Taking that minimizer gives the upper bound for positive optimum, and zero optimum also forces zero cost by nonnegativity.
5. The second conjunct supplies a finite resource type and a game on `Fin 326`. `Attained` requires a dominant profile, a legal comparison with strictly positive total cost, optimality of that comparison against every legal profile, and exact equality with the same multipliers. There is no division at zero or limiting argument hidden in the formal target. Together the two conjuncts determine the maximum over positive-optimum games, even though the target uses neither an explicit maximum operator nor division.

### Proof dependency review

I traced every local module in the import closure of `Resolution.lean`. The following observations concern what the source proves if elaborated and checked.

- **Averages and resource loads.** `Moments.lean` constructs a finite product of Boolean weights, proves factorization for different coordinates, and restricts nonpositivity of averages to $0\le t\le1$. Purely algebraic identities hold for all real $t$. `Load.lean` derives first and second moments of a sum plus one. `Users.lean` counts users and overlap, including the subtraction of the tested player's own contribution from the mean and variance. The single bit per player controls the entire action, as required.
- **Tests and costs.** `SlackDefs.lean` encodes $p,q,r$ with real subtraction. `Tests.lean` handles each membership pair and each exponent at most two, cancels common users and obtains the same deviation polynomial. Its sign test establishes legality of every hybrid before applying dominance. `Aggregate.lean` proves the conversion from the individual costs to the sums over resources and powers, both for actual totals and mixed differences. In particular the resource arithmetic is connected to the original player costs.
- **Upper inequality.** `SlackPoly.lean` covers the four ranges of $4X-11Y$. In the negative strip, writing $V=11Y-4X$ gives $Y+V=4(3Y-X)$. This enforces the needed residues, including the omitted integers between 83 and 87 when $V=1$. `Slack.lean` treats constant and linear terms, the low quadratic range, and the overlap term in the high range. The proof uses integer falling products and casts differences to the reals with the correct order hypotheses. `Upper.lean` weights the three comparisons by $8529429,13689031,5727280$, uses the nonnegative coefficients and concludes the cross-multiplied inequality. These modules need nonnegative slack only. They do not classify its zeros.
- **Symmetric construction.** `Orbit.lean` uses resources indexed by a type and a permutation. The relabeling of resources composes with the inverse permutation on players, preserving incidence, cost and deviation. `Patterns.lean` uses the first $x$ and last $y$ players as disjoint base sets, with exactly the four proposed load pairs and weights. It evaluates both costs and the vanishing mixed bill by permutation invariance. For a given ordered pair of user sets there are $x!y!(326-x-y)!$ permutations giving it. With coefficient $W$ per permutation, this multiplies each original type’s total coefficient by $326!$. The resulting totals are $326!\cdot55891480$ and $326!\cdot24933868$, as described in the manuscript.
- **From cancellation to individual dominance.** This part takes a different valid route from the manuscript. `Bernstein.lean` considers the symmetric aggregate over **all** players’ bits. After substituting $t=q/(1+q)$ and clearing denominators, the weight of a mask with $k$ true bits is $q^k$. Comparing at $2q$ and $q$ removes one other level while preserving the target level up to a nonzero multiplier. It follows that the aggregate vanishes at each mask. This alone would not establish dominance. `Indifference.lean` supplies the necessary extra argument by strong induction on the number of true bits. For each player with a true bit, switching her bit off preserves her own difference, which vanishes by induction. Transpositions show that the players with false bits have equal differences. Since these sum to zero, each must vanish whenever the class is nonempty. `Dominance.lean` verifies own-bit irrelevance, equivariance, and the representation of every legal profile by a mask. Its only possible alternatives are the two permitted actions, so it obtains full individual dominance.
- **Conclusion.** In `Resolution.lean`, `Example.attained` combines the cost identities, dominance, legality and positivity of the permutation count. It applies the general upper inequality against an arbitrary legal profile to certify optimality. `Congestion.resolution : Claim` then supplies the general upper theorem and the concrete existential witness. The specification in `CongestionClaim.lean` imports no proof module.

### Formal boundary and outstanding checks

The separate statement does **not** assert a 326-player lower bound on all attaining games, classify equality cases, address strict dominance or its nonattainment, establish the seven-player example or extend to infinite resource sets. These are manuscript arguments. Likewise, `Claim` does not require the witness to have exactly two distinct actions per player or only pure quadratic latencies. Those features are visible in the supplied construction. Its coefficients vanish outside degree two, and a resource in the first type with a permutation sending the player to index 325 distinguishes the two allowed actions. The factorial correspondence to the normalized manuscript model is explanatory. Lean uses the permutation model directly. An accurate verification label must specify the finite weak bound and sharpness rather than all clauses of Theorem 1.

I saw no explicit local axiom, admission, placeholder proof, unsafe definition or native decision shortcut in these sources. The final file requests `#print axioms Congestion.resolution`. That directive is not the resulting axiom report. The external imports, elaboration and resulting theorem require the separate hosted check on the actual pinned dependencies. In particular the reviewed spelling in three modules is `Mathlib.Basic.Real.Basic`. I have not checked import availability against a mathlib installation. Check the host’s source hashes against those below before associating any build or export report with this review. I make no claim of successful compilation, kernel replay or publication readiness.

I reran `python3 -B short.py`, `python3 -B check.py` and `python3 -B independent.py`. All three completed successfully, reproducing the cost and cancellation checks, the 14,280-pair auxiliary check and the entire seven-player cost list. These arithmetic checks are independent of the pending Lean build.

## SHA-256 of reviewed inputs

The following digests cover the anonymous TeX, all sixteen Lean sources and the three accompanying arithmetic scripts, as supplied.

```text
8fdfa9382ec8cffb66712787a32a9833a72390493cf71c64eb7712c7ebd8449a  anonymous.tex
2ec414a54974eaabfe111336f68c194641687b9169327acc398d6394b99f4768  Aggregate.lean
c6aba6167f4270c466dc06af65fa19945221bf46fd8e4dd6d19a962804f65039  Bernstein.lean
86e7baf8358de982dc7590d01b16f12cbedb3f0e0be264686304c374dc4206aa  CongestionClaim.lean
deebd5bc423f83e638ded5fb63cb659a6b41dbe4e0f76d27b9004720fd6a2c55  Dominance.lean
f16b1a9fa695b8fdca84c64a1112054081426083a09d1f453064e477813c626d  Indifference.lean
0b6cc4e56e872d319663d1f3c60670cc62b3c13583eb436a1331835867199f34  Load.lean
7dccc465a5287edf106c5f40b4f9fb3c694910017a482026a09a63ccaf60a494  Moments.lean
066830fe18ea76fc88f6583d12fbb5dd7e973a9c294b4eab60a8a8819a9f3bf0  Orbit.lean
c35f82716453abcd27d558ca7609ab557fc5d9286c09044595e5e5fce8e5ea6e  Patterns.lean
959db31fe31f2f26f94d1cd0bce3fd1659b166ba6e49f9aeaaf5d47c4011c57c  Resolution.lean
096904d08bd6513e95af2f979b09f07ac16b8d40c3f5e7d5689e99d668c14444  Slack.lean
b8f55e9715ea429b4d4cd013896a67027e7f1ea0768ed1e4884dae10d9bdf8ef  SlackDefs.lean
a1ba13f3a1bed0ca05734e2bb9997d995fb86dbdc422641dc5575d162b37d5eb  SlackPoly.lean
f2b6cb1c6644700747c2b1860991bbd945e7d0ca59ba7347aaf999a3810fe882  Tests.lean
d04504fbc71ba9e163ed38f2aea061bfdeccd190d6eb3dbae350fbb859562c67  Upper.lean
068f10086860e34923801b3a79b24dedd5ac87dfd8818cbe69b442f58131d248  Users.lean
52720cecd9ea67dd86989bb87ba564f455626243fe071eadd9dab2cc12344310  short.py
71ad77163b9bf31f1c1e192049e8166f00563d945b5a376f4b75cf9490e2906d  check.py
6db715790e25b4cd167478df06c2fd3b522b95eaa831322d2e3bd3d085556bc7  independent.py
```


## Coordinator follow-up on 29 December 2026 UTC

The introduction now divides the unique equilibrium cost by a positive optimum in the price of stability comparison. The final manuscript restores the byline, AI credits and repository links. The topic README links directly to the journal statement. The bibliography identifies both DOIs and links to Crossref records for automated access. The dated author manuscript is linked in the [source record](https://github.com/ProgramComputer/open-math-research/issues/877). Its host timed out during a later automated check.

The coordinator matched the sixteen reviewed Lean hashes above against the audited commit. The [separate build record](verification.md) supplies the axiom check, statement comparison and independent replays. The clean build, rendered pages and three Python checks passed. The edits to the manuscript after review concern the opening ratio, the verification status, the source link and the removal of anonymization.

---

## Initial review of the untypeset argument

The following review predates the manuscript and formalization. Its open questions are addressed by the follow-up above.

**Independent agent-assisted review, 28 December 2026.** I received the anonymous mathematical text, two Python scripts and references to the original question. I took no part in developing the argument. I reviewed the text against the primary sources and wrote [a separate exact checker](independent.py) that imports neither supplied script. This review covers the mathematical argument and its exposition. It does not establish priority or assess a typeset manuscript.

**Verdict.** The proposed proof settles the quadratic case of the question. For positive optimum, the maximum over weakly dominant pure profiles is $13972870/6233467$. The 326-player example attains it, and no smaller player count does. Strict dominance gives the same supremum. The upper bound also holds as a cost inequality when optimum is zero. I found no mathematical gap. The text should clarify a few conventions and motivate the numerical choices before publication. No Lean or Rocq theorem was supplied or checked. The Python checks provide exact arithmetic evidence alongside the proof.

## Source and scope

I read George Christodoulou and Martin Gairing, [*Price of Stability in Polynomial Congestion Games*](https://doi.org/10.1145/2841229), ACM Transactions on Economics and Computation 4(2), article 10. The PDF footer gives December 2015. I checked [§2, p. 10:5](https://dl.acm.org/doi/epdf/10.1145/2841229#page=5) and [§5, p. 10:13](https://dl.acm.org/doi/epdf/10.1145/2841229#page=13) in the ACM reader. The open question precedes (15). Theorem 5.3 gives the quadratic upper bound $7/3$, with an approximate $2.242$ mentioned in footnote 3. The [10 December 2013 version](https://www.csc.liv.ac.uk/~gchristo/Giorgos%20Christodoulou_files/CG13pos.pdf#page=17), pp. 6–7 and 17, also poses the question and numbers the quadratic theorem 5.2. Equation (15) in the earlier version differs from the journal numbering. The proposed discussion of two endpoint tests correctly cites the journal.

The players are atomic with unit load. Their available actions may differ. A resource charges each user a polynomial in the total number of users, with nonnegative coefficients. The social cost is the sum of player costs. The denominator is the minimum social cost over pure profiles. A weakly dominant profile must supply a minimizing action for each player at every fixed choice of opponents. In Definition 2.2 the symbol $s_{-i}$ is reused under a quantifier. Reading the left side as $C_i(s_i,s_{-i})$ with the **same** opponents as the right side agrees with the notation in §2 and with (15). Freezing the entire left profile would make every player's realized cost a global minimum, hence the ratio at most one. The proposed text uses the intended interpretation.

The numerator ranges over dominant profiles themselves. A weakly dominant action may always tie. Indeed in the equality game every action is weakly dominant, so with several such profiles their social costs need not coincide. The result addresses the worst dominant profile. It leaves open any higher-degree cases and makes no assertion about arbitrary Nash equilibria. The strict perturbation also yields the same supremum if one requires a unique dominant profile.

The source calls $E$ a resource set without explicitly qualifying its cardinality. The proof covers the standard finite model. Even if one allows arbitrary resource sets with finite costs at $D,O$, group resources by the two sets of users under $D,O$. There are finitely many pairs of sets. Ignore the pair of empty sets. Every remaining group's coefficient sums are finite because a resource used at a positive integer load costs at least each of its coefficients to a user. Replacing each group by its summed polynomial preserves costs in every hybrid of $D,O$, including all tested deviations. This observation also preserves the player-count obstruction. It would make the scope unambiguous if needed.

I checked the affine precedent in Christodoulou and Koutsoupias, [ESA 2005, p. 67, (3)](https://doi.org/10.1007/11561071_8), also in their [author version, pp. 6–7](https://cgi.di.uoa.gr/~elias/papers/paper-ck05b.pdf#page=6). It gives indifference at every opponent count followed by a private-cost perturbation. The analogy is appropriate.

## Upper bound

1. **Deviation identity.** On a single resource, users in both sets cancel. When a player uses the resource only under $D$, fixing her on it leaves $z$ common users and independent counts from $u-1$ and $v$ potential users, with success probabilities $t$ and $1-t$. For a player using it only under $O$, these counts instead have sizes $u$ and $v-1$. This gives the stated means and variance, and expansion gives the proposed $p,q,r$. Empty groups supply zero. Fixing the tested player's action avoids conditioning on zero-probability events at the endpoints. No independence between resources is assumed.
2. **Weights and direction.** The three weights are $8529429$, $13689031$, and $5727280$. Writing their sum of tests as $T$, dominance gives $T\le0$. Summing nonnegative resource slacks gives $0\le L C(O)-N C(D)+T\le L C(O)-N C(D)$. This proves the desired cost inequality. Nonnegative latency coefficients are essential here. The ratio reduces by a factor of two and its decimal expansion begins $2.241588830100488$.
3. **Constant and affine terms.** The constant slack is $(L-N)x$. Both substitutions for the affine slack check. The integer bounds on $y$ or $x$ use $(L-N)s^2-(B-A)s=(B-A)s(3s-1)$. For $x>0$ either this is positive or the other terms include a strictly positive $At$. Thus neither degree can have zero slack at a positive $x$.
4. **Quadratic terms with $x\le y$.** The displayed expansion checks. The second line is at least $2Lx^2e+Lxe$ by $e^2\ge e$. At positive $x$, equality forces $e=0$, then $x=1$ and $z=0$. At $x=0$ the affine and quadratic slacks vanish exactly for $y=0,1$.
5. **Quadratic terms with $x\ge y$.** The coefficient of $z$ is $2(B-3G)(x-y)+(B-A)(2y+1)>0$. At $z=0$, the substitution $w=4x-11y$ gives the stated $P$ including its scale 64. Its admissible range obeys both $w\ge-7y$ and $w\equiv y\pmod 4$. In the term independent of $w$ and the two completed squares the differences $4ac-b^2$ are respectively $3958654803264$, $138607346754351104$ and $6360555190139$. For $w\ge0$ and positive $x$ the result is strict, including $y=0$ where $w>0$. For $w\le-11$ the two coefficient margins in the displayed majorization are $6809762$ and $52529376$, both strictly positive.
6. **Remaining integer strips.** My independent substitutions reproduced all nine rows. The smallest value of $4\cdot60011p_1-p_2^2$ is $7387541186800$. Thus only the two rows with $p_0=0$ and shift zero give equality, namely $(1,1)$ and $(2,1)$. In the last strip the factorization checks. At $3,83,87$ the respective values of $Q$ are $-13552640,-13860480,6287824$, with $Q'(87)=5277120$. Convexity gives negativity throughout $[3,83]$, and monotonicity gives positivity from 87 on. The congruence excludes all integers in the intervening open interval. The sole equality in this strip is $(239,87)$.

## Construction, strictness and minimality

Each of the four types uses exactly $\binom{326}{x}\binom{326-x}{y}$ resource labels. The weights and costs are positive where required. The action labels are distinct and the two user sets on each resource are disjoint. Summing one type's costs gives $Wx^3$ at $D$ and $Wy^3$ at $O$. I recovered all four table rows and the three zero column sums. There is no circular use of dominance to infer the identity $H=0$. Lemma 1 computes $H$ for any profiles.

Simultaneous permutation of player names and resource labels preserves costs and is transitive on pairs consisting of a distinguished player and a $k$-subset of opponents. Consequently the claimed common difference $h_k$ exists. Multiplying it by the binomial probabilities and summing gives the displayed identity. The change of variable maps $(0,1)$ onto $(0,\infty)$ and every binomial coefficient is nonzero. This proves individual indifference for every pure opponent profile. There are exactly two available actions per player, so this suffices.

The computed costs are $55891480$ and $24933868$. The general bound at every comparison profile now certifies optimality of $O$. The private charge raises each player's alternative by exactly $\epsilon$ against every opponent profile. The optimum is squeezed between $24933868$ and $24933868+326\epsilon$, proving the claimed strict supremum. In fact strict dominance cannot attain positive-cost equality because $O\ne D$ would then force a strictly negative endpoint sum.

For minimality, equality forces every positive-coefficient slack and all three tests to vanish. The endpoint sums force zero totals of $p,q$, then the midpoint forces zero total of $r$. At $x=0$, each permitted zero-slack term has $p=q$ and $r=0$, including arbitrary constant terms. Among the zero-slack terms with positive $x$ the only nonzero $r$ values are $-6$ and $3363456$. Absence of the latter eliminates the former by nonnegativity of coefficients. The remaining $(1,1)$ term has $p-q=6$ and is also excluded. Positive social cost at $D$ precludes this. Hence a resource with $239+87$ distinct users across the two profiles is necessary. This proves the claimed minimum for exact weak attainment, with no restriction on the number of actions in competing games.

The seven-player example also checks. In order of the number of opponents on $D$ the individual gaps are $0,1,8/5,9/5,8/5,1,0$. The aggregate polynomial is $42t(1-t)$ and the endpoint cost ratio is $141/61$. In fact $O$ is optimal even here. My direct computation of social costs by the total number on $D$ gives $61,69,561/7,3263/35,3747/35,843/7,925/7,141$. Thus (15) alone is insufficient even if one adds optimality of the comparison profile. This does not refute the published $7/3$ bound.

## Reproducibility and independent computation

I ran the following commands with CPython 3.13.5 and ordinary assertions. All passed.

~~~sh
python3 short.py
python3 check.py
python3 independent.py
~~~

The first two checkers share their slack definition and lower-bound routine. Their tensor-grid identity checks are valid by separate degree at most three. The direct ordered-pair formula in the common routine expands the square as one plus three times the count of other users plus their distinct ordered pairs. Its scale is $n(n-1)(n-2)$, common to both actions.

For the second upper check, put $s=(x-y)/y$ when $y>0$. The disjoint slack is $y^3f(s)+y^2g(s)+yh(s)$. The shifts by 2 give positive coefficients for $s\ge2$. At $y=0$, the leading coefficients handle $x>0$. For $y=120+t$, divide by $y$ to obtain the quadratic in $t$ with coefficients $f$, $240f+g$, $14400f+120g+h$ in descending order. Each cubic has negative discriminant, positive constant and positive leading coefficient. Its unique real root is negative, so it is positive on $s\ge0$. The remaining $1\le y<120$, $y\le x<3y$ give exactly $14280$ pairs. The supplied script finds the three claimed zeros and minimum positive slack $866280$. These deductions explain the numerical checks in the script.

My independent checker uses a distinct derivation. For monomial $j$, let $F_j(K)=\sum_{i=1}^K i^j$. In the basis $\binom K1,\binom K2,\binom K3$, its coefficients for $j=0,1,2$ are $(1,0,0),(1,1,0),(1,3,2)$. With a different mixing variable for each player the expected resource potential is multilinear. Its partial derivative fixes that player's two actions in turn and subtracts, yielding the deviation in the player's resource cost since $F_j(K+1)-F_j(K)=(K+1)^j$. Differentiating along the diagonal sums these derivatives. I counted subsets of at most three users to obtain this polynomial, recovered both weight vectors by signed minors, and checked the identities by exact interpolation and the integer inequalities separately.

For the lower check, I counted every possible split of a $k$-subset of opponents among the two resource user sets and their complement using binomial coefficients. This gives the entire distribution of the resulting load before squaring it. It recovers both action costs for all 326 opponent counts and the social costs of every type of pure profile. The same method checks the seven-player example. The expected final line of the independent script is “All independent exact checks passed.”

## Readability and recommended edits

The roadmap, short lemmas, sign cases and explicit small obstruction are effective. A graduate reader can follow the proof without either Python script. The main difficulty is understanding how the numerical choices fit together. I recommend the following edits.

- Define the worst ratio explicitly over positive-optimum games and dominant profiles. State that the cost inequality covers zero optimum. Mention that weak dominance permits universal ties. The example exploits this property, and the strict limit explains why the constant is robust.
- In Lemma 1 use “fix the player on the action that uses the resource” in place of conditioning on an event which may have probability zero at $t=0,1$. Display the summed inequality involving $T$ above. These are clarifications of valid steps.
- Explain the choice of weights before listing the large integers. Put $a=A/N$ and divide the four tight equations by $N$. The first three equalities yield $B/N=2a-1/2$, $L/N=3a-1/2$ and $G/N=4(1-a)/3$. The last normalized slack becomes $24933868a-22786138$. This shows why the four equations determine a unique ratio and why the last row matters. The lower weights solve the three column cancellations, up to a scale.
- Motivate $w$ by $4\cdot239-11\cdot87=-1$, placing the exceptional point in a single congruence class next to zero. A strict large-load bound and a close finite integer contact are distinct. The leading cubic at $w=0$ has coefficient $60011>0$. Explain that 120 is a convenient splitting value with a positive linear coefficient up to that point and positive square tests beyond it. Use a fresh symbol instead of $v$ for $-w$ and distinguish the several shift variables from the mixing probability.
- Consider previewing the seven-player obstruction before the weights. Its strictly positive interior deviations make the need for a third test immediate. The example's explicit six-opponent gap sequence above is short enough to display.
- For the supplementary checker include the paragraph explaining its three cubics and finite range. It will save a reader from reverse-engineering the complementary cases. Reproduction instructions should require Python 3.8 or later for the supplied scripts and Python 3.9 or later for the independent script.

None of these suggestions changes the mathematical verdict. A final manuscript, its rendered PDF and any future formal theorem still require their own checks.
