# Final blind review of the multistate monitoring counterexample

29 December 2026 UTC. Independent agent-assisted review of the revised anonymous manuscript, Python checker and seven Lean source files.

**Verdict.** The mathematical disproof, exposition and formal statement pass. The revision resolves my earlier objections. The three-state quadratic example alone refutes the universal multistate C-type conjecture of Chen, Liew and Shao. The source-level statement of `Monitor.resolution` suffices for that disproof under the deterministic stationary expected-average criterion. I found no remaining mathematical or statement-level gap. Build, axiom, statement-export and independent-kernel checks are separate from this review.

## Comparison with the original claim

I used the [conjecture in §VII.B, p. 16](https://arxiv.org/pdf/2102.06384v2#page=16), [Definition 1 and equation (15), p. 5](https://arxiv.org/pdf/2102.06384v2#page=5) and [equations (16)–(18) and the equilibrium restriction, p. 6](https://arxiv.org/pdf/2102.06384v2#page=6). Under the proposed multistate extension, observing the current state gives its transition row as the next belief. Otherwise the next belief is $bP$. The cost recursion in `MonitorClaim.lean` implements precisely these alternatives and charges only for observation. The quadratic penalty is concave on the probability simplex. The focus is the third row of $P^3$, reached after a report of state 3 and two passive slots.

At prices $43/200$ and $47/200$ the forced actions are respectively passive and active. The separating inequalities rule out a tie at that belief. A single failure of inclusion at positive prices suffices, and a single nonindexable arm suffices for the system. The binary theorem is unaffected.

## Resolution of prior concerns

- **Admissibility.** `Regular` requires local constancy at every valid fixed point of the belief update. At the unique equilibrium the first coordinate is $2423/4916$. The interval of radius $\frac{1}{10}$ about it lies inside $(1/4,3/4)$. Both benchmark rules are active throughout this strip. The finite passive sets are exactly the prescribed earlier ages, six at the lower price and five at the higher price. Their complements include every terminal age.
- **Actual limits.** `Average` imposes eventual upper and lower bounds for every positive tolerance. The reset equalities and observation within four slots give an exact one-step identity for the benchmark. Here `ready π 3` counts the current slot and three successors. The two finite-horizon growth bounds in `converges` give the same limiting gain from every valid initial belief. This supplies an admissible comparator with an actual limit.
- **Wrong policies.** The shifted lower potential allows waits through slot five. A wrong action at the focus excludes precisely the prescribed third-row wait if the policy reaches that age. Shorter waits are still checked. Concavity on the fourth-power hull controls the possible sixth slot. The strict gain separation excludes even a limsup at or below the benchmark, starting from any one valid belief.
- **Quantifiers.** `Best` expresses a necessary condition for optimality. An optimal rule must compete with each regular comparator having a common limiting average. Allowing arbitrary candidate rules satisfying this weaker condition, and arbitrary choices at ties, makes the impossibility stronger. `Forces` provides the comparators and excludes every wrong rule even from one initial belief. Thus `fixed_action` may use the reset belief $A$, and `resolution` contradicts nesting at the focus. A formal existence theorem for optimizers is unnecessary for this implication.
- **Reproduction.** I ran `python3 -B verify.py` and obtained `PASS`. It now checks the stationary balance equations, normalization and both exact rates. It also checks the two third-row distributions, the equilibrium, all four systems, strict gap and tail tests, and the supplementary rounded inequalities. The reported rates $8594676813403/32382351766528$ and $815410087503/3110938181878$ match my independent reconstruction.

I also read the constants and passive lists directly from the revised Lean files into an independent rational calculation. I checked every specified prediction through the fifth power, the six exact reset equalities, the two shifts, all 28 allowed lower comparisons and all six shifted tail tests. The minimum shifted lower residual exceeds $8.59\cdot10^{-6}$ for both prices. The tail minima exceed $0.01376$ and $0.00163$, respectively. Each shifted lower gain exceeds its exact benchmark by more than $10^{-7}$.

## Exposition and scope

The paper now explains the timing shift between equations (2) and (15), gives the disjointness argument needed for the activation rates, cites the gain-index discussion through p. 6 and distinguishes the exact benchmark from the rounded lower comparison. The block argument conditions on the activation decision before its report. The account of transient deviations, recurrent decisions and perturbation remains sound. A graduate reader can follow the proof without the formal code. I have no outstanding substantive readability objection.

The formal scope paragraph accurately distinguishes the quadratic deterministic stationary expected-average result from the paper's additional results on Shannon entropy, randomization, almost-sure limits, recurrence, rates and open sets in larger dimensions. I reviewed the anonymous copy, so I did not audit the final byline or contribution disclosures.

## Reviewed file digests

SHA-256 values for the reviewed inputs follow.

```text
5482efc7fadc9b56c01b19ccc6bf4f7ff6d8a3b5efa817fc301d9a10f87e149e  anonymous.tex
9194a11231bf9b4738c9874762605202a7eb21c1c2857e88e88b406ab4b9c28c  Comparison.lean
02cade314c6264b26bf2f0c091fc4ebf70c2cae3cc5777cf599a79a02d37c6fe  Costs.lean
fadcc885b6b020f2978ff791b82172e071648fe70964c07b7d4257bd7696dcd4  Geometry.lean
4cfb94237589b9dadba78ca04ba56080272eaec4e3005b815ba18deaa791e929  MonitorClaim.lean
54bbd4835256d44c77cf27d4ab22ffe6c5302aa80165e649033517d3c95217e8  Prices.lean
af3250b639fdd09c2aa119519175f4748c8349b39e2befa62dfd746e6fe326a8  Resolution.lean
9ed70abcdf5b1b7dbde0360373e72f4671ff2b24a0f7c399a72769423ec7a33f  Service.lean
581dc07843d37fa42ed9ca5bc9988f799b0aaa67f0671fb454b0bb083562f483  verify.py
```

## Earlier reports and superseded drafts

The earlier reports below apply to previous inputs. The final verdict above covers the corrected files. The formal comparator now uses the exact gain. The checker recomputes both rates. Section 2 explains the slot convention, Section 4 the conditioning and Section 5 the distinct paths. The revised text identifies the proposed extension and gives the full page range for the gain index.

# Blind review of the multistate monitoring counterexample

29 December 2026 UTC. Independent agent-assisted review. I read the anonymized manuscript and the primary sources, reconstructed the calculation, and evaluated the proof before inspecting the supplied Python and Lean files. I had no role in developing the argument.

## Verdict

**The mathematical disproof passes.** Both three-state examples falsify the conjecture of Chen, Liew and Shao in the last paragraph of [§VII.B, p. 16, arXiv:2102.06384v2](https://arxiv.org/pdf/2102.06384v2#page=16). The proposed extension to a relatively open set in every dimension of at least three states also passes. The binary theorem is unaffected. The manuscript is suitable for graduate readers with minor revisions below. The verification paragraph overstates what the supplied script checks. The proposed Lean statement needs a qualification about admissible policies if it is to support an end-to-end claim under all the source's conventions.

## Source and scope

I compared the model with [§II, pp. 3–4](https://arxiv.org/pdf/2102.06384v2#page=3), equations (6), (11)–(18), [Definition 1, p. 5](https://arxiv.org/pdf/2102.06384v2#page=5), the equilibrium-neighborhood condition on [p. 6](https://arxiv.org/pdf/2102.06384v2#page=6), and Definition 6 on p. 16. The conjecture concerns extension of the binary C-type problem to multiple states. The passive sets must be nested for all ordered positive price pairs, with ties passive. A single arm violating inclusion suffices. The two-copy example needs no assertion about dual prices for the constrained system.

The transpose convention is correct. In a slot with belief $b$, a selected arm reports the current state $i$ with probability $b_i$, and the next belief is the corresponding transition row. Otherwise the next belief is $bP$. Thus a reading of 3 followed by two passive decisions reaches $e_3P^3$ at the third decision after the reading. This belief lies on the original countable observation paths. Equation (2) of the source measures uncertainty at the end of a slot. Equations (11) and (15) use the beginning-of-slot belief. The time shift changes the finite sum by a bounded endpoint difference.

The difficulty and alternative index are accurately attributed to [Chen and Liew, arXiv:2212.02752v2, pp. 4–6](https://arxiv.org/pdf/2212.02752v2#page=5). Page 6 names the gain index. I checked the three bibliography entries against Crossref, including authors, titles, volumes, issues and pages. My comparison of the conjecture used the dated arXiv text. I did not independently compare the paywalled IEEE text or assess priority beyond the cited sources.

## Independent arithmetic

I recomputed the powers through five by successive row prediction, using Python rational arithmetic independently of the supplied checker. I obtained determinant $41/2500$, stationary row $(2423,686,1807)/4916$, the stated third rows at powers three and four, and 15 different rows over all five powers. The last fact justifies treating the ages as distinguishable beliefs for the rate calculation.

I used the embedded chain of reports $Q_{ij}=(P^{d_i})_{ij}$. For each permutation $(i,j,k)$ with the chosen root $i$, set

$$
t_i=Q_{ji}Q_{ki}+Q_{ji}Q_{kj}+Q_{jk}Q_{ki},\qquad
w_i=t_i/\sum_j d_j t_j.
$$

I checked $wQ=w$ directly. With $C_i$ denoting the price plus the sum of the $d_i$ uncertainty costs, I used $g=\sum_i w_i C_i$ and solved rows 2 and 3 of $(I-Q)h=C-dg$ with $h_1=0$. Row 1 then follows from stationarity and $w_1>0$. For entropy I scaled each probability to $y\in[3/4,3/2)$ and evaluated $\ln 2=\ln(3/2)-\ln(3/4)$. With $u=(y-1)/(y+1)$ the absolute error after odd powers through 27 is bounded by $2|u|^{29}/(29(1-u^2))$. I propagated rational intervals, including the logarithm division. Quadratic costs were exact.

All 36 nonchosen waits and 12 tail tests exceed $10^{-4}$. I recovered both displayed rates exactly, all rounded solutions and the following minima. The decimals summarize intervals of width below $10^{-16}$.

| Penalty and price | Minimum alternative gap | Minimum tail increment |
|---|---:|---:|
| Shannon $29/50$ | 0.003303174432 | 0.033994920327 |
| Shannon $63/100$ | 0.001613415143 | 0.003938521218 |
| Quadratic $43/200$ | 0.001507420942 | 0.013821412760 |
| Quadratic $47/200$ | 0.000567858729 | 0.001689279641 |

Each minimum in the first numerical column is the cost difference between waits three and four after state 3, with wait four cheaper at the lower price and wait three cheaper at the higher price. The tail minima are also on row 3. The supplied checker subsequently returned `PASS` under `python3 -B verify.py`. Its ten-term logarithm bound and signed interval arithmetic are valid.

## Optimality, recurrence and perturbation

- The wait formula includes the observation slot exactly once. The future bias is averaged with the law of that slot's report. Concavity of the one-step difference on the forward-invariant hull of the rows of $P^4$ controls every longer wait. The first controlled increment is from five to six for a general belief and from four to five at a reset row. Subtracting the common prefix proves the strict Bellman comparisons at every prescribed age.
- The finite minimum is bounded and continuous. Constant gain satisfies the first optimality equation, and the second is exactly the displayed minimum. At equilibrium the strict active gap persists locally, as required on p. 6. Summation of the excess and the bounded martingale-difference argument give both the expected and almost-sure conclusions, even for policies that cease observing.
- A Bellman gap at an isolated transient state alone would be insufficient. The block proof addresses this issue. After slot one each possible report has conditional probability at least $1/100$. Three passive steps put the fourth decision of a block in the tail hull. Otherwise the first activation in the first four slots can report $i$ with the same lower bound conditional on the decision history. Early reactivation then incurs the gap, or the decision at age $r$ incurs it with probability $q$. Conditioning at the first activation uses no future observation. At $i=r=3$ the loss is at least $q\delta/700$ per slot. An isolated nonstationary change need have no such cost.
- Stationary optima therefore agree on every prescribed age. These ages form a finite closed communicating class, and staying passive forever with positive probability would contradict optimality. The disputed belief is recurrent under every such optimum at both prices. No tie convention can repair the reversal.
- The zero-column extension gives a block triangular normalized system with unit diagonal on added biases. Both costs extend continuously at zero, all added tests copy the first row, and a common neighborhood preserves every finite strict test for all four comparisons. Mixing with a positive uniform matrix enters the positive region. The forced-action bound then uses each perturbed matrix's own positive minimum entry. No uniform lower bound as the boundary is approached is needed.

## Readability and corrections

The physical explanation, roadmap, finite horizon reduction and separate treatment of stationary decisions make the paper understandable without the formal proof. The technical lemmas have clear purposes. I found no hidden mathematical step that changes the verdict. I recommend the following edits.

1. **Correct the checker description.** The reviewed `verify.py` prints the belief, solutions and minima. It does not compute the activation rates. Add exact assertions for the two sums of the first row of the inverse matrix, or remove the rate claim from the verification paragraph.
2. Explain the one-slot shift between equations (2) and (15) of the source. Use “the proposed multistate extension of Definition 6” consistently. Extend the citation for the gain index through p. 6.
3. Before the rate calculation, note why the age paths do not merge in this example. If $e_iP^r=e_jP^s$ with $r>s$, invertibility gives $e_iP^{r-s}=e_j$, impossible by positivity. Equal powers force $i=j$. Alternatively take masses on the process recording the last report and elapsed time.
4. To make the conditioning in the block proof transparent, say explicitly that the first activation time is decided before its report. Avoid reading the probability bound as conditional on any later actions. The existing mathematical argument already uses the right order.

## Lean statement comparison

I reviewed the proposed `Monitor.Claim` as a statement. I did not rebuild a finished proof, inspect an export or audit axioms.

The rows, row-vector update, quadratic cost, concavity, focus, sign of the charge and both rational prices match the source extension. The recursion computes expected cumulative cost for a deterministic stationary belief rule. `Cap` encodes an eventual upper bound on the expected average with arbitrary positive tolerance. `Forces` is a useful nonvacuous separation because a single comparator attains the cap from every initial belief, and any stationary rule meeting it even once must choose the stipulated action. This suffices to exclude nested best rules at the two prices. Allowing arbitrary tie choices and using positive prices alone both strengthen the negative result. These assertions do not need an explicit construction of an optimizer or a separate recurrence theorem.

**Scope to resolve before a full formal claim.** The source excludes policies that fail local constancy at equilibrium. `Policy` allows every function from triples to Booleans. In particular the comparator in `Forces` bears no local-constancy condition. Failure of nesting when compared with all rules does not by itself imply failure when the comparator class is restricted. A sufficient addition is to require each achieving comparator to act constantly on a neighborhood of the equilibrium, keeping the exclusion over all policies. A strict active comparison there and continuity of the finite minimum would suffice for the proposed selector. This point is proved in the manuscript. The written proof also handles expected limits and almost-sure limits, while the current formal statement uses expected limsup. If exact limits are required of competitors, certify convergence for an admissible comparator or give a checked reason it follows. The manuscript supplies this via its zero-excess selector.

One quadratic example suffices for the universal C-type conjecture. The proposed statement does not check Shannon entropy, randomized policies, almost-sure optimality, recurrence, the numerical rates or the higher-dimensional perturbation. List those additional results separately as paper proofs unless later checked.

Reviewed input SHA-256 digests

- `anonymous.tex` — `34f1609e5d85ceab69ba8fd2c007aa93d4bb9db06cdd79ca5c5a53d7321f6552`
- `MonitorClaim.lean` — `d6267fdcdceb668e7fd681f7fd1626cc8724afe8ddf3fb4978526206899ca5f5`
- `verify.py` — `e990f8807eb2264d07801334540f8edfe776e89c841b67f6a5cc6a6fc6bed1b8`

# Follow-up blind review of the quadratic certificate

29 December 2026 UTC. Independent agent-assisted review of `supplement.tex` and the supplied Lean sources through `Resolution.lean`. I checked the mathematical content of the sources without building them or checking their exports.

**Verdict.** The second certificate is correct. Deterministic stationary policies suffice to exclude nested optimal stationary action sets in [Chen, Liew and Shao, Definition 1, p. 5](https://arxiv.org/pdf/2102.06384v2#page=5). One quadratic counterexample disproves the proposed universal C-type extension. The two short arguments below justify local constancy and convergence of the rounded comparator. Include the convergence argument in the supplement if it is intended to stand alone for the limit criterion. The current formal statement still requires an explicit connection to those two properties.

## Checks on the supplement and Lean sources

I independently computed both exact gains and biases, applied the specified rounding and shifts, and obtained the constants in `Prices.lean`. For the two prices in increasing order, the largest selected upper residuals were $-9.44\cdot10^{-10}$ and $-1.036\cdot10^{-9}$. The minimum allowed lower residual exceeded $8.59\cdot10^{-6}$ at both prices. The three shifted tail tests had minimum greater than $0.01376$ and $0.00163$, respectively. The inequality for the third row is safe even with the additional bias on the right. The $10^{-6}$ contribution from the third coordinate exceeds the extra gain and rounding losses after allowing $10^{-4}$ from the strict unselected gap.

The two `CDown` lemmas correctly exclude a wait of four at the lower price and a wait of three at the higher price. They still allow earlier activation. In the lower recursion the capped choice is forced at slot five, so a sixth slot requires just the stated tail inequality. The induction in `Costs.lean` is an expected cumulative cost comparison. The argument of `Resolution.lean` uses only a comparator at the initial belief $A$, which suffices since every optimal rule under consideration must compete there. The `#print axioms` command alone does not certify a build.

## Two short arguments for the rounded comparator

1. At equilibrium $s=(2423,686,1807)/4916$, the quadratic cost is $7280141/12083528>0.6$. Therefore $U(sP)-(\lambda+s\bar h)=\min_{1\le k\le5}k(H(s)-\bar g)>0$. Both sides of the choice comparison are continuous. The comparator is active in a relative neighborhood of $s$, as required on [p. 6](https://arxiv.org/pdf/2102.06384v2#page=6). Its convention on ties elsewhere is harmless for a competitor.

2. All increments of $\bar F$ from beliefs in the fourth-power hull are strictly positive by the perturbed tail estimate. Thus an initial observation occurs within five slots. At each reset $e_iP$ every competing wait from one through five loses to $d_i$ by more than $10^{-4}-2\cdot10^{-10}-4(1.05\cdot10^{-9})>0$ after rounding. Longer waits cannot improve this by the tail estimate. At age $r\le d_i$ subtract the common prefix. The unique best remaining wait is $d_i-r+1$, which is available in the comparator's minimum. Thus after the first observation the rounded rule follows exactly the prescribed age paths. On these paths the **exact** gain and bias give a one-step equality, since the exact wait equations hold. Its sum telescopes to $Tg+O(1)$ in expectation, uniformly in the initial belief, including the at most five initial slots. The expected average converges to $g<\bar g$. The bounded martingale argument in the main proof gives the same limit almost surely. The wrong-policy lower bound likewise holds almost surely by applying that argument to the bounded potential $W$.

These arguments supply more than a limsup comparison. The rounded potential alone is a one-sided estimate, so it would be incorrect to infer convergence merely by summing that inequality.

## Suggested formal strengthening

Add an admissibility predicate requiring every fixed valid belief to have a positive-radius coordinate neighborhood where the policy is constant. Add `Average p f b g` by requiring both $n(g-\varepsilon)\le\mathrm{cost}(p,f,n,b)$ and $\mathrm{cost}(p,f,n,b)\le n(g+\varepsilon)$ eventually for every $\varepsilon>0$. In `Forces` require an admissible comparator with this common average from every valid belief, and retain the existing implication for any rule satisfying `Cap` at that gain. In `Best`, it suffices to demand that the candidate satisfy `Cap` at the gain of every admissible comparator with a common limiting average. This weakens the demand on candidates and makes the impossibility apply to the restricted class as well. Quantifying over all wrong rules in the lower estimate is safe.

One short implementation avoids proving continuity or a general finite-chain convergence theorem. Use a comparator passive exactly on $A,A_2,A_3,C,C_2$ and also $C_3$ at the lower price. Activate elsewhere. All passive points have first coordinate outside $(0.4,0.6)$, which contains the equilibrium's first coordinate. The fixed-point equations and normalization give the equilibrium by linear arithmetic. This comparator has the prescribed waits and acts locally constantly at equilibrium.

Use the exact gain $g$ and $h=(0,h_2,h_3)$ below. I obtained these independently from the embedded report chain.

| Price | $g$ | $h_2$ | $h_3$ |
|---|---|---|---|
| $43/200$ | $3760178552468963637650719/10362352565288960000000000$ | $17815592919437580286123/414494102611558400000000$ | $-104489397836850494935707/414494102611558400000000$ |
| $47/200$ | $183244750633908262370169/497750109100480000000000$ | $1167924841402643218253/19910004364019200000000$ | $-4891275947505229913053/19910004364019200000000$ |

Define the comparison potential at a passive point $e_iP^r$ by $h_i+(r-1)g-\sum_{j=1}^{r-1}H(e_iP^j)$. At all other beliefs use `stop p g h b`. Finite rational tests give the reset values $h_i$ and the passive step equalities. At any other belief the active equality follows by definition. The potential is bounded by the finite list and the existing bounds on `stop`. Now use both `upper_growth` and `lower_growth` with that same potential, policy, gain and bias. This proves `Average`. Keep the shifted lower certificates against wrong policies unchanged, since their gains strictly exceed the exact gains. Thus the formal comparator can be simpler than the rounded selector used in the supplement.

Reviewed supplement SHA-256 is `f48b9695d091aea0060fca52768ab63f22d2ead96070fc50cba3a69bbe33d26b`. The reviewed `MonitorClaim.lean` is unchanged from the first report. The `Prices.lean` and `Resolution.lean` digests are `cc220375921d8d68e2e8537490816ffcc5ac1f174a2c623596b6529036fe7475` and `cc6f73ef9e1426aa6160e65951f39265a97bf064014c3fb3a8ec51269a402948`.
