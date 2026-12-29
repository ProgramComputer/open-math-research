# Blind mathematical and readability review of the one-query secretary algorithm

29 December 2026. Independent agent-assisted review. I received the primary source, the anonymous manuscript, a lightly revised anonymous copy and an arithmetic checker. I had no role in developing the argument. I did not consult the research history, other reviews or formal proof.

**Judgment.** The construction disproves the exact conjecture. I found no gap in the mathematical proof. The proposed algorithm guarantees $9197/25000>1/e$ for every positive population size, every injective positive weight assignment and every preliminary order. The improvement already holds with the oracle call placed immediately after sampling. The proof leaves the exact optimum undetermined. I recommend one local qualification in the introductory explanation and two small implementation clarifications below.

## Original claim and scope

I compared the argument with José A. Soto and Felipe Valdevenito, [*Secretary Problems with Interactive Ordinal Queries*, arXiv:2609.19016v1, 20 July 2026](https://arxiv.org/abs/2609.19016v1), [DOI](https://doi.org/10.48550/arXiv.2609.19016). The [second paragraph of §2.5.2, printed p. 12](https://arxiv.org/pdf/2609.19016v1#page=12) conjectures that the optimal competitive ratio in SBOffAO1 equals $1/e$. The restriction introduced later on that page is a separate hypothesis for Theorem 2.6.

- [Pages 5–6](https://arxiv.org/pdf/2609.19016v1#page=5) specify ordinal decisions, the maximum-selection objective and the uniform constant over sizes and instances. The algorithm uses candidates' arrival positions, comparisons of revealed weights, private random choices and one count. The rank labels in the proof only index a fixed instance. Every injective weight assignment gives such an indexing.
- [Section 2.1, p. 6](https://arxiv.org/pdf/2609.19016v1#page=6) allows a distribution of sample sizes for each $n$. The adversary may know that law but fixes the order before the realized size and sample. A binomial size followed by a uniform subset assigns each particular subset $S$ probability $p^{|S|}q^{n-|S|}$. Independence of the rank indicators follows after averaging over size. The argument never assumes independence conditional on a fixed size.
- [Section 2.2 and Definition 2.1, pp. 6–7](https://arxiv.org/pdf/2609.19016v1#page=7) allow at most one call in this model. Its response immediately after the sample is the number above the sample maximum. All observed low arrivals are available under the conjecture. The rule can keep a Boolean flag while rejecting low arrivals, then draw the slot when the first high arrival is still available. The comparison against a missing second sample weight is automatic by positivity. At eight, the algorithm needs only the high-arrival count and the best weight seen so far. Redirecting a nonrecord rejects it irrevocably. No later call or recall is involved.
- [Algorithm 2 and Theorem 2.3, p. 8](https://arxiv.org/pdf/2609.19016v1#page=8), [Theorem 2.6, p. 12](https://arxiv.org/pdf/2609.19016v1#page=12), [Theorem 2.8, p. 15](https://arxiv.org/pdf/2609.19016v1#page=15) and the [remark on p. 17](https://arxiv.org/pdf/2609.19016v1#page=17) have the roles the revision attributes to them. Theorem 2.8 actually gives a strict upper bound below $0.3787$ for immediate calls. The improvement here respects it. The p. 17 example concerns information leakage under a particular distribution. The new guarantee holds pointwise in the preliminary order. The lower bound does not rely on any of the cited upper-bound proofs.

## Reconstruction and attempts to break the argument

Fix $n\ge9$ and the preliminary order. Conditional on $r=k<n$, the first $k$ ranks are missed and rank $k+1$ is sampled. Their unsampled high subsequence is determined by the fixed order. In particular, the indicators based on the relative order of the best eight have the same values in both calculations. This is the essential use of the offline adversary.

1. **False positives at six.** Conditional on $r=6$, the indicators for ranks eight and nine retain their independent original laws. Sampling rank eight closes the signal interval. If rank eight precedes every top-six candidate, missing it forces the signal, including for a singleton sample. Otherwise, missing eight while sampling nine makes eight the only possible witness, and it comes too late. Even putting every worse candidate first cannot increase the signal probability $z$ past $q^2$ in this latter case. Thus the exact six-slot gain in ticket units is $-2+(12-19z)L+19zI$. Both variable terms are nonnegative. When the best is first among eight, it is first among six and eight cannot precede it. This earns at least $12-19q^2=12p$ from the first term. When the best is last among eight and rank eight precedes all six, the second term gives $19q=12$.
2. **Recovering losses at eight.** The direct deviations from the uniform ticket count of $72$ are $-15$, $13$ at each middle slot, and $-63$. A nonrecord can never be the maximum. If the best is last and eight fails to precede every top-six candidate, eight is strictly between a better candidate and the best. It must be a middle-slot nonrecord, so its $85$ tickets become wins. This conclusion allows rank seven anywhere. Additional retries can only increase the probability.
3. **Pairing.** The two conditioning events have probabilities $pq^6$ and $pq^8$. In the proposed scaling the constant is $-38+39=1$, the first-position coefficient is $228p-84=0$, the last-position coefficient is $228-228=0$ and the retry coefficient is $255-228=27$. Hence $4332(\Delta_6+q^2\Delta_8)\ge1+27D$. A sample-dependent order would invalidate this step. The rule never uses any of these indicators as input. I also recovered both normalized rows from the shifts in the design paragraph using $\lambda=1/12$. The constant term is positive exactly when $kp>2$ for positive $\lambda,q$.
4. **Every size.** For an empty sample, $r=n$ and the default success probability is $1/n$. A sampled maximum gives zero. The default success at $n=1$ is $q$. Subtraction gives $b_n-b_{n+1}=q^{n+1}/(n(n+1))$. In particular, $b_8=31278450444/84917815205>9197/25000$. For $9\le n<23$ use $b_n\ge b_{23}$, then drop the empty-sample term. For $n\ge23$ truncate directly. I recomputed the 22-term bound and the added gain with rational arithmetic. Their sum exceeds the target by more than $3/10^6$. The final comparison is especially close, but exact.

$$
\frac{9197}{25000}\sum_{j=0}^{8}\frac1{j!}-1
=\frac{397}{1008000000}>0.
$$

The positive remaining terms in the exponential series suffice. No decimal approximation enters the proof.

## Reproducible independent check

Running `python3 -B verify.py` with Python 3.13.5 succeeded for all $40320$ top-eight orders and returned minimum paired gain $1/4332$. I checked that the code minimizes over the admissible signal values in the branch where both lower ranks are missed, and that it accounts for every retry. Its minimization is a lower bound for any fixed continuation of the order.

I independently enumerated all $9!=362880$ orders at the smallest size that uses both changes. This check processes actual sample sets and arrivals. For $r=6$, the four possible sets have conditional weights $144,84,84,49$ out of $361$. For $r=8$, the only sample is rank nine. With $w_6$ the weighted six-slot ticket sum and $w_8$ the eight-slot winning tickets, the integer returned below equals $82308(\Delta_6+q^2\Delta_8)$. The minimum was $19$ on $267969$ orders. For example, $(2,1,3,4,5,6,7,8,9)$ attains it. This shows the paired bound is sharp. It does not establish optimality among algorithms.

```python
from collections import Counter
from itertools import permutations

def paired(order):
    w6 = 0
    for S, weight in [((7,),144), ((7,8),84), ((7,9),84), ((7,8,9),49)]:
        highs = 0
        signal = 0
        for x in order:
            if x in S:
                continue
            if x > 7:
                if not highs and (len(S)==1 or x < S[1]):
                    signal = 1
            else:
                if x == 1:
                    w6 += weight * (48-19*signal,36,36,36,36,36+19*signal)[highs]
                    break
                highs += 1
    record = 9
    retries = 0
    pos = 0
    for x in order:
        if x == 9:
            continue
        t = (57,85,85,85,85,85,85,9)[pos]
        if x == 1:
            w8 = t + (retries if pos==7 else 0)
            return w6 - 361*38 + 57*(w8-72)
        if x > record:
            retries += t
        record = min(record,x)
        pos += 1

D = Counter(map(paired, permutations(range(1,10))))
print(sum(D.values()), min(D), D[min(D)])
```

## Readability and publication notes

The opening question explains why the observation of a losing candidate matters. The example separates a visible low arrival from the retry at eight. The distinction between observable $Y$ and the latent order indicators is sound. The three named lemmas organize the proof well. The design paragraph explains the choice of six and eight, the redistribution of mass and the positive remaining constant. The elementary computations are short enough to reconstruct. I found no need for a notation table or further machinery.

- In §2, insert the assumption $n\ge9$ before the explanatory sentence that $r=6$ implies rank seven is sampled. When $n=6$ and the sample is empty, $r=6$ and there is no seventh rank. The actual algorithm and proof already use the default rule there. This is a local wording issue.
- In §3, explicitly omit the unnecessary query when $s=n$ and set $r=0$. Definition 2.1 includes the terminal count, while the timing prose refers to the gap before another arrival. Omitting the call satisfies both readings. Also state that each slot draw uses fresh private randomness. These conventions preserve the probabilities.
- I inspected all five rendered pages of both copies. Equations, subscripts, references and page numbers were legible. The revision keeps the six-slot row and its denominator together on p. 3, gives the unconditional eighth-slot instruction and supplies accurate printed-page citations. I prefer that version.

**Verification scope.** The reviewed material makes no Lean or Rocq claim. The Python checks support the arithmetic and finite order analysis. An end-to-end formalization would also have to justify the sample law, the online information constraints, the low-arrival signal, the retry rule, and the probability bound for every size and order. I did not inspect any formal files or assess novelty beyond the cited source.

For identification, the SHA-256 digests of the two anonymous TeX inputs were `09250cf0f78012e1d27b1466eb88fe1ab93e3c9c78bbbfe0a93fa8f2e6212cf0` and `b5882982677bbf0767a721471e5a32db9f28a3ea5d597a8e5bd28868cf4095f3`. The checker's digest was `dd831b0166cd001f2d713998f1d2d3301fb69d6efda71e1222ff3a45c8d1099d`.

## Addendum on formal scope, 29 December 2026

After recording the mathematical judgment above, I received nine Lean sources separately. I reviewed the text of those modules against the algorithm and the original model. This addendum concerns the $9197/25000$ guarantee. No other bounds are part of this review.

**Source-level verdict.** `Query.resolution` in `Resolution.lean` has type `Query.Claim`. Unfolding `Claim` and `guarantee` gives the strict comparison with $1/\exp(1)$ and a single sampling probability and normalized rule whose success is at least $9197/25000$ for every positive size and injective order key. The existential witnesses are $7/19$ and `policy`. This is sufficient to refute the proposed optimum. I find full mathematical coverage of that counterexample in the direct, rank-based definition of this subclass of strategies. The claim concerns an explicit algorithm and its probability of success. No general optimality theorem is needed.

### Comparison of the formal definitions with the source

- **Adversary and ranks.** `QueryClaim.lean` uses rank and slot indices starting at zero. Rank zero is the unique maximum. On the first $n$ ranks, an injective natural-valued key determines a strict order. Conversely, any preliminary permutation is represented by assigning each rank its position and using the identity outside that range. The entries beyond $n$ have no effect. The key is fixed outside the expectation in `chance`. It may depend on the algorithm and $n$. The rule receives neither the key nor the true ranks as inputs.
- **Sampling and query.** `draw` is a finite expectation, branching independently at each inclusion decision. `Sampling.lean` proves normalization and the mass $p^s(1-p)^{n-s}$ of each particular subset of size $s$. This specification gives equal mass conditional on size, exactly the sampling freedom on p. 6. `scan` counts the initial string of misses in rank order, which is the oracle count after sampling. The remaining mask after the first hit is used internally to evaluate the observation. An all-miss mask returns count $n$. A sampled maximum returns zero, giving the empty sum in `score`. Both endpoint counts may be set without calling the oracle when the sample is empty or full.
- **Observations.** The potentially delicate point is that `signal` is defined from the entire world. Its predicate asks whether some zero-based rank $r+1+i<n$ precedes all $r$ high ranks, with every suffix bit through $i$ false. In a world with $0<r<n$, rank $r$ is the best sample. The bit test means that the witness is unsampled and lies strictly above the next sample, or above the zero threshold when there is no next sample. The order test puts the witness before the first high arrival. Thus this predicate is exactly the observable Boolean on the rejected prefix. With an empty sample the index bound precludes a witness. At $r=0$ the bit has no influence. The function `Rule.weight` receives only $n,r,Y$ and the slot index whose probability is requested. `Rule.retry` receives only $n,r$.
- **Stopping and payoff.** `slot` counts earlier highs, so the unique occupants of the $r$ slots appear in that order. `beaten` asks whether a strictly better high was already seen at the drawn slot. All other observations are below the high threshold. This is exactly the nonrecord test at that time. The direct and retry alternatives in `wins` describe the success event. In particular, rank zero being last is a payoff condition, never an input to the retry decision. The extra test $j+1<r$ prevents a retry after the final slot. `score` totals the masses of successful slots once each. These definitions model sampling a ticket from its stated conditional distribution and making one irrevocable selection.
- **Proof chain.** `Policy.lean` checks the slot distributions, the size exceptions and the order facts. `Query.expand` in `Drawing.lean` splits at the first sampled rank and retains the independent law of the suffix, including a separate all-miss term. `Six.lean` bounds the six-slot expectation by the three cases of `lowSix`. `Eight.lean` proves the key retry contribution of $9+85$ tickets in two distinct slots and combines the bounds for the same order. `Baseline.lean` and `Guarantee.lean` cover the other counts, the empty sample, small sizes and the truncation through $22$. The $r=0$ baseline summand uses Lean's $1/0=0$, agreeing with the empty winning sum. `Resolution.lean` uses the exponential series bound through degree eight and assembles the existential witnesses.

### Limits of this assessment

The interface uses direct definitions of observable events and success in the ordinal model. There is no separate Lean equivalence theorem to an executable stream simulator, a general game over all stopping rules, a labeled-weight representation, or a separate binomial-size sampler. Those extra objects are unnecessary for this witness. The sampling law, signals, retry event and quantified expectation themselves are present in the formal statement or its definitions. I found no hidden access to future information and no additional mathematical hypothesis. The correspondence just explained should be documented with the formal statement so readers can audit the choice of definitions.

I saw no local axiom declaration, `sorry`, `admit` or `native_decide`. The supplied `#print axioms resolution` is a request to print an axiom report. I did not run a build, inspect an actual axiom report, compare an export or replay a kernel. This source review supplies no independent evidence about those execution checks. The reviewed SHA-256 digests of `QueryClaim.lean` and `Resolution.lean` were `f0511d623048176eb89e01ea0ec1ebc87f86e7e82f74fc74fa2ac6a6f5b16dfe` and `930fb50466f05816c2b9ba04cd34c5e0cd05201647e9890da82374221a01d8e4`.

## Coordinator response

The final version in §2 assumes $n\ge9$ before explaining the six-slot case. Section 3 skips the query when the sample is empty or full and specifies fresh randomness for every slot draw. We used the revised layout and page citations.
