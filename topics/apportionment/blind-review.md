# Blind review of threshold and house monotonicity

Independent agent-assisted review, 29 December 2026 UTC. I read the anonymous manuscript before examining the verification files. I checked the source definitions, reconstructed the example and its inequalities, and then compared the checker and the five Lean sources with that reconstruction.

## Verdict

**Pass for mathematical correctness and readability.** I found no substantive gap or required change to the proof. The example rules out a general randomized rule with ex-post quota, ex-ante proportionality, threshold monotonicity and ex-post house monotonicity. Six parties with positive integer votes suffice. The Lean specification faithfully expresses this impossibility on those inputs.

The qualification about proportionality and quota is essential to the scope of the answer. [Aziz, Mackenzie and Suzuki, arXiv:2609.27956v1, §6, p. 18](https://arxiv.org/pdf/2609.27956v1#page=18) ask about the two monotonicities without repeating these assumptions in their last sentence. In isolation the answer is yes. A rule awarding every seat to a fixed party has both properties. In the proportional setting explained below the answer is no. The manuscript explicitly distinguishes the readings. Preserve that distinction in descriptions of the result.

## Definitions and quantifiers

- [§3.1, pp. 4–5](https://arxiv.org/pdf/2609.27956v1#page=4) allows nonnegative real votes of positive total and integer allocations summing to the house size. It defines quota and ex-ante proportionality separately. The opening of §6 treats them together with threshold monotonicity. [§2, pp. 3–4](https://arxiv.org/pdf/2609.27956v1#page=3) explicitly describes adding **ex-post** house monotonicity to those two fairness conditions. These passages support the manuscript's interpretation.
- [Definitions 3.3–3.4, p. 7](https://arxiv.org/pdf/2609.27956v1#page=7) compare probabilities of reaching each integer seat threshold at a fixed house size. Quotas may remain equal inside and outside the coalition. This agrees with [Correa et al., Definition 4.1, printed p. 18](https://arxiv.org/pdf/2405.03687v1#page=19). The example needs neither the pairwise strengthening nor a common random draw across vote profiles.
- [Gölz, Peters and Procaccia, §2, pp. 7–8](https://arxiv.org/pdf/2202.11061v2#page=8) require every supported deterministic solution to preserve every party's seats when the house gains one seat. Evaluating one draw at both sizes supplies the required joint law with both marginals. The proof uses only this consequence. [Cembrano et al., §5, Theorem 4, printed p. 22](https://arxiv.org/pdf/2410.23869v1#page=23) describe lotteries over seat sequences up to total population. Every house used here falls in that range. A condition only on individual expected seats as the house grows would give no such joint law.
- A rule on the full domain would restrict to the six-party integer inputs. Conversely, for any fixed larger number of parties in the nonnegative domain, padding with zeros forces the added parties to have zero seats by quota. Deleting them preserves the couplings and all four comparisons. This says nothing about minimality or larger fixed numbers of parties with all votes strictly positive.

## Independent reconstruction

Write $D=1134$, $H=567$ and $v=(567,495,63,7,1,1)$. At $H$ each quota is half the vote count. Subtracting $(283,247,31,3,0,0)$ from the allocation gives six bits $U_i$ with three ones and individual means $1/2$.

For a set $S$ write $Q$ for the sum of its quotas at $H$. If $Q$ is integral and the lower quotas at $h$ sum to $f=Q-(H-h)$, then

$$
D\Pr[X_H(S)>Q]\le D\Pr[X_h(S)>f]\le h\sum_{i\in S}w_i-Df .
$$

For the first inequality, at each adjacent step the complement loses no seats and the whole house gains one. The event at the larger size implies the event with threshold reduced by one at the smaller size under that coupling. Iterate the inequalities between marginal probabilities. For the second, the indicator is bounded by the nonnegative integer $X_h(S)-f$. Its expectation gives the stated expression by proportionality.

I recomputed the following values directly from the vote fractions. Here $[j]$ denotes the first $j$ parties and $w^{ar}$ moves one vote from $a$ to $r$, where $r$ is 5 or 6.

| Profile | $S$ | $h$ | $Q$ | Lower quotas at $h$ | Upper bound scaled by $D$ |
| --- | --- | ---: | ---: | --- | ---: |
| $v$ | $[2]$ | 566 | 531 | 283, 247 | 72 |
| $v$ | $[4]$ | 504 | 566 | 252, 220, 28, 3 | 126 |
| $w^{1r}$ | $[3]$ | 559 | 562 | 279, 244, 31 | 80 |
| $w^{2r}$ | $[3]$ | 558 | 562 | 279, 243, 31 | 90 |

The first pair has expected bit sum one. Its probabilities of zero and two coincide, so the first row bounds the probability of zero. The last pair has bit sum zero precisely when the first four hold all 567 seats. The second row bounds that probability.

With donor $a$, let $i=3-a$ and take $T=\lbrace i,3,r\rbrace$. At $v$ the three upper quotas sum to 281 for $a=1$ or 317 for $a=2$. Reaching that sum requires all three bits to be one. The transfer increases the recipient's quota by half a seat, decreases the outside donor's by half a seat and preserves all others. Thus the base event is at most as probable as reaching the same threshold after transfer. There the recipient has one seat and the donor has its old lower quota. Reaching the threshold forces the first three to hold 563 seats. The last two rows apply.

If $U_3=1$, either one outer pair has no ones or one of the four triples has three ones. All six events in this union are evaluated at $v$. No independence is needed. The resulting inequality $567\le 72+126+2(80)+2(90)=538$ fails by 29.

I independently enumerated allocations using exact rational quotas in Python. For each profile and size I took the Cartesian product of the distinct floors and ceilings, then kept vectors summing to the house size. There are 20 base allocations and six for each transferred profile at $H$. I checked the threshold implications, the cover of the event $U_3=1$ and the floor sums. For each row and recipient I also tested the shifted event inequality on every coordinatewise ordered pair of consecutive allocations from $h$ through $H$. Counting once per bound gives 98 steps and 3,355 ordered pairs, including the shared base step twice. All checks passed. I then ran the supplied `python3 -B check.py`, which reproduced the same six bounds and contradiction.

## Lean comparison

`Apportion.resolution` states `Apportion.Claim`. The negated existence quantifier ranges over arbitrary input-dependent lotteries. `Positive` and the house-size guard impose exactly the stated input restrictions. The finite supports lose no generality since each seat coordinate lies between zero and the house size, also for each marginal of a coupling. Real weights permit irrational probabilities. Values off the support do not enter sums.

`Quota` fixes the total and clears the denominator in the strict distance bound of one seat. For integer allocations this admits precisely floor and ceiling, including the unique choice at an integral quota. `Valid` also fixes each coordinate expectation. `Coupled` specifies each marginal through all real test functions, which include point indicators. It enforces the total increment and coordinatewise inequalities on each supported pair. `Favors` compares shares by cross multiplication, equivalent to comparing quotas at the same positive house size. `tail` uses the correct inclusive threshold.

`House.lean` derives the iterated marginal bound and the expectation estimate. `Instances.lean` supplies the five profiles and integer implications with zero-based party indices. `Comparison.lean` uses a useful rearrangement of the first-pair argument. If $e$ and $d$ indicate two and zero ones in that pair, then $X_H([3])-562-e=U_3-d$. Thus `cover` is precisely the pointwise covering inequality after moving the deficit to the left. I checked this identity and inequality on all 20 allocations. The scaled expectation of the first three is $567\cdot1125=637875$, leaving $637875-562\cdot1134=567$ to bound. `Resolution.lean` combines the six estimates with this expectation.

The supplied proof goes from the lottery axioms to the contradiction. The finite list of sufficient tests and the zero-padding extension are written consequences, as the manuscript states. This review compared source code with the mathematics. It did not rebuild Lean, check an exported proof in a second kernel or audit the actual axiom output.

## Readability

A strong graduate reader can follow the proof without the verification files. The opening explains why the two comparisons interact. The roadmap makes the four triples predictable. The worked size-504 calculation explains why stepping back many seats can still produce a small bound. The table keeps the other floor calculations short and checkable. The separate lemmas, common denominator and explicit return to the base law avoid hidden assumptions about independence or coupling. I found no unnecessary technical machinery.

Two optional clarifications would help. Cite §2, pp. 3–4 of the primary source beside the interpretation of house monotonicity. Define the joint quota explicitly as $Q=\sum_{i\in S}q_i(w,H)$ before the first lemma so readers immediately distinguish it from the sum of individual lower quotas.

## Coordinator response

Both suggestions were adopted. Section 1 now identifies the primary discussion of house monotonicity, and Lemma 2 defines the joint quota by an explicit sum. Links for the three journal DOIs lead to their Crossref records because the publisher blocked the automated check. The titles, authors, volume, issue and page ranges matched.

The checked Lean files close the unnamed sections explicitly and use the pinned release's current real-number import. In the comparison proof the tactic script now splits the threshold indicators and evaluates the total votes and first three votes before applying linear arithmetic. The specification and theorem statements are unchanged. The [verification record](verification.md) reports the separate kernel checks.
