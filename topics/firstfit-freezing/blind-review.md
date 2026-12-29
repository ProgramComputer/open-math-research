# Final review of the FirstFit reassignment bound

29 December 2026 (UTC). Agent-assisted follow-up by the original blind reviewer. I rechecked the revised anonymous manuscript and read all six Lean source files. The initial review records the primary-source comparison, mathematical argument and independent finite tests.

**Verdict.** The proof settles the stated FirstFit upper-bound question. The revised manuscript resolves my objections. The completed Lean source proves the explicit finite bound for the original bipartite matching over time problem. General deletions of old offers and adversarial replacements of the schedule remain additional results of the written proof. I found no outstanding mathematical, readability or formal-scope objection.

## Original claim and revisions

Abels, Anapolska and Büsing raise the extension of the $O(n\log^2 n)$ reassignment bound to FirstFit in [Acta Informatica 63, article 27 (2026)](https://doi.org/10.1007/s00236-026-00543-0), §5 after Corollary 17. The [dated preprint](https://arxiv.org/pdf/2402.18469v5#page=15) gives the model on pp. 3–5 and 14, the interval question on p. 9 and the general question on pp. 15–16 after Corollary 23. The argument covers arbitrary finite sets of future slots, and therefore intervals. It handles the earliest-terminal tie rule by allowing every shortest path.

The revision explicitly chooses a maximizing set before explaining expansion. It removes the ambiguous suggestion about beating the deterministic lower bound by changing tie rules and retains the separate question of an $O(n\log n)$ upper bound. The verification paragraph now distinguishes the five-slot illustration from the exhaustive four-slot checks. The test script matches the digest from the initial review, so I did not rerun those tests. The example, motivation for the scale parameter, proof of reachability and dyadic counting remain clear to a graduate reader.

## Comparison with the Lean proof

1. `BookingClaim.lean` defines a run on original finite offers. Give requests distinct natural-number labels and use the current arrival time as the clock before each transition. Use the next arrival time as the clock after it, repeating the last time at the end. Equal times are allowed. A path uses distinct future slots, follows previous owners and flips the assignments. Because a repeated owner would require its previous slot twice, the path moves each such job once. A free endpoint completes an augmentation. The two step branches implement rejection when there is no augmentation and acceptance along any shortest augmentation. Each source schedule is feasible by definition. Reusing a rejected label is permitted by the formal freshness condition, which only enlarges the class of runs. The cost counts actual changes of old assignments.
2. `Paths.lean` bounds those changes by the number of old jobs on the path. Each changed job has both slots strictly after the old clock. Consequently a frozen job retains its singleton and even a newly frozen appointment keeps a slot that was available earlier. `Surplus.lean` proves attainment, capacity, expansion, monotonicity and the charge. Natural subtraction in the score is harmless because the empty set attains zero when the maximum is zero.
3. `Reach.lean` constructs legal simple paths. A slot reached within the threshold must be occupied if no short augmentation exists. Its owner lies outside the maximizing set. Each new slot lies outside the preceding layer, which contains all slots of the prefix path, so the extension is fresh. The integer estimate $(k+d)|S|\le k|T|$ after $d$ steps yields a doubling for $d=k>0$. After $L$ doublings, occupancy would require at least $2^L$ old jobs. The acceptance step has strictly fewer, forcing confinement of the whole new offer.
4. `Budget.lean` derives the shrinking property and charges from actual steps. A cost above $kL$ implies every augmentation has more than $kL$ old jobs by shortestness and the path cost bound. The proof uses $k$ of the available $k+1$ increase. At level $j$, the increase of the reserve covers the smaller of the actual cost and $2^jL$. The base level uses population growth for positive costs. Each further level uses monotonicity or the charge at $k=2^j$. When $L=0$ there is at most one accepted job and no moves are possible.
5. `Resolution.lean` sums the reserve increases by induction on the run. At level $L$ the truncation discards no moves. Capacity bounds the final reserve by $mL(L+1)$ for final accepted population $m$. Thus `Booking.resolution` proves the unchanged `Booking.Claim` for every natural $L$ satisfying $m\le 2^L$. Each arrival adds at most one job, so for $n\ge1$ arrivals take $L=\lceil\log_2 n\rceil$ to obtain the requested order. This is an explicit universal finite estimate. The Lean statement does not need an asymptotic notation library.

This was a review of source and mathematical scope. The build, axiom audit, independent kernel replay and exported-statement comparison are separate checks. I found no new axiom declarations or proof placeholders in the supplied modules.

## SHA-256 digests of reviewed inputs

```text
b5de22d88332c067a2598c9412ffb346c71e1d69c5caaa610b1e082b1b824e34  anonymous.tex
2312f807eafaf27ab2e4931e01f570d3c5d2e34eaca4448f6098425a42a2bee9  BookingClaim.lean
e467071e8937bbccc708b3498188f0fbddb70309842400150ffdac5a68b2334c  Paths.lean
e1ad459a5ca2380fd49bf4d9ba70f2e3378dede250cac842da98995ca7c10c07  Surplus.lean
d3147a40655d0ec4a27a565ee12b0b81135b0da1dc942b1a087355f115ff00aa  Reach.lean
aa0cda0453d077ea2a2a27f724fe60256e45e81e2cbcaeea60fc571fa367bfe5  Budget.lean
f7f2b62569afa0285fd3ed4013687662c89469d556f167934145344aa89710a6  Resolution.lean
94e642fb35400b21193083a2d0a20c11e1d8b130b9148db4c88692fda540798b  verify.py
```

## Superseded draft and responses

The original report below predates the completed Lean proof. In response, we removed the sentence about unrestricted tie rules and introduced the maximizing set before discussing expansion. The updated verification paragraph distinguishes the five-slot illustration and the four-slot enumeration. The final report above applies to the corrected manuscript.

# Independent blind review of the FirstFit reassignment bound

29 December 2026 (UTC). Agent-assisted mathematical and readability review, with a separate inspection of the verification materials. I received an anonymous manuscript without the author's identity, earlier reports or team assessments. I read the paper and checked the mathematics against the primary sources before opening the supplied code.

**Verdict.** The written proof answers the precise upper-bound question affirmatively. I found no gap in the main argument, including its extension to shrinking feasible sets and adversarially supplied feasible assignments. The last sentence on tie rules needs clarification about the scope of known lower bounds. The supplied Lean sources define an adequate target for the original question and contain supporting lemmas. They do not contain its proof.

## Original question and conventions

I checked Abels, Anapolska and Büsing, [Acta Informatica 63, article 27 (2026)](https://doi.org/10.1007/s00236-026-00543-0), §§2 and 5, including the paragraph after Corollary 17, against [arXiv:2402.18469v5](https://arxiv.org/pdf/2402.18469v5#page=3), pp. 3–5, 8–9, 14 and 15–16 after Corollary 23. The direct publisher fetch failed. Indexed text of the publisher's article supplied the relevant passages, and I read the dated preprint directly. The authors pose the extension of the $O(n\log^2 n)$ bound as a possibility. It is separate from their competitive ratio for matching size and the question of a sharp asymptotic bound.

The general problem allows arbitrary finite sets of future slots. Arrivals at the same time are processed in sequence. Slots up to and including the arrival time are fixed. A rejection cannot be reversed. Algorithm 1 uses a shortest path, then the earliest free terminal slot, with any remaining tie allowed. The proposed bound works for every shortest choice. A single old job changing slots contributes one reassignment, regardless of how often it has moved previously. Omitting a polynomial bound on slot labels causes no restriction on the source instances.

## Proof check

1. Following an extension from its new job along the extension edges and back through the previous owners produces a simple path. A first repeated slot would contradict injectivity of the extension. A repeated old job would require its old slot to repeat first. The path ends at a formerly free slot. Its old jobs all change slots. Flipping a path with $r$ old jobs changes exactly those $r$ jobs. This proves the asserted minimum-cost equivalence.
2. Keeping frozen jobs on singleton sets both preserves their assignments and excludes their slots from the search. Movable jobs and the arrival see only future slots. Advancing the clock can only remove options, including when a newly frozen job keeps a slot it acquired on a preceding path. A rejection adds no moves and cannot enlarge an old feasible set.
3. For a maximizer $X$, comparing the score of $X\cup Y$ with that of $X$ gives $k|N(Y)\setminus N(X)|\ge(k+1)|Y|$ whenever $X$ and $Y$ are disjoint sets of old jobs. The old injection bounds the maximum by the old population. The empty set supplies the lower bound zero. No choice of a unique or nested maximizer is needed.
4. If an arrival offers any slot outside $N(X)$, start the search from all such slots. Each fully occupied layer has one distinct owner per slot, all outside $X$. Their assignment edges keep the layers nested. For a newly reached slot, choose a job from this owner set that offers the new slot. The path to that job's old slot cannot already contain that job, since entry to it would have used the same old slot earlier. Thus the search produces simple alternating paths. After $kL$ fully occupied steps the layer has size at least $2^L\ge m$. At most $m-1$ jobs precede this acceptance, so some layer through that depth has a free slot.
5. Consequently a cost above $kL$ forces every offered slot into $N(X)$. Including the arrival alongside $X$ raises its score by $k+1$. Later deletions can only raise this score. The potential telescopes from zero to at most $m$, giving at most $m/(k+1)$ such costs. The proof needs only a feasible old assignment at each search, so adversarial replacements are allowed when their own cost is excluded.
6. For $m\le1$ there are no old moves. Otherwise $L\ge1$ and $m-1<2^L L$. The first $L$ moves per acceptance and the $L$ disjoint bands $(2^i L,2^{i+1}L]$ cover every move exactly once. Each band costs at most $mL$, by the strict threshold in the preceding count. The resulting $mL(L+1)$ bound gives the stated corollary since $m\le n$ and $L=\lceil\log_2 n\rceil$ is admissible.

## Attribution and expository recommendations

The five-job example correctly gives minimum costs two and three, respectively, and its extension explains why comparing single arrivals fails. The roadmap, score, expansion factor and two integer scales are motivated sufficiently for a graduate reader. The proof separates reachability, growth, charging and summation. I found no hidden deduction requiring a new lemma. A small wording improvement would be to specify that $X$ maximizes the score before referring to groups outside $X$ in the paragraph after equation (1).

The comparison with [Bernstein, Holm and Rotenberg, Theorem 1 and Lemmas 6 and 29](https://arxiv.org/pdf/1707.06063v4) and [Buchbinder et al., Theorem 1.1 and Lemma 2.4](https://arxiv.org/pdf/2309.10214v1) correctly credits the length counting and expansion ideas. The cited price and load analyses concern retained options. For [Baligács et al., Theorem 1](https://arxiv.org/pdf/2608.22524v1#page=3), the cost on p. 5 and the perfect matching after Definition 5 on p. 8 support the comparison. The lower bound is for infinitely many sizes. Restricting a final perfect matching to a prefix shows that arbitrary maximum prefix matchings saturate the earlier clients. A path flip costs $2r+1$ in their convention, and the total is $2\sum r+n$. Only the enlarged model inherits this lower bound.

**Scope correction.** The final sentence about a better tie rule can be read as asking whether a deterministic tie rule can beat order $n\log n$ for arbitrary feasible sets. [Grove, Kao, Krishnan and Vitter, Theorem 1](https://www.ittc.ku.edu/~jsv/Papers/GKK95.online-matching.pdf#page=4) ([WADS 1995](https://doi.org/10.1007/3-540-60220-8_62)) already gives a deterministic obstruction. The switch count in their construction gives the relevant absolute lower bound. To see it directly, let all jobs arrive at time zero and represent each two-slot job as an edge. Pair singleton slots, leaving one free endpoint of each path of two slots. At each subsequent level, pair equal paths and join their occupied endpoints by a new job. A path of $q$ slots has its only vacancy at the opposite endpoint, so either choice forces $q-1$ old moves. The merged path again has one free endpoint. With a power of two slots, each level after the first costs a linear number of moves. This construction allows arbitrary pairs. It gives no such conclusion for intervals in a fixed slot order. Keep the interval lex-min citation to Abels et al., Lemma 4 (preprint Lemma 9), and either restrict the tie-rule question to intervals or omit the final sentence. The sharper $O(n\log n)$ upper bound is a separate question.

## Verification materials

I ran `python3 -B verify.py` with Python 3.13.5. It passed 203,391 local cases, with 50,176 feasible extensions and 192 long-path charges. The maximum totals through one, two, three and four arrivals were 0, 1, 2 and 4. Sorting the old jobs by their slots removes only label symmetry. There are $9^4$ old configurations, since each slot is vacant or has an owner with one of eight offers containing that slot. The five clock values give $16+8+4+2+1=31$ choices of arrival and time including empty offers. The path search excludes repeated and past slots. Its independent assignment test enforces both directions of the freezing rule. Merging identical run states by greatest cost is sound because all future transitions depend only on those states.

I independently enumerated all injections extending each old accepted population, retained all minimum-change outcomes in the run search, and computed the scale-one potential by maximizing twice the number of rows contained in a slot subset minus its size. This gives the same maximum by taking all rows contained in the selected slots and conversely taking the union of selected rows. I obtained the same three counts and four maxima, including empty offers in my run search. All 192 charges have $k=1$ and cost three. These are small finite checks. They do not establish the general bound.

The supplied `Booking.Claim` in `BookingClaim.lean` is sufficient for the original bound. Label each request by its index, use its original offer for $F$, and take the pre-step clock to be the current arrival time and the post-step clock to be the next arrival time, repeating the last time at the end. A path uses fresh future slots and follows their unique owners under the old placement. Distinct slots also prevent repeated jobs. Its placement records the final flip. A free endpoint gives an augmentation. The acceptance branch minimizes its number of old jobs over these paths and allows the earliest-terminal rule. The rejection branch leaves the old jobs fixed and requires absence of any augmentation. Feasibility is required of legal states, which Algorithm 1 satisfies. The weaker freshness condition permits reuse of a rejected label, so all genuine runs still qualify by distinct labels. The count is the number of changed old jobs. The final parameter is accepted population, and each transition increases that population by at most one. Thus every source run qualifies and the explicit bound implies the requested order. The statement does not encode arbitrary adversarial assignment resets or general offer deletions, which are additional written results.

`Paths.lean` and `Surplus.lean` supply only part of the argument. Natural subtraction in the score is safe because the empty set scores zero, and the attainment lemma chooses it at zero. An upper bound on changed jobs by path cost suffices. The missing proof must still tie legal steps to shrinking sets, construct a short path by expansion, deduce the charge for expensive acceptances, and sum over runs and scales. I inspected these files as text. No complete Lean theorem, build, axiom audit, independent kernel replay or exported-statement comparison is certified by this review.

## Reviewed input SHA-256 digests

```text
f607c7184bbb5e9fa72bb440b1ef22d5b72f04a08e8270b8564dd880c045f944  anonymous.tex
94e642fb35400b21193083a2d0a20c11e1d8b130b9148db4c88692fda540798b  verify.py
2312f807eafaf27ab2e4931e01f570d3c5d2e34eaca4448f6098425a42a2bee9  BookingClaim.lean
e467071e8937bbccc708b3498188f0fbddb70309842400150ffdac5a68b2334c  Paths.lean
e1ad459a5ca2380fd49bf4d9ba70f2e3378dede250cac842da98995ca7c10c07  Surplus.lean
```
