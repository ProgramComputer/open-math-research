# Blind review of the competitive ratio of PackFirstOrDelay

**29 December 2026. Agent-assisted independent mathematical and readability review.**

**Verdict.** The proof settles both readings of the comparison in the cited question. For each fixed integer $\delta\ge2$, PackFirstOrDelay (PFD) has competitive ratio strictly below two. Over all common window lengths, its ratio is two, even on inputs without simultaneous releases. The bounds in Theorem 1 show that $2-C_\delta$ has order $1/\delta$. I found no mathematical gap. This does not determine the exact fixed-window ratio or a sharp leading coefficient. I completed this judgment on the anonymized paper and the primary sources before inspecting formal sources. The finite checks below support the review, and the proof stands independently of them.

## What the original question asks

I checked Heinz, Krumke, Megow, Rambau, Tuchscherer and Vredeveld, *The Online Target Date Assignment Problem*, [METEOR 056 (2005), §1, p. 3](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=4), [pp. 5–6](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=6) and [§2.1, p. 7 after Theorem 3](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=8). The same comparison appears in the [21 November 2005 manuscript, p. 5 after Theorem 2.3](https://api-depositonce.tu-berlin.de/server/api/core/bitstreams/7528ff35-faac-4ca8-866f-70687342de14/content#page=5). The model in the paper agrees with these sources.

- The commitment is to one integer date strictly after release and no later than the common deadline offset. Each positive item of size at most one is indivisible. At a date, unlimited unit bins are available and the cost is recomputed optimally. The objective is the sum. The absolute competitive ratio is equivalently the supremum over nonempty finite inputs, since the cost of the empty input is zero and every nonempty input has positive optimum.
- PFD chooses the earliest feasible used date with unchanged optimal cost and falls back to the deadline. PackTogetherOrDelay (PTD) omits the cost test. The input is a sequence and each decision is immediate. The six-request example on p. 7 is consistent with this treatment of ties. It has PFD cost three and PTD and optimal cost two for $\delta\ge2$. That is a pointwise comparison. The conjecture concerns worst-case guarantees.
- PTD's upper bound applies by monotonicity and by combining separate packings. Its lower example works at each fixed $\delta\ge2$. For $k\ge3$ and $0<\varepsilon<1/(2k-4)$ the first $k$ PTD dates each use two bins and the last uses one. Offline the size-one item stands alone and each other complementary pair fits at a common date. Total volume is $k+1$. Thus the claimed benchmark two is correct. At $\delta=1$ both algorithms have forced dates.
- The wording does not expressly choose between a fixed window and a uniform constant. The paper wisely gives both conclusions. [Heinz's thesis, pp. 94–95](https://www.zib.de/userpage/groetschel/students/diploma_thesis_stefan_heinz.pdf#page=104) supports the historical distinction between the competitive question and evidence under stochastic assumptions. I could read the two cited 2005 manuscripts and thesis. The [conference chapter](https://doi.org/10.1007/11671411_18) was inaccessible to me, so my statement comparison is with the dated manuscripts.

## Mathematical checks

### Lower examples and strict factor two

For group $i$, $0<r_i\le1/4$ and the previous heavy bin has at most $r_i/4$ available. Its companion date has expired by $a_i$ and all still earlier dates have expired. The light item and extra item use $5r_i/4\le5/16$ together, so PFD rejects the heavy addition at total load $1+r_i/4$. In the tied example the extra item precedes the heavy item. Offline the preceding extra contributes $3r_i/16$ to a bin of load $1-r_i/2$. Its deadline is $b_i+1$ because successive heavy releases differ by $\delta-1$. With distinct releases that difference is $\delta-2$ and the previous extra was released one tick before its heavy item, giving deadline $c_i+1$. Both schedules include a final separate extra bin. The total volume exceeds $n$, giving exact optimum $n+1$, including $n=1$. The tied family realizes the lower bound for every $\delta=n+1$. The distinct family suffices on the subsequence $\delta=2n+1$ for the uniform conclusion.

Only the deadline choice can open a date. After all arrivals at its origin its cost cannot change, since every later arrival assigned there passes the test. Truncation at the last origin of each run preserves these counts and every prefix used in a test within that run. Distinct runs' retained releases differ by at least $\delta$, which prohibits a shared offline bin.

An initial item at a later overlapping origin has failed every earlier feasible date, including when its own date was already used. In every optimal packing at the earlier date each bin therefore has load greater than one minus its size. All these items survive truncation. At a multiple-bin date any two bins in an optimal retained packing have total load above one. This proves Lemma 3 and the adjacent-sum inequality for the repeated means. Pairing consecutive entries in a list of length $k$ forces at least $\lfloor k/2\rfloor+1$ offline bins, including the singleton case by positivity. Summing gives $\Delta=2M-N\ge R$.

### The small-error hypothesis

The sum of consecutive excesses of a list is twice its volume less the two endpoint loads and less $k-1$, counting a singleton endpoint twice. Adding the retained slack $M-V$ gives at most $\Delta+R\le2\Delta$. Each nonempty bin has one charge. Discarding empty-bin charges and omitting pairs spanning blocks can only reduce the budget.

In Lemma 5 the items larger than half can be placed separately. For the small items, if two final bins have load at most $2/3$, the first item in the later one exceeded $1/3$ when it failed the earlier bin. The earlier bin then held at most one item by decreasing order, and that item has size at most half. This contradicts failure. Hence the displayed local count bound holds even with no small items. At most $M$ initial items exceed half, so $4N\le7M+4D$ and $N\le7\Delta+8D$.

Within a block of error below $\eta=1/30$, every nonfirst origin has incoming excess $e_a$ and every initial item there exceeds $v_a-e_a$. At a multiple-bin origin the internal excess $h_a$ dominates $V_a-k_a/2$ since $2(k_a-1)\ge k_a$. Pairing the $r$ initial items of size at most half gives the lower bound $\lfloor r/2\rfloor/2-r\eta$ for the surplus, strictly exceeded if $r\ge2$. This is at least $1/2-3\eta>\eta$. Thus $r\le1$. Extra initial items beyond $k_a$ would give surplus greater than $1/2-e_a$. The shortfall of the at most one small item is at most $e_a$, so all positive deviations and fillers together cost at most $h_a+e_a$. At one bin, the first item leaves less than $e_a$ of other retained volume. The excesses used in this accounting are disjoint. In particular simultaneous additional arrivals at a one-bin origin count as fillers.

Iterating the adjacent-load equation within the block incurs absolute error at most the sum of its excesses. A retained request of origin $a$ and release $t$ satisfies $0\le t-a\le\delta-1$. Thus two requests sharing an offline bin have origins differing by at most $2\delta-2$, since their releases and their offsets each differ by at most $\delta-1$. Strictly increasing integer origins give the same bound on index distance. Every bin touching an interior origin therefore has its charge and every remaining item within the block away from the first origin. Its slack is below $\eta$.

At a test before truncation an earlier active date has already received all its initial items and has an optimal packing with some bin at most as full as the retained mean. Thus a filler below $\eta$ cannot skip it if the mean is at most $1-\eta$. When an offline pair has endpoints $a<b$, its representatives fit together and $b<a+\delta$. If $k_a\ge2$, an extra representative at $a$ can hold all already-arrived fillers since $1/2+3\eta<1$. Repacking would accept the later item. Thus $k_a=1$, and before the later representative arrives, filler volume already exceeds the pair's residual space. This proves Lemma 8 including ties at time $b$.

### Interleaving and the fixed-window contradiction

**Near half.** In this case the means are within $7/60$ of half and the representatives lie in $[7/20,13/20]$. Three overflow and at most one would leave slack above $\eta$ even with all fillers. Each bin touching the interior has exactly two representatives. If $(a,b)$ is a pair, a filler at $a$ is needed by $b$, so any earlier origin $p$ in the block has $p+\delta\le b<a+\delta$. This comparison only uses earlier dates in the block.

The pair through index $6\delta$ has both origins interior. Every other bin receiving one of its pre-test fillers from $a$ is also a pair. For such a receiver $(c,d)$ the filler's release is at most $b$ and at least the expiry of every earlier origin in the block before $a$. This rules out $c<a$. Equality with $a$ or $b$ would require reusing the sole representative of a first endpoint. If $c>b$ then $d\ge b+\delta$ is too late. Hence $a<c<b<d$ with $d\ge a+\delta$.

For two receivers, order the distinct starting points $c_1<c_2$. Then

$$
a<c_1<c_2<b<a+\delta\le d_1<c_1+\delta\le d_2<c_2+\delta.
$$

Throughout the arrivals from $c_1$ up to the representative at $c_2$, the date of $a$ prevents fillers at $c_1$. The date of $c_1$ is feasible when $c_2$ arrives. Likewise $c_2$ prevents fillers at $d_1$ through the representative at $d_2$, since $c_2<d_1<d_2<c_2+\delta<d_1+\delta$. In both comparisons, if the two specified representatives fit together, all other representatives of the earlier date can stay in singleton bins. Both tests must fail. This contradicts the two receiver capacities even if there are intervening origins or simultaneous requests.

With exactly one receiver the same argument uses $c<b<d<c+\delta<b+\delta$ to give $q_b+q_d>1$. The failed test of $q_c$ at $a$ uses a subset of the fillers already there when $q_b$ arrives. Hence their volume exceeds $1-q_a-q_c$, which exceeds the sum of both residual capacities by $q_b+q_d-1>0$. This closes the case.

**Far from half.** The two alternating ranges lie strictly below $9/20$ and above $11/20$, so repetitions are impossible. High representatives exceed half. Two low origins must be at least $\delta$ apart by the failed-test inequality. Every interior bin has exactly one high representative, and an interior low representative must use an adjacent high. The $8\delta$ interior origins allow a low start followed by the required $2\delta+6$ origins, even if the first index must be skipped. A rightward match forces every next match right.

If $A_1$ uses $B_0$, a displaced filler assigned to $B_0$ has release between $A_0+\delta$ and $A_1$. Earlier highs precede $A_0$, and $B_2$ follows $A_2\ge A_1+\delta$. Only $B_1$ remains and the filler cannot share with $A_2$. Hence $A_2$ goes right in either case. For $3\le i\le\delta+1$, a displaced filler from $A_i$ is released between $A_i$ and $B_i$. The preceding high contains $A_{i-1}\le A_i-\delta$, and earlier highs are even earlier than that low. Any high beyond $B_{i+1}$ follows a low at least $\delta$ after $A_{i+1}>B_i$. These exclusions use the interior localization also for the filler's destination. The remaining high $B_{i+1}$ must satisfy $B_{i+1}<B_i+\delta$. Together with low spacing this forces $\delta$ strictly decreasing offsets in $\lbrace 1,\ldots,\delta-1\rbrace$, a contradiction.

Finally the error budget pays for at most $60\Delta$ full blocks, with fewer than $12\delta$ origins left per run. Thus $D<732\delta\Delta$, and $2M\le8\Delta+8D<(8+5856\delta)\Delta<6000\delta\Delta$. The input-wise strict inequality yields the claimed weak upper bound after taking the supremum.

## Readability and presentation

The seven rendered pages were legible. The opening comparison, proof outline, three-group example and division into two load regimes make the argument accessible to a graduate reader. The role of exact repacking is particularly well explained in Lemma 8. I recommend the following local clarifications. None changes the proof.

1. In the sentence after Theorem 1, specify fixed $\delta\ge2$. At $\delta=1$ there is no strict improvement. In the outline, define a paid release as one that increases the cost.
2. Qualify observation 1 as applying to the part of the run list in the selected block. In §5.1 say that the relevant earlier dates **in the block** have expired. Both uses only need this local statement.
3. In §5.1 display the chain including $c_1,c_2$ and $b$ as above, and give the shorter chain $c<b<d<c+\delta<b+\delta$ for the final failed test. Explicitly mention the singleton packing of the other representatives at $b$ as at $d_1$. This saves the reader from reconstructing the most delicate step.
4. In §5.2 add that every displaced filler here comes from an interior origin, so its receiving bin must also have a high representative. This explains why filler-only bins and boundary exceptions do not interfere.

## Reproduction

Use Python 3.9 or later with assertions enabled and no extra packages.

1. In the anonymous manuscript directory run `python3 check.py`. I reproduced the two families through 100 groups, direct optimization through four groups and 13,824 short inputs.
2. In this review directory run `python3 independent.py`. The independent search assigns each arriving request to an existing feasible bin or opens a bin. It tracks the deadline of the earliest request and remaining space, which exactly characterize further feasibility in release order. Daily packing is recomputed by the same search with one common service date. The program does not import the supplied checker.
3. Expect the original six requests to pass for windows two through five and both constructions through 128 groups, including direct offline minimization through six groups. For each window from one through four the search tests 262,144 five-request inputs, all four successive gaps in $\lbrace 0,1,2,3\rbrace$ and all sizes in $\lbrace 1,3,4,6\rbrace /6$. The counts with a multiple-bin date were 130,443, 121,918, 114,425 and 107,917 respectively. The largest ratios were $1,3/2,3/2,3/2$. All 1,048,576 inputs satisfied the run, distinct-origin and fixed-window bounds. These short inputs do not by themselves test the long-block contradiction.

## Lean statement review for PackFirstOrDelay

**29 December 2026. Agent-assisted review after the blind mathematical verdict.** I read the seven anonymized Lean source files. This was a source and statement comparison. I did not run Lean, audit the compiled environment, or replay a kernel export.

### Exact coverage

`TargetDate.resolution` in `Resolution.lean` proves `TargetDate.Claim` as specified in `TargetClaim.lean`. For each real $0\le c<2$ it produces a positive common integer window, a list with strictly increasing nonnegative integer releases and item sizes in $(0,1]$, a PFD assignment from the empty state and a legal comparison assignment from the empty state on that same list. Their costs $p,o$ satisfy $o>0$ and $p>co$. The list is necessarily nonempty because an empty assignment would cost zero.

This is sufficient to disprove a **uniform** competitive constant below two under [Heinz et al., §1, p. 3](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=4) and the [PFD conjecture in §2.1, p. 7](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=8). For any given input a guarantee against the optimum would imply the same bound against every legal comparison assignment because $c\ge0$ and $\mathrm{OPT}\le o$. Thus one cheaper comparison is sufficient. The formal specification directly encodes this existential counterexample criterion. It does not define a minimum over all date assignments or prove a separate equivalence theorem for the two formulations. Likewise it does not formalize the previously known PTD benchmark.

### Model and proof inspection

- `Input` advances the lower time bound to the preceding release plus one. This restriction is legitimate for counterexamples. `Window` is strict at release and inclusive at the deadline. `Assign.cons` enforces it for either value of the PFD flag, so the chosen date cannot be outside the window even though `Choice` itself only quantifies over feasible competing dates. Updates add precisely one item at that date in list order. No prior assignment can move.
- `Feasible` requires the flattened bin list to be a permutation of the original sizes, so repeated sizes are counted with multiplicity. Each bin has load at most one. Empty bins cannot lower the minimum. `Optimal` enforces minimal bin count at one date. `Cost` sums these minima over exactly the nonempty dates. `Fits` requires the old date to be nonempty and the enlarged list to pack in its old optimum count. Deleting the extra item from any enlarged packing preserves feasibility because the item is positive, so the count cannot decrease. On valid inputs this test agrees with zero marginal cost. `Choice` selects the least passing date or, when all fail, the deadline. The rule is deterministic on the supplied histories. With flag false the comparison can choose any feasible dates.
- `Downstream.lean` proves the one-bin tests and converts sparse states to genuine optimal daily costs. `Windows.lean` and `Triples.lean` use releases $a,b-1,b$, sizes $r/2,3r/4,1-r$ and hypotheses $a+2\le b<a+\delta$, $0<r\le1/4$. They establish actual PFD tests including priority over all earlier dates, legal comparison dates and two new PFD dates. `Offline.lean` tracks the reserved comparison date $b+\delta-1$ that receives the extra item and becomes the next group's $b'+1$.
- The induction in `Chain.lean` starts the remaining $n$ groups at scale $4^{-n}$ with offset $2n$. Each step multiplies the scale by four, advances $a$ by $\delta$ and decreases the offset by two. `TargetDate.family` specializes to $\delta=2n+1$ for positive $n$, and certifies costs $2n$ and $n+1$. `resolution` chooses $n>c/(2-c)$ to force the required strict inequality. In particular the witnesses have $\delta\ge3$, despite the weaker positivity clause of `Claim`.

### Limits

The supplied sources cover the distinct-release lower family with a feasible comparison and the full **negative answer to the uniform improvement question** in that sense. They do not certify that the comparison assignment is globally optimal, the tied family at $\delta=n+1$, an all-input upper bound, the strict run estimate, the fixed-window improvement, or the order of $2-C_\delta$. Thus the two-sided Theorem 1 and the equality of the uniform ratio to two have **partial Lean coverage**. Only the lower obstruction is formalized. The source includes `#print axioms TargetDate.resolution`, but a command in source is not an executed axiom report.

## Coordinator's response

The final text specifies the range of fixed windows, defines a paid release, and confines the small-error estimates and earlier-date statements to the selected interval. Section 5.1 displays both chains of release times and gives the explicit singleton repacking at the last test. Section 5.2 now explains why the receiving bin has a high representative. Section 7 gives the formal scope and credits.

The coordinator reran both scripts and inspected the eight revised pages. The memorandum's cover identifies DOI 10.26481/umamet.2005056. Its DOI redirect returned HTTP 403 during the build. We print the DOI and link directly to the institutional PDF. The author spelling follows the title pages of the Maastricht and Berlin texts. The proof uses these public versions. Conference metadata supported the reference to WAOA 2005, but the typeset body was unavailable.
