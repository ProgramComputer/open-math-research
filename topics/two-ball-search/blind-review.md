# Independent blind agent-assisted review

29 December 2026. I reviewed the anonymized seven-page manuscript, question and Python check in a fresh context, without access to its authorship, earlier verdicts or the team's assessment. I had no part in developing the argument. I inspected only the anonymous packet, primary sources and my own review files.

**Mathematical verdict.** Pass for two balls and every finite positive number of boxes with arbitrary positive real costs. I found no gap in the proof of the value, Hider distributions or matching Searcher policy. The result completely answers the two-ball, four-box question and is a partial theorem on the unrestricted problem. No Lean or Rocq proof was supplied or claimed.

## Statement and attribution

I checked [Lidbetter and Lin, arXiv:1710.05332v1, §2, pp. 4–5](https://arxiv.org/pdf/1710.05332v1#page=4), the conjecture [after Example 6, p. 12](https://arxiv.org/pdf/1710.05332v1#page=12), Example 7 on p. 13 and the [conclusion, p. 27](https://arxiv.org/pdf/1710.05332v1#page=27). Placements are multisets. There is no multinomial factor. A successful inspection removes exactly one ball without revealing the residual contents. Every inspection costs money, and play continues to full recovery. The manuscript uses these rules, including the right to adapt to the observed history. I checked the dated preprint for wording and pagination. I did not verify the wording in the published EJOR edition.

For two balls the supports are all pairs meeting the first $r$ boxes in descending cost order. The proposed formula maximizes over these supports. It proves the **existence** of an optimal restriction, without asserting that every optimizer has this form. The latter reading would fail. For costs $(5,4,3,1)$ my exhaustive check gives prefix values $175/13,1343/97,14,14$. A half-and-half mixture of the last two optimal laws has full support but a strictly smaller probability-to-weight ratio at $(4,4)$ than elsewhere.

[Kleiner, arXiv:2608.05406v2, Theorem 1, p. 4](https://arxiv.org/pdf/2608.05406v2#page=4) has exactly these first three supports for three boxes. In four boxes the sizes are $4,7,9,10$. This answers the four-box part of [§9, p. 10](https://arxiv.org/pdf/2608.05406v2#page=10). The question about three balls in three boxes and the full Lidbetter–Lin conjecture for unrestricted ball counts remain outside the proof. The identity of Lemma 2 applies to any ball count. It alone gives no matching upper bound in larger cases. The historical analogy to [Lidbetter, Lemma 2.3, p. 3060](https://researchonline.lse.ac.uk/id/eprint/55103/) is accurate. Its sum for saved inspections groups products by the last box in a fixed order.

## Proof audit

1. Positive costs allow simulation of repeated inspections of known empty boxes at no cost. After fixing private randomness an efficient strategy is a finite tree with no more than $k$ hits and $n-1$ misses. Exhausting boxes in order gives $c_i+C_j$ even on the diagonal $i=j$. Weighting by $c_ic_j$ gives exactly the stated $W_i,G_i$.
2. In the extra-ball experiment every prefix up to hit number $k$ agrees with a legal run on $k$ balls. Delete one ball still present at the end of that prefix. No earlier miss can have occurred at that box. For fixed $x,i$, no miss at $i$ on $x$ is equivalent to $J(x+e_i)=i$. Thus each larger multiset contributes one saved term, irrespective of multiplicities. Deleting its last occupied index maximizes the remaining monotone weight, and exhaustive order realizes this deletion for every multiset. This yields the stated minimum against each prefix law, also against adaptive randomization.
3. Strict pooling raises the current first level and leaves it below the last level merged. Old levels are nonincreasing and all shift by the same amount. Hence exactly the levels strictly above the final first level merge. Prefix means cannot exceed the parent level. Ties require no delay.
4. I recomputed the delay estimate. With $b,u$ as in Lemma 4, the first mass is $bd-(b^2-bu)/2$. The weighted mean comparison follows by summing $c_jc_h(P_j-P_h)(D_j-D_h)$ over unordered pairs. In the derivative with respect to $b$, the factor $d+u/2-b$ is nonnegative and at most $d+a/2$, while $u-2(a-m)\le a$. This gives the stated positive margin. Both derivatives and both final cross-products agree. The $d\le a$ difference is $a(a-d)(2a+3d)$. If $2d\le a$, the assumed positive delay is impossible. The bound leaves strictly positive probability for immediate inspection.
5. Before the first hit the old order respects every old block. A delay inserts the new box only within the new first block. Given a hit in the delayed prefix, traversing the old second-ball order to the end on misses and appending the new box is legal. This branch requires no knowledge of the placement. If all old boxes miss, the new box must contain both balls. A miss at the new box otherwise returns to the old tree unchanged. For an old placement in block $b$ the sole extra inspection costs $a$ exactly on $R<b$. This proves both induction invariants on the old rows.
6. On a new-row placement a first hit in the delayed set costs $a+d+c_j$ in total. Otherwise the uniform last order adds $(T-c(D)+c_j)/2$. Nested delay events yield exactly $F_j$, including $j=1$. The slope bounds on $f$ give range at most $a+\max(a,d)t\le T(1-t)$. A common threshold yields the claimed pairwise precedences even at ties. Their correction cancels $F_j/2$ up to one common constant. The full product identity fixes the remaining constant via the positive mass of row 1. No minimax equality is assumed.

## Independent checks and limits

With Python 3.13.5 I reran the supplied `python3 check.py`. All 251 vectors passed and the four examples agreed. The script uses exact arithmetic for conditional best replies and averages the search orders. The delayed outer boxes are visited in reverse index order when the inner search exhausts its options, as required by recursion.

I separately wrote [reconstruct.py](reconstruct.py). Run `python3 reconstruct.py` with assertions enabled and the standard library. It constructs the complete deterministic trees by branching on hits and misses. It computes block prices by repeatedly choosing the shortest maximizing prefix from direct exhaustive plays. Strict pooling justifies that choice because a proper prefix of a newly merged block has strictly smaller mean. The script builds the randomized law on whole trees by inserting the new node and appending a fallback on old success branches. A stable partition of one uniform order implements the two within-group orders.

* All 6,912 two-ball trees on four boxes yielded 3,384 distinct opening-count profiles. Against every profile, every prefix Hider law passed its bound on 76 vectors. These include all 70 sorted vectors over $1,\ldots,5$, the two original four-box examples up to scaling, and perturbations on both sides of a tie. Every tree in each proposed mixture belonged to the enumeration. The expected cost matched its predicted block level on every placement.
* The extra-ball correspondence passed separately for every placement and extra box on these trees and on all 1,728 three-ball trees on three boxes. The latter test concerns only the identity.

These are finite checks. The general two-ball guarantee rests on the written argument. No formal theorem or independent kernel replay was available to examine.

## Readability

**Pass with minor suggestions.** A graduate reader can follow the problem, proof outline and worked examples. The named lemmas separate probability feasibility from the construction. The last section explains the dependence on two balls. I rebuilt a clean copy using Tectonic 0.17.0 with `tectonic --only-cached --keep-logs paper.tex`. The seven rendered pages were legible and matched the supplied PDF page by page at a 960-pixel long edge. There were no unresolved references or overfull boxes.

* The letter $b$ denotes a block index and then a cost sum in Lemma 4. A different symbol for that sum would reduce the burden on the reader.
* In §6 mark $269/24$ and $11$ as including the new cost $4$. The old levels in §3 were defined before that shift. The example uses the correct quantities.
* The term “exhaustive” could be defined once as staying at each box until a miss or full recovery. In rule 1, explicitly appending the new box at the end of the old second-ball order would make the continuation on an otherwise impossible history particularly transparent.
* The tie example above would show concretely why the quantifier matters. “Linear time” for the value means a linear number of arithmetic operations and comparisons after sorting.

## Reviewed copies

SHA-256 digests of the anonymous packet before any subsequent edits follow.

```text
b7419d1a1fe199ac365fa9782ad1552532f6d1b0b5bde6141c6cb6951955ab3e  paper.tex
baa32d4791d875f26d575d28e5509dbd871a9ca067cddce38ad9d7d72415666e  paper.pdf
1d7e43a6b1651f17f75f5be5ded029bdaa7bd7a5607c0d1994cc5a5f0c796df8  check.py
```

# Independent agent-assisted Lean scope supplement

29 December 2026. I inspected the Lean sources after recording my blind mathematical verdict. This is a source comparison. Build, exported-statement, axiom and kernel checks are separate.

**Verdict.** `PairSearch.resolution` in `Resolution.lean` has type `PairSearch.Claim` from `SearchClaim.lean`. The statement establishes the existential restricted-product conjecture for two balls in the adaptive total-cost game in its deterministic strategy representation. It covers [Kleiner's four-box question, §9, p. 10](https://arxiv.org/pdf/2608.05406v2#page=10). It leaves three or more balls outside its scope.

## Game and information

I compared the definitions with [Lidbetter and Lin, §2, pp. 4–5](https://arxiv.org/pdf/1710.05332v1#page=4), [§2.3, p. 12](https://arxiv.org/pdf/1710.05332v1#page=12) and [§5, p. 27](https://arxiv.org/pdf/1710.05332v1#page=27). The boxes form any nonempty finite set of natural numbers. Costs are positive reals in nonincreasing index order, allowing ties. Relabelling covers any finite list of positive costs.

A deterministic efficient search follows one fixed order until success because all previous outcomes are misses. The successful box $i$ identifies the whole observed history for that policy. With one ball left, successive misses again specify a single path. Thus `Play.first` and `Play.last i` can encode every efficient deterministic contingent plan. Each finite order extends to a ranking on the naturals by appending unused indices. Conversely, restricting the rankings to the available boxes implements the plan. This interpretation and deletion of redundant known-empty inspections are mathematical identifications with the source rules. The files do not introduce a second history-tree type and prove an equivalence theorem.

For a placement $(i,j)$, `cost` evaluates whichever occupied box occurs first. This comparison computes the observed outcome of the fixed order. The plan cannot inspect the hidden pair. When $i$ is first, `hit` charges the two successful inspections plus the union of predecessors of $i$ in the first order and predecessors of $j$ in the continuation. The union counts earlier misses once and allows a second inspection of $i$. If $i=j$, both successes are charged there. The symmetric `mass` adds the diagonal to the ordered sum and halves the result, hence counts each unordered placement once. `law` admits every prior on these placements.

## Quantifiers and boundaries

The theorem supplies one threshold $r$ in the box set and one number $v$. The normalized law $q$ with weights $c_i c_j$ on $\min(i,j)\le r$ guarantees at least $v$ against every `Play`. The proof checks positivity of the denominator. For every prior $p$, it supplies one `Play` whose expected bill against that entire prior is at most $v$. This play may depend on $p$, never on its realized placement. The proof selects an outcome of an averaging construction using `Good.upper`, `play_game` and `extend`. It need not find a minimizing response for every $p$.

Taking $p=q$ gives equality for a response to $q$. Every prior has minimum bill at most $v$, so $q$ maximizes the minimum bill. Randomizing a reply cannot improve the minimum for a fixed prior because it averages deterministic bills. This proves Hider optimality without interchanging quantifiers. The theorem does not require every optimal Hider law to be a restriction.

A single mixed Searcher policy guaranteeing $v$ simultaneously against all placements follows mathematically by finite minimax after restricting to the finitely many rankings on the boxes. The manuscript also constructs such a policy directly. This mixed-policy conclusion, the explicit maximum of prefix means, optimality of every maximizing prefix, and the arbitrary-ball extra-ball lemma are outside the exported claim. The Lean proof uses a two-ball equalizer and suffix comparison. Its `spin` averages a fixed order and its reverse after threshold grouping, which supplies the requisite pairwise probabilities without sampling all permutations.

## Reviewed source digests

```text
8cd1741a908834c5b9fa60021082508c13ec5ef7ed08e11c12deb6f0d1a137d2  SearchClaim.lean
cdc3f67a9229cd903826f00c246f50959d34ee0cbcd74314f844394138ee2321  Resolution.lean
```

## Author response and final checks

The published text distinguishes the first block cost sum from a block index. It specifies when the example includes the cost shift, defines exhaustive search, appends the final fallback and states the arithmetic operation model. It includes the reviewer's tie example and a separate section on the formal scope. The coordinator reran both Python checks, verified the Lean source copies against the hosted build, checked the five external links and inspected the eight rendered pages after revision. The SIAM DOI is printed in the bibliography and links to the institutional copy because the publisher denied automated access.
