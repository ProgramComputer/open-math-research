# Independent blind review of the repeated First Fit Decreasing argument

## Initial mathematical judgment, 29 December 2026

**Pass.** The example disproves the exact upper bound in §5.2 of Baghel, Ravsky and Segal-Halevi. I find no mathematical gap in the anonymous argument, including the parameterized construction and its limit. This was an agent-assisted review in a fresh context. I had no part in developing the argument. I received an anonymous proposal without authorship, prior verdicts or an indication of the team's confidence. I recorded this judgment before inspecting formal sources or the manuscript.

### Question and hypotheses

I checked the [SAGT 2024 paper](https://doi.org/10.1007/978-3-031-71033-9_27), specifically [§3.2, p. 490](https://www.cwi.nl/documents/199841/proceedings.pdf#page=496), [§5.1, p. 491](https://www.cwi.nl/documents/199841/proceedings.pdf#page=497) and [§5.2, p. 492, paragraph after Lemma 3](https://www.cwi.nl/documents/199841/proceedings.pdf#page=498). The [expanded version, arXiv:2605.12812v1, §5.2, p. 15](https://arxiv.org/pdf/2605.12812v1#page=15), repeats the conjecture after Lemma 5.1. In integral form the question asks whether every admissible instance satisfies

$$
9\mathrm{FFD}_k(D_k) \le 11\mathrm{OPT}(D_k)+6.
$$

The same algorithm and upper bound already appear in the [28 November 2023 version by Baghel and Segal-Halevi, arXiv:2311.16742v1, §4.2, p. 8](https://arxiv.org/pdf/2311.16742v1#page=8).

The capacity is positive. Each original item must occupy exactly $k$ different bins. The example in §3.2 explicitly permits two distinct items of equal size in one bin. The algorithm sorts a single list in non-increasing order, concatenates $k$ copies and scans bins in creation order for each arrival. It takes the earliest bin with enough space and no previous copy of that identity, opening a bin only if every earlier bin fails. All bins persist across list boundaries. This conjecture carries no requirement that one list by itself admit a packing with all bins full, or that $k$ be bounded by the number of original items. The separate discussion of electricity division in §4 imposes no such hypothesis here.

### Reconstruction

For capacity $12$, label the two sixes $A,B$ and the seven ones $u_1,\ldots,u_7$. After one list the two bins have contents $\lbrace A,B\rbrace$ and $\lbrace u_1,\ldots,u_7\rbrace$. Any old bin of the first kind is full. An old bin of the second kind has five spaces, too few for either six, and already contains every eligible unit identity. Consequently each of twelve lists adds exactly these two bins. Equal-size ties do not affect either rejection.

A full legal bin must contain a six, since there are only seven distinct units. Thus all full bins have one of fifteen possible contents, the pair of sixes or one of the two sixes with six of the seven units. Take one bin of each kind. Each unit then occurs twelve times, and each six occurs eight times. Four more bins containing both sixes complete the packing. Its nineteen bins attain the lower bound $12(6+6+7)/12=19$. Hence $9\cdot24=216>215=11\cdot19+6$.

For general $h\ge6$, a unit-only bin has $2h-(h+1)=h-1$ spaces. The same two rejection tests prove the two-bin increment by induction. For each half-capacity item, the $h+1$ possible mixed full bins include any specified unit exactly $h$ times. Taking all these mixed bins leaves $2h-(h+1)=h-1$ copies of each half-capacity item. Pair them to attain the volume bound $3h+1$. The scaled surplus $9(4h)-11(3h+1)-6=3h-17$ is positive throughout the claimed range.

The distance from $4/3$ is $4/[3(3h+1)]$, which tends to zero. Here $k=2h$ grows. The family rules out any additive constant independent of $k$ at coefficient $11/9$, since the required correction is at least $(3h-11)/9$. It does not determine the worst asymptotic ratio for any fixed $k$, establish a matching upper bound, or address the separate §5.1 conjecture on the worst-case ratio of First Fit.

### Comparison with later work

Baghel's [arXiv:2607.10731v1, Theorem 4.1, p. 5](https://arxiv.org/pdf/2607.10731v1#page=5) uses the additive term $3q$. The [conclusion, p. 14](https://arxiv.org/pdf/2607.10731v1#page=14), limits the analysis to special cases. With $q=k$, the first item in the final bin has size $x=1\le 2S/11$ for $S=2h$. This falls under [Proposition 4.1.1, case (A1), p. 8](https://arxiv.org/pdf/2607.10731v1#page=8). That case allows an additive $q$, already larger than $(3h-11)/9$. Even for the truncated input in Definition 4.4 the same comparison holds. Removing the last $h$ units reduces the volume lower bound by $1/2$, leaving its ceiling at $3h+1$. Deleting those units from the exhibited optimal packing proves the reverse inequality. The example is consistent with both of the later estimates.

### Independent finite check

I wrote [independent.py](independent.py) from the stated placement rule. It uses only the Python standard library. From the directory containing this report, run the following with Python 3.9 or later and assertions enabled.

```sh
python3 independent.py
```

With Python 3.13.5 the final check, including the manuscript extension below, returned

```text
h=6, k=12, FFD=24, OPT=19, 216 > 215, tie orders=10080, full patterns=15
PASS for h=2..32. The proposed bound fails exactly for h>=6 in this range.
PASS for 992 cyclic packings, h=2..32, k=1..32, and diagonal parity checks.
```

For $h=6$ the program tries all $2!7!$ sorted orders, repeating each order twelve times. It enumerates all $2^9$ subsets to reconstruct the full-bin patterns and checks every multiplicity, capacity and identity restriction. For $2\le h\le32$ it also checks the prescribed packing against the volume bound and the exact rational identities. The general argument above is independent of these tests.

### Readability of the anonymous argument

The two rejection tests, the omission construction and the numerical example give a complete short proof. For the manuscript I recommend introducing $h+1$ as the smallest number of units that leaves less than half a bin free. Choosing $k=2h$ makes each of the two mixed groups contribute exactly half of each unit's required copies. Use “half-capacity item” for the items of size $h$, since Baghel's Definition 4.1 reserves “large” for sizes strictly greater than $S/2$. Specify non-increasing order to allow ties. Keep the distinction between varying and fixed $k$ explicit.

## Formal statement comparison

I read the anonymous Lean sources after the mathematical review.

* In `DecreasingClaim.lean`, `Instance.admissible` checks positive sizes within capacity, a nonempty list, at least two repetitions and non-increasing sizes over the valid indices. Positivity of the capacity follows from the first item. Distinct indices distinguish equal-sized items. Integer sizes, a list already in sorted order and $k>1$ give a sufficient subdomain for a disproof.
* `Instance.insertOne` checks capacity and identity membership in each bin before recursing to its successor. The empty suffix creates a new bin at the end. Prepending an item inside a bin preserves its load and identity semantics. `Instance.allocate` performs nested left folds over copies and indices, carrying the previous bins into each pass.
* `Instance.legal` bounds loads, prohibits duplicate and out-of-range identities, and counts exactly $k$ occurrences of each identity. Allowing empty bins is harmless, since discarding one can only improve a comparison packing. The concrete certificate contains no empty bins.
* In `Resolution.lean`, `exampleList` specifies capacity and repetition count $12$ with nine identities. The two omission groups in `comparison` use precisely indices $2,\ldots,8$ for the units. Theorems `sorted_input`, `offline` and `count` check admissibility, comparison feasibility and the 24-bin run. The proof of `Decreasing.resolution` checks the comparison length 19 and supplies these objects as witnesses for `Decreasing.Claim`.

This is the certificate form of a complete disproof. A legal packing in $b$ bins with $11b+6<9\mathrm{FFD}_k$ suffices because $\mathrm{OPT}\le b$. Conversely a violating input has such a certificate by choosing an optimal packing. No lower bound on the optimum is needed to refute the conjecture. The Lean theorem checks the concrete instance against the original placement and packing definitions. It does not separately prove optimality of 19, invariance under tie permutations, the parameterized family or its limit. These are justified by the mathematical argument. This is a source comparison, independent of any build, axiom report or kernel replay.

## Manuscript addendum, 29 December 2026

**Pass for correctness and mathematical readability.** I read the anonymous manuscript *When every sorted pass opens new bins*. It strengthens the initial construction to every integer $h\ge2$ and $k\ge1$. I checked this extension directly from the bin constraints. The proof does not depend on the formalization.

Let $t=\lceil k(h+1)/(2h)\rceil$. Starting with $k$ paired bins, splitting a pair into two bins creates room for $2h$ units. The least number of such splits that provides enough space for all $k(h+1)$ units is $t$. Since $h+1\le2h$, we can perform all $t$ splits. Each of the two half-capacity identities then occurs in $(k-t)+t=k$ bins.

The cyclic rule also meets the identity constraint. Number visits from zero. Bin $j$ receives precisely those visits congruent to $j$ modulo $2t$. A given unit identity occupies $k$ consecutive visits. Since $2t\ge k$, no two of its visits have the same residue. Dividing the total visits by $2t$ shows that each residue occurs at most $\lceil k(h+1)/(2t)\rceil\le h$ times. Thus every bin is legal, even at $k=1$. The total bin count $k+t$ is exactly $\lceil k(3h+1)/(2h)\rceil$. This proves optimality independently of any assumption on the form of other packings.

At $h=k\ge2$, the optimum is $k+\lceil(k+1)/2\rceil$. Writing $k=2m$ gives $3m+1$ bins and scaled surplus $3m-17$. Writing $k=2m+1$ gives $3m+2$ bins and surplus $3m-10$. The smallest positive cases are respectively $12$ and $9$. This verifies the claimed failures at $9$ and at every integer from $11$ onward. It makes no assertion that the universal bound holds at the omitted values. The exact corrections above $(11/9)\mathrm{OPT}$ on the two subsequences are $k/6-11/9$ and $k/6-11/18$. The uniform lower estimate and the limit $4/3$ follow.

I extended the independent checker to reconstruct each bin from its visit indices for all 992 pairs $2\le h\le32$, $1\le k\le32$. Every checked packing attained the volume bound. The diagonal parity checks also passed.

The introduction motivates the residual space and the two rejection tests before the theorem. The two numbered lemmas separate the greedy execution from the offline optimum. The nine-item example explains the one-unit violation after clearing denominators. The parameter changes in the final section are explicit and the formal section accurately limits its scope. The bibliography distinguishes the two-author 2023 version, the three-author proceedings paper, the 2026 extended paper and Baghel's later estimate. I recommended adding printed page 492 to the proceedings citation, using the DOI resolver as the reader-facing link, and briefly explaining $t$ by the pair-splitting argument above. These are editorial suggestions. I found no hidden deduction, substantive objection or unnecessary machinery. The authorship and contributor disclosures were withheld for blind review.

## Response to review

The published citation now gives page 492. The manuscript introduces $t$ by splitting pairs. The proceedings DOI resolver returned HTTP 503 during the build. The PDF links the printed DOI to its Crossref record. The topic README links the statement and the DOI directly.
