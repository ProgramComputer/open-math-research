# Final blind review of the two-point makespan turnpike

29 December 2026 UTC. Independent agent-assisted follow-up by the original blind reviewer. The mathematical argument was reviewed before I received its Lean proof. I have now read the revised anonymous manuscript and all nine Lean files. This report updates the earlier finding that only a specification was available.

**Judgment.** The written proof settles the exact first conjecture in [Borst, Bruno, Coffman and Phillips, §4, printed p. 11 of the author copy](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12), [journal DOI](https://doi.org/10.1017/S0269964800004708). The Lean sources give an end-to-end argument for that claim. I find no missing mathematical case or mismatch in the formal statement. The revised exposition passes. No substantive objection remains.

## What the Lean proof covers

The SHA-256 digest of `TurnpikeClaim.lean` is unchanged from my initial review of the specification. In the source model (§§1–2), lengths are independent with the same two-point law, the scheduler knows accrued times, service is preemptive at integer epochs, and one state policy must minimize expected makespan from every state. For $m>2$, $k\ge1$ and $n_0\ge k(m-1)+1$, the source asks for an optimal least-accrued-time decision. The threshold implies $n_0\ge m$, so testing $m$ fresh jobs gives exactly this decision. The source permits optimal continuation below the threshold.

I traced the proof through the following steps.

1. `TurnpikeClaim.lean` encodes age $i>0$ by $k-i$. Its actual residual is one greater. Thus a multiset entry of zero still needs one slot. The function `mark` takes an actual length and discards zero. This makes `serve` a one-unit decrement on exactly the jobs selected. `Legal` enforces distinct assignments, multiplicity and full use of available capacity. `batch` makes independent draws after the decision has been fixed. `cost` charges one per occupied slot up to its horizon.
2. `Dynamics.lean` proves validity and the strict decrease of `work` on each legal transition from a nonempty state. `Possible` is a convenient upper bound on the set of possible batches. `Expectation.lean` proves inequalities over this larger set suffice for the actual two-point expectation. The extra multisets never acquire probability. Monotonicity includes both endpoints of the probability interval.
3. `Bellman.lean` constructs a nonempty finite action set and proves that membership is equivalent to legality. Choosing by the minimum expected continuation gives a finite-horizon value. The minimum is taken before observing any new tests.
4. `Underload.lean` handles states with spare machines by compulsory simultaneous service, followed by a deterministic comparison. `Exchange.lean` proves `advance` by induction on the horizon. The formal variable $n$ counts fresh jobs on the early-test side. The other side has $n+1$, so $j(m-1)\le n$ matches the strict inequality of Lemma 2. The split in `locate` respects repeated residuals. If the mark is served, at most $m-1$ tests are used and the induction condition survives. If the mark is skipped, a test can be replaced by its service, or the same all-known action can be copied when there is no test. The early outcome is averaged outside the optimized value. The argument does not reveal any new outcome prematurely.
5. `Threshold.lean` exchanges each selected known service for a fresh test. For encoded residual $j<k$ and $r\le m-1$ original tests, the cutoff leaves $n-(r+1)\ge j(m-1)$ tests on the early side. The resulting equality `cutoff` holds for every positive finite horizon.
6. `Policies.lean` proves horizon stability for allowed policies and for the minimum. In particular, it compares different minimizers via their values without assuming they select the same action. The state-dependent choice of a sufficient horizon below the cutoff is legitimate because every successor has smaller work. The constructed policy uses only the current state, attains the stabilized value, and is compared against every allowed policy. This step justifies interpreting the bounded recursion as expected makespan.
7. `Resolution.lean` supplies the proved `cutoff` to `conclude` and declares `Turnpike.resolution : Turnpike.Claim`. The cutoff is discharged in the final theorem. For each $m>2$, $k>0$ and real $p\in[0,1]$, this theorem includes stability for all allowed policies and the existence of one allowed policy satisfying the cutoff and optimality simultaneously in all valid states.

The paper also proves the two-machine case, the sharper cutoff involving the maximum observed residual, LAT in every state when $k=1$, uniform sharpness for $k\ge2$, and the table bound. These additional conclusions are outside the exported claim. The final scope paragraph correctly limits its Lean assertion to the original cutoff for $m>2$. The separate problem of lengths $1<a<b$ remains outside both arguments.

**Verification boundary.** I reviewed the Lean source. I found no admissions, added axioms or unproved cutoff premise in the final theorem. The supplied directory had no pinned Lean build environment, export or replay log. I did not run a Lean build, inspect the output of the axiom command, or replay an export. Those checks require separate evidence in the verification record. This review makes no additional priority claim.

## Revised manuscript and example

The abstract now specifies uniform sharpness over probabilities. The proof of the table bound distinguishes decision counts, exact comparisons, and the storage of the current state. The text distinguishes the nonpreemptive exponential comparison and clarifies that both common tests can have arbitrary outcomes. The mathematical proof and its scope remain sound.

I checked the new illustration independently by simulating the second slot and all subsequent longest-remaining assignments for each possible pair of counts. For each first-slot test count $r$ and each number $a$ of first-slot long jobs, these are the continuation times in increasing order of $b$, the number of long untested jobs. They equal the full-information lower bound at the start of slot two for every pair.

| $r$ | $a$ | Times by $b$ | Conditional expected time |
| --- | --- | --- | --- |
| 2 | 0 | 1, 3, 3 | $19/9$ |
| 2 | 1 | 2, 3, 3 | $23/9$ |
| 2 | 2 | 3, 3, 4 | $28/9$ |
| 3 | 0 | 2, 3 | $7/3$ |
| 3 | 1 | 2, 3 | $7/3$ |
| 3 | 2 | 3, 3 | $3$ |
| 3 | 3 | 3, 4 | $10/3$ |

The two counts have independent binomial laws with long probability $1/3$ and sizes $r$ and $4-r$. Adding slot one gives $277/81$ for two tests and $95/27$ for three, hence a loss of $8/81$. I also reran `python3 verify.py`. The counts match the earlier report, including 36,080 states, 239,015 actions and 42,705 comparisons.

I rebuilt the revised anonymous copy with Tectonic 0.17.0 using `tectonic --only-cached --keep-logs --outdir revision anonymous.tex` and inspected all six rendered pages. The numerical table, proofs and references are legible. I saw no unresolved references or clipped text. One underfull box in the bibliography was harmless. The opening motivation, labeled cases and worked example are adequate for a graduate reader.

Two optional edits remain. In the example, “In slot two” would remove a momentary ambiguity in “In the next slot.” The McNaughton reference still links to Crossref metadata. A [reader-facing DOI link](https://doi.org/10.1287/mnsc.6.1.1) may be preferable when accessible. Neither point affects the result.

## SHA-256 digests

| Reviewed input | SHA-256 |
| --- | --- |
| `Bellman.lean` | `d4e12436787419c404cd585160612c8c106a40af2c425d24062ab53868b5afc7` |
| `Dynamics.lean` | `ab430b44f0493ae78c25b633f18adb8326ed4a0b1721b4579292b6aca5d1d667` |
| `Exchange.lean` | `382d6ff130bafb25e3c37bbcc9545d2cf193864789f4383bb6e2aeaf5bce8420` |
| `Expectation.lean` | `d2d9c8eb747447e90544bdf4e73e5f9e9f10f190c20d3071c5918a754b244607` |
| `Policies.lean` | `4d745c247c2f9279d19a262e153bed22f08251fb9575b431b55113513801538d` |
| `Resolution.lean` | `e5a888aef8f78be51b2b253e3ad579a97afb9d5e2658c6a08e8eddb49ea0af21` |
| `Threshold.lean` | `c73f0a154c6f87b98875b014f5462b8adb7771548cabb9d91a08558d461b283f` |
| `TurnpikeClaim.lean` | `b8033e3c9ee0f50389d569b6756932518b157f76eb2160afd0ddee4eed99f4b9` |
| `Underload.lean` | `365e9d5262c288616b0deb107efca0ff026a55f0bbf26b0b168622615fec82b2` |
| `anonymous.tex` | `b240e6fd420bc992e16d960a894d3818c3f448af7f6748bb21d881b63cb908d9` |
| `verify.py` | `3a44a30ca1f71ffdb1a3a28f4c0c03ae8644e5279dee8d2782f263333ace3557` |
| `Two-Atom.pdf` | `36b1fd92f14200b13cd9437846b77fa7065491b9cda0bdfe32dad24ed6ab96be` |

---

## Earlier review of the proposed proof and its statement

The review below predates the revised example and completed Lean proof. The follow-up above and the [verification record](verification.md) supersede its qualifications about coverage.


29 December 2026 UTC. Independent agent-assisted mathematical and readability review. I received an anonymous manuscript, a Python checker and a proposed Lean specification. I did not consult the project repository, other reviews or the proof developers. I read the mathematical argument independently of any formal proof.

**Judgment.** The mathematical argument settles the exact first conjecture in §4 of Borst, Bruno, Coffman and Phillips in the authors' discrete model. I find no substantive gap. The residual-dependent improvement, the case of unit tails, the stated sharpness and the finite decision table also pass. The proposed Lean statement captures the original conjecture. The supplied file contains a definition of that proposition only. No Lean proof, build, axiom audit, export or independent kernel replay was available for review.

## Source and scope

I checked the [authors' manuscript, §4, printed p. 11, PDF page 12](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12) against §§1–2 on printed pp. 1–4 and the two-machine result on pp. 6–7. The [journal record](https://doi.org/10.1017/S0269964800004708) is *Probability in the Engineering and Informational Sciences* **11** (1997), 95–105. The page numbers used here refer to the freely accessible author copy. I verified the journal metadata but did not compare the typeset journal text.

The source takes independent samples of one law with short probability $p$, integer decision times, preemption, and observation of accrued service and completion. In the extension to $m$ identical machines, assignments use as many distinct unfinished jobs as possible up to $m$. The state counts ages. Replacing age $i>0$ by residual $k+1-i$ is a bijection of states, with age zero counted separately. One policy must minimize expected makespan from every state. The first conjecture asks for the least-accrued-time decision whenever $m>2$ and $n_0\ge k(m-1)+1$. This threshold is at least $m$, so the action starts exactly $m$ jobs. Optimal continuation is allowed. Neither uniqueness nor unconditional priority for fresh jobs below the threshold is required.

The two-machine action and the idea of moving a test forward are already in Lemmas 3.3–3.4 of the source. The manuscript credits them. The new step relative to that source is the value comparison with a marked residual and a count of available tests, which works with several simultaneous tests. The authors' two-machine theorem for the entire policy from a fresh batch should be distinguished from their Lemma 3.4 for a single decision in an arbitrary state. The separate question for $1<a<b$ is outside the proof. The [uniform-processor comparison](https://doi.org/10.2307/1427379) concerns nonpreemptive exponential jobs. The [monotone-hazard result](https://doi.org/10.2307/3213926) does not address the general hazard sequence here. These comparisons and the source support the stated scope. This blind review does not establish worldwide priority.

## Mathematical audit

1. **Bellman values.** A test consumes a unit and leaves at most $k$ residual units. Each known service consumes exactly one. Thus $H$ falls by at least the number served, positive outside the empty state. There are finitely many legal count actions at each state. Untested lengths retain their independent laws. Induction therefore gives both the value and a single policy by selecting a minimizer at each state. Equal residuals need no permanent labels.

2. **Lemma 2.** I checked the direction of the inequality, including the expectation *outside* the optimal left continuation. If the right system has fewer than $m$ jobs, $j=0$. The left has at most $m$. Splitting a job of length $1+Y$ into lengths $1$ and $Y$ cannot increase the maximum in that case. In a full right action serving the marked job, $r\le m-1$ gives $n-r>(j-1)(m-1)\ge0$, so all $r$ tests exist on the left too. The new tails are independent of the earlier outcome. After conditioning on those tails the same comparison applies at smaller right rank with mark $j-1$. If the mark is skipped and $r>0$, the left serves its mark and takes $r-1$ tests. The mark then agrees with the right one, including when $j=0$, and the early outcome completes the independent batch of size $r$. If both the mark and tests are skipped, copying the action decreases the weight in the common multiset by $m$. The alternatives exhaust the possibilities. Each displayed action is feasible before seeing new outcomes. If two labeled descriptions coincide as a multiset, each action still gives an upper bound on the same optimal value. The final policy need not remember the labels.

3. **Theorem 1.** When $D$ is nonempty, $n>d(m-1)$ implies $n\ge m$. A minimizing action with $r<m$ tests then serves some residual $h$. Conditional on the original tests, the two continuation states have exactly the form of Lemma 2 with mark $h-1$ and fresh count $n-r>(d-1)(m-1)\ge(h-1)(m-1)$. The exchanged action is chosen before conditioning. It cannot improve strictly on the minimum, hence is minimizing too. Iterating adds one test each time. With empty $D$ the action is forced. For $k=1$ and $r<n<m$, the same argument uses $j=0$ and all remaining known jobs tie. No strict probability assumption enters the theorem.

4. **Proposition 3.** At equality $n=k(m-1)$, $k\ge2$ gives $n\ge m$. Testing $m$ in the first slot uses every machine and gives the known job no service in that slot, forcing makespan at least $k+1$. Giving that job priority finishes in $k$ on the all-short path. In general the total work is at most $B=(k+1)n+k$. The stated union bound yields an expectation at most $k+1/2$ at the chosen probability. Exactly one long job in the forced first batch from $n+m$ jobs has positive probability and gives this state. This is sharpness of the uniform threshold, allowing $p$ to depend on $m,k$.

5. **Lemma 4 and Proposition 5.** At the known-length lower bound $L>0$, at most $m$ jobs can have length $L$. Serving the longest drops the maximum below $L$ and leaves work at most $m(L-1)$, including when fewer than $m$ jobs remain. With initial known work at least $mk$, the full test slots preserve that work. At most $m-1$ known units are used in a final mixed slot, with enough known jobs to fill it. The residual workload thus exceeds $m(k-1)$ and its ceiling bound dominates every residual. Adding back the full slots attains the realized workload bound. This includes $n=0$ and a zero remainder modulo $m$. Inside the proposed table, fresh counts never increase. Each successor either has a direct value from the workload formula or is a lower-rank table entry. Switching to a different optimal continuation after leaving the high-work region preserves expected optimality. The pathwise guarantee applies when LAT is followed throughout as stated.

## Checker and example

I ran `python3 verify.py` with Python 3.13.5 and assertions enabled. The counts were 36,080 parameterized nonempty states, 239,015 actions, 5,840 turnpike checks, 2,160 unit-tail checks, 23,175 workload checks, 42,705 comparisons with 5,138 strict and eight sharpness checks. The loops use $m=2,3,4,5$, $k=1,2,3$, $p\in\lbrace 0,1/3,2/3,999/1000,1\rbrace$ and one through eleven jobs before adding a mark. The boundary checks use $p=999/1000$. The action generator exhausts legal age counts. The transition moves each served old job one age forward, discards finished jobs and inserts binomially many surviving tests at age one. The workload check compares the optimal expected value with the averaged lower bound. It does not directly test pathwise performance of LAT. These finite checks support the paper and are unnecessary to its proof.

I separately evaluated all 16 short/long patterns for the four fresh jobs in the printed checker example with $m=3$, $k=2$, $p=2/3$ and one residual of length two. After the first slot, test all remaining fresh jobs and fill the other places with the longest known jobs. Continue with longest remaining jobs. For every pattern this continuation attains the maximum of the largest remaining length and the rounded-up workload divided by three at the start of the second slot. Conditional on the number of long jobs in the first tests, in increasing order, the expected continuation times are

- $19/9,23/9,28/9$ after two tests and one known service,
- $7/3,7/3,3,10/3$ after three tests.

Adding the first slot and averaging gives $277/81$ and $95/27$ respectively, a strict loss of $8/81$ for LAT. Adding a fifth fresh job gives the manuscript's other example, with three tests remaining on the comparison side and one remaining unit on the marked job. At most two tests can coincide with that unit.

## Lean specification

The encoding uses one multiset element $k-i$ per positive age $i$. Thus encoded zero denotes a live job with one unit left. The function `mark` takes an actual residual length, so `serve` binding it to the encoded values decreases lengths by one and removes completed jobs. `valid` gives exactly the admissible residuals. `Legal` partitions all known jobs with multiplicity and forces the correct number of assignments. `batch` branches independently on each fresh test with the action fixed before observation. The recursion in `cost` charges one unit per nonempty slot. `work` equals $H$ because the cardinality restores each omitted unit. The first conjunct in `Turnpike.Claim` demands horizon stability for every allowed policy. The second requires one allowed policy for all valid states, the original cutoff, and comparison to every allowed policy, for all real probabilities in the closed unit interval, $m>2$ and $k>0$.

This is a faithful specification of the original first conjecture. Even a proof of `Turnpike.Claim` alone would leave the stronger residual cutoff, the global unit-tail rule, the two-machine case, sharpness and the table result outside that formal statement. I assessed the text of the specification only.

## Readability and minor suggestions

The opening explains the competing risks, the source of $m-1$ and the proof plan before introducing the rank. The numbered results and the three cases in Lemma 2 make the dependencies accessible to a graduate reader. The example explains the strict inequality at the boundary. I compiled the anonymous copy with Tectonic 0.17.0 using `tectonic --only-cached --keep-logs anonymous.tex` and inspected all six rendered pages. The one underfull box in reference 2 was harmless. I saw no clipped material or unresolved cross-references.

I recommend these small clarifications, none of which changes the proof.

- In the abstract, specify that sharpness is uniform over $p$. The proposition already has the right quantifiers.
- In Proposition 5, clarify that the table counts decisions. Constructing it for arbitrary real $p$ presupposes exact comparisons of the finitely many action costs. Rational $p$ allows rational arithmetic. No bound on storage for an unbounded job counter follows.
- In the example, “any combination of outcomes of the two common tests” would be more precise than “either outcome.” The fractions above could illustrate the loss at equality.
- The McNaughton reference links to Crossref JSON. A reader-facing [DOI link](https://doi.org/10.1287/mnsc.6.1.1) would improve navigation. The analogy in §5 could explicitly say “nonpreemptive” for the exponential model.

## Reviewed inputs

SHA-256 values from `shasum -a 256` on the exact supplied files and the Columbia copy.

| File | SHA-256 |
| --- | --- |
| `anonymous.tex` | `3a149a9141710d98c75d5b7613db858834dc81b42778a5fcf5263964a6d9fa31` |
| `verify.py` | `3a44a30ca1f71ffdb1a3a28f4c0c03ae8644e5279dee8d2782f263333ace3557` |
| `TurnpikeClaim.lean` | `b8033e3c9ee0f50389d569b6756932518b157f76eb2160afd0ddee4eed99f4b9` |
| `Two-Atom.pdf` | `36b1fd92f14200b13cd9437846b77fa7065491b9cda0bdfe32dad24ed6ab96be` |
