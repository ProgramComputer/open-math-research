# Independent blind review of the ECT counterexample

**Agent-assisted review, 29 December 2026.** I received the anonymous argument and the question with its primary sources. I had no role in developing or reviewing this argument previously. I recorded this mathematical judgment before reading any formal files or other assessments.

**Verdict.** The construction disproves the proposed limit $30/13$ for ECT, including the version that permits a finite additive constant for each processor count. I found no mathematical gap. It gives a lower bound of $630/271$ on the limit superior. Neither the existence of a limit nor its exact value follows.

## Claim checked

Richard A. Dutton and Weizhen Mao pose the question in the [2007 abstract](https://actapress.com/Abstract.aspx?paperId=31967). I compared the supplied paper byte for byte with [the authors' copy](https://www.cs.wm.edu/~wxmaox/C27.pdf). Sections 2 and 2.1 on pp. 2–3 specify independent jobs available at time zero, decisions in input order, and a processor count chosen to minimize each completion time. Section 3 excludes preemption. The objective is makespan. Section 2 allows an additive term depending on $m$. The lower bound in §4.1, Theorem 1, and §5 remains valid.

The earlier paper by Jessen T. Havill, Weizhen Mao and Vesselin Dimitrov already conjectures a [matching upper bound for multiples of three](https://www.cs.wm.edu/~wxmaox/C19.pdf#page=3) after Theorem 2 in §3 and describes the [asymptotic prediction](https://www.cs.wm.edu/~wxmaox/C19.pdf#page=4) in §6. Its §1 uses the ordinary worst-case ratio. The proposed family refutes both predictions.

## Reconstruction

I took $c=1$ and $m=25n$ for each positive integer $n$. For a job of size $w^2$, running on $k$ processors costs $(w-k)^2/k$ in extra duration above $2w-1$. Thus the width $w$ is unique when all processors are free. At any capacity $h<w$ the penalty is at least $(w-h)^2/h$ because the numerator decreases and denominator increases up to $w$.

Starting with a free system, $A$ runs for $42n-1$ at width $21n$. My comparisons for $B$ and $C$ are below. Each penalty exceeds even the longest wait from that interval to the proposed start.

| Candidate start | Maximum width | Minimum penalty | Longest wait |
| --- | ---: | ---: | ---: |
| $B$ during $A$ | $4n$ | $169n/4$ | $42n-1$ |
| $C$ during $A$ | $4n$ | $441n/4$ | $76n-2$ |
| $C$ during $B$ | $8n$ | $289n/8$ | $34n-1$ |

Consequently $B$ starts at the end of $A$ and runs for $34n-1$ on $17n$ processors. Then $C$ runs for $50n-1$ on all $25n$. At each boundary the proposed placement is legal under the next-available-time implementation in §2.1. The proof also excludes every earlier placement under the more permissive rule allowing insertion. The strict inequalities force the same times and widths for every choice of processor identities, even if the processor sets of $A$ and $B$ overlap as little as possible.

For repetition, the smallest requirement is $(17n)^2$. A later job starting during $A$ needs at least $305n/4-1>76n-2$ time. During $B$ it needs at least $353n/8-1>34n-1$. Either choice conflicts with $C$, which occupies the entire system. This excludes all earlier starts, including a start exactly at the change from $A$ to $B$. The next free boundary is $126n-3$ time units after the previous one.

With $25nq$ triples, give each processor $q$ triples serially at width one. Each occupies $1355n^2q$ time. This is optimal because every job consumes at least its requirement in processor-time. Dividing the total requirement by $25n$ gives this same makespan. The online makespan is $25nq(126n-3)$. For any $r<R_n=(3150n-75)/(1355n)$, the difference between online makespan and $r$ times optimum is $1355n^2q(R_n-r)$. With $n$ fixed this exceeds any given $b(25n)$ for sufficiently large $q$.

The bounds $R_n$ tend to $630/271>30/13$. They exceed $30/13$ exactly when $n\ge4$ and $58/25$ exactly when $n\ge12$. Restricting to $3\mid n$ preserves the limit. Even at $m=75$, $R_3=625/271$ exceeds the earlier proposed $(30m-36)/(13m-15)$ by $1/43360$.

As a separate arithmetic check, I enumerated all widths at zero and all earlier completion times for two consecutive triples at $n=1,\ldots,15,25,35,50$, using exact rational arithmetic. A feasible start between two consecutive completions can be advanced to the preceding completion or zero without adding any conflicts. I allowed the full count of idle processors at each instant, relaxing the processor-identity constraint. All 18 cases passed, including the earliest possible starts of all three job types after each triple. The proof for all $n,q$ is the argument above.

## Exposition of the anonymous outline

The short proof makes the main idea of ending a triple with a full-width job easy to follow. No lengthy computation is needed. I recommend stating the following points explicitly in the manuscript.

1. Give the two source locations and distinguish the conjectured upper bound from the proved lower bound. Explain that input order governs decisions and all release times are zero.
2. Introduce $n$ as a scale and $q$ as a repetition parameter. Write $A,B,C$ for jobs and use a different symbol for makespan. Explain the width choices by comparing the penalty for using idle processors with the wait to regain full capacity. The table above is one concise way to expose the small first margin.
3. Connect the availability-vector implementation to the wider set of insertion choices by observing that every proposed start is at a free boundary. Include the one-line processor-time lower bound and make the order of quantifiers on $n,q,b$ explicit.
4. Use a limit superior in the statement. The ratios for this family converge, while the worst-case ratio might have other subsequential behavior.

This first judgment concerns the mathematical argument alone. It does not certify a formalization, publication build or priority search.

# Second review of the ECT manuscript and formal statement

**Agent-assisted review, 29 December 2026.** I read the complete anonymous manuscript before inspecting the seven Lean files. My first judgment was already recorded independently of those files. I find the proof correct and the exposition suitable for publication. The formal statement supplies a sufficient counterexample to the proposed limit.

## Manuscript and reproducibility

The manuscript addresses my concerns about the outline. It credits the [2003 statement after Theorem 2](https://www.cs.wm.edu/~wxmaox/C19.pdf#page=3) and the [2007 abstract](https://actapress.com/Abstract.aspx?paperId=31967), separates the proved lower bounds from the proposed upper bounds and explains the role of the additive term. Its parameter choices follow from the waiting penalties. For instance, the choice $b=17$ gives the second idle capacity $8n$, and the choice $a=21$ then makes the first penalty exceed the wait by $n/4+1$. The three-row table, the worked calculation and the separate gap lemma make the proof easy to follow without a simulation. The distinction between job $C$ and makespan $L$ removes a possible notation conflict.

The free-boundary argument justifies the [availability-vector implementation in §2.1](https://www.cs.wm.edu/~wxmaox/C27.pdf#page=2). The offline processor-time inequality establishes exact optimality. The proof varies $q$ before taking $n$ large, as required for an additive constant depending on $25n$. The limit superior and the finite comparison at $m=75$ have the correct scope. I found no hidden step requiring a substantive change. An optional clarification is that a finite competitive factor exists at each $m$. Appending each job at width one is always an available comparison, so the online makespan is at most the sum of the requirements and hence at most $mL^*$.

I repeated my independent finite check using Python 3 and its standard library. Run `python3 check.py` in the directory containing the review script. The expected result is 18 scales passed. This check examines two triples at each scale. The proof of arbitrary repetition is mathematical.

## Formal scope

- `EctModel.lean` models a fixed positive scale through the hypotheses of the final theorem. Slots have nonnegative real starts and fixed nonempty processor sets inside a range of size $25n$. The finish formula has unit overhead. Pairwise compatibility permits endpoint contact and disjoint processor sets. The predicate `Fits` uses only prior triples and the correct earlier jobs of the current triple. Thus `Greedy` compares with every feasible insertion in input order. Only a finite prefix of the plan is used. The offline predicate imposes no temporal ordering between distinct independent jobs.
- `Duration.lean` and `Period.lean` derive the capacity constraint, unique optimal width, strict early-start exclusions and barrier against insertion. `Online.lean` supplies an actual greedy plan and forces every greedy plan to use the asserted starts and widths. The exact makespan is attained by the last job. This handles tie choices and rules out vacuous quantification over runs.
- `Offline.lean` assigns triple $i$ to processor $i\bmod(25n)$ in round $\lfloor i/(25n)\rfloor$. It establishes feasibility and the exact makespan of this schedule. The proof uses only this upper bound on the optimum.
- `Resolution.lean` proves `ECT.resolution` with the separately defined type `ECT.Claim` in `EctClaim.lean`. For every $n\ge12$ and every real $b$, some positive integer $q$ makes every greedy run exceed $58/25$ times the feasible offline makespan plus $b$. The first conjunct verifies $58/25>30/13$. Since $25n$ is unbounded, this uniform separation refutes the proposed convergence, including under the [earlier absolute ratio](https://www.cs.wm.edu/~wxmaox/C19.pdf#page=1). The exact formulas for all positive $n,q$ give the additional finite and asymptotic comparisons in the paper.

Lean checks the counterexample directly. The conversion to a statement about the infimum of competitive factors, the stronger limit-superior calculation, the $m=75$ comparison, the separate availability-vector interpretation and the optimality of the offline schedule are mathematical deductions in the manuscript. Its verification section accurately describes this division.

My Lean check was a source review. I queried two unfamiliar import paths. The coordinator confirmed successful local and clean remote builds on Lean 4.37.1, independent kernel checks with Nanoda and Lean4Lean, and an exact statement comparison. I did not rerun those checks or independently audit their logs.

The final text includes the suggested finite-factor observation. The anonymous drafts are superseded by the [paper](paper.pdf).
