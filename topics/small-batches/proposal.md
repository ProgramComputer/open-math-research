# On a small-volume conjecture for batch scheduling

**Proposed disproof and sharp replacement.** The full independent review and formal verification are in progress. See [screening record](https://github.com/ProgramComputer/open-math-research/issues/899) for provenance.

## Original claim

Gregory Dobson and Ramakrishnan S. Nambimadom, *The Batch Loading and Scheduling Problem*, University of Rochester working paper QM 92-03, September 1992, [§4.1 pp. 14–15](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=16), [§6 p.23](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=25) and [Appendix p.30](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=32). They conjecture that the worst-case factor for greedy is $(k+4)/(k+1)$ for integer $k\ge2$ when no job exceeds $1/k$ of the available capacity. Section 6 uses a strict volume condition. The Appendix allows equality. We cover both.

Each job has a family, positive weight and positive volume. All jobs are ready at time zero. One machine handles batches in sequence. A batch contains jobs of the same family with total volume at most capacity. Every batch from family $f$ takes time $p_f>0$. The completion time of a job is that of its batch. We minimize the sum of weight times completion time, equivalent to the paper's mean weighted flow time. Within each family the algorithm sorts jobs by nonincreasing weight per volume, then places each in the first batch where it fits, opening a new batch if needed. It then sorts all batches by nonincreasing total weight per processing time. Let $G$ be its cost and $O$ be minimum cost.

## An integral counterexample

Use $k=7$, capacity $7001$, six families and unit processing times. Two families have scale $w=6$, and four have scale $w=1$. Each family consists of the following eight jobs.

| Number | Volume | Weight |
| ---: | ---: | ---: |
| 6 | 1000 | $1001w$ |
| 1 | 2 | $2w$ |
| 1 | 1000 | $999w$ |

Every volume is strictly less than $7001/7$. Greedy takes the rows in the displayed order by strictly decreasing densities. The first seven jobs fit and the eighth overflows by one unit. This gives the two batch weights $6008w,999w$. Alternatively, combine the seven large jobs and process the small one separately to obtain weights $7005w,2w$ with volumes $7000,2$. The sequences of weights in nonincreasing order are below. A superscript in parentheses denotes repetition.

$$
\begin{aligned}
G&:\quad36048^{(2)},6008^{(4)},5994^{(2)},999^{(4)},\\
C&:\quad42030^{(2)},7005^{(4)},12^{(2)},2^{(4)}.
\end{aligned}
$$

Ties do not affect these costs. Summing each weight times its position, starting at one, yields $G=348156$, $C=252444$. Thus $8G-11C=8364>0$. Since $O\le C$, this disproves the claimed bound of $11/8$. It only requires one feasible comparison schedule. The [checker](verify.py) starts with the 48 jobs, checks their sizes and verifies all first-fit, ordering, partition and cost calculations.

## The sharp factor

**Theorem.** For each integer $k\ge2$, the supremum of $G/O$ is

$$
1+\frac{2\sqrt{k-1}}{k}.
$$

This holds with either volume convention. For $k>2$ it is strictly above the proposed bound. Indeed, $4(k-1)(k+1)^2-9k^2=(k-2)(4k^2+3k+2)>0$. Thus even the order of decay of the proposed excess is wrong.

Write $a=(k-1)/k$, $b=1/k$ and normalize capacity to one. At first sight small volumes should make the packing loss proportional to $b$. However, each family may need an extra batch for a fraction $b$ of its weight. Those extra batches compete with all other families for time. We show this is the only loss needed in the analysis. The sharp constant comes from bounding this interaction between two lists of batches.

### 1. Comparison with split weights

Fix any feasible schedule. Write each batch of weight $w$ and duration $p$ as two fictitious batches of the **same duration $p$** with weights $aw$ and $bw$. Retain the family label. The two batches represent divisible fractions of each job.

**Lemma 1.** Greedy costs at most the optimally sequenced fictitious batches.

*Proof.* In each family the first $r$ greedy batches in creation order contain weight at least that of any $r$ fictitious batches of that family. If there are at most $r$ greedy batches, pad with zero weights and the assertion follows. Otherwise consider the first job that opened batch $r+1$. At that time the first $r$ batches each had load strictly greater than $1-1/k=a$. They contained the density-sorted prefix preceding this job. Any $r$ fictitious batches use at most $ra$ volume of fractions of the original jobs because $b\le a$, and neither fraction of any job is counted twice. Such a selection cannot weigh more than the prefix. Indeed, the selected volume outside the prefix is at most the unselected volume inside, where all densities are at least as large. Later additions to the greedy batches can only improve this bound. The same argument shows there are at most as many greedy as fictitious batches per family, since a longer list would place a prefix of volume strictly larger than the entire volume of the family.

Take the optimal ordering of the fictitious batches and replace the successive occurrences of each family by its greedy batches in creation order, padding with zero weights as necessary. Each slot keeps its duration. Thus every prefix of the resulting schedule has at least the original total weight, with equality for the complete list. The objective sums, over slots, duration times weight remaining before that slot. The replacement cannot increase it. Removing empty slots only helps. Sorting the greedy batches by weight per time also cannot increase the cost, since interchanging adjacent out-of-order batches of weights $w_i,w_j$ and times $p_i,p_j$ saves $p_iw_j-p_jw_i\ge0$. This proves the lemma.

### 2. Cost of the fictitious schedule

Let the comparison schedule be optimal and its batches have weights $w_i$, times $p_i$, and densities $d_i=w_i/p_i$. For a list sorted by nonincreasing density, each unordered pair of different batches contributes $\min(p_i w_j,p_jw_i)$ to the objective, in addition to the self terms $p_iw_i$. Define

$$
D(t)=\sum_{i:d_i\ge t}p_i,\qquad
S=\sum_i p_iw_i.
$$

Then $2O=S+\int_0^\infty D(t)^2\thinspace dt$ because the integral counts the self terms once and the unordered pair terms twice. The fictitious schedule has the same $S$ and its function becomes $D(t/a)+D(t/b)$. The two squared integrals add up to the original since $a+b=1$. The only increase in cost is the cross term

$$
\int_0^\infty D(t/a)D(t/b)\thinspace dt
\le \sqrt{ab}\int_0^\infty D(t)^2\thinspace dt
= \sqrt{ab}(2O-S).
$$

This follows by Cauchy–Schwarz and substitution in the two factors. Lemma 1 proves $G\le(1+2\sqrt{ab})O$. All integral identities here are finite sums of rectangle areas.

### 3. A family approaching equality

Use $n$ families with unit processing times. As in the construction in the original Appendix, force one nearly full batch followed by one delayed large job. The key change is the choice of scales. The cross-term estimate is tight when $D(t)$ resembles $1/\sqrt t$, because its dilations are proportional. We approximate this with weights $w_i=1/i^2$ for $1\le i\le n$ and one main batch per family.

Specifically, take an integer $B\ge3$, capacity $kB+1$ and the following jobs in family $i$.

| Number | Volume | Weight |
| ---: | ---: | ---: |
| $k-1$ | $B$ | $(B+1)w_i/(kB)$ |
| $1$ | $2$ | $2w_i/(kB)$ |
| $1$ | $B$ | $(B-1)w_i/(kB)$ |

All sizes obey the strict cap. Greedy processes the rows in this order within the family. The last job fails to fit by exactly one unit. In the feasible comparison schedule collect all $k$ large jobs of each family, then process each small job by itself. Sort both sets of batches by decreasing weight. At fixed $n$ as $B\to\infty$, the comparison batch weights tend to $w_i,0$ and the greedy batch weights tend to $aw_i,bw_i$. The optimal sequencing cost for any fixed collection of unit-time batches is continuous in their weights by the pair formula, which also handles any ties.

The limiting comparison cost is $H_n=\sum_{i=1}^n1/i$. The limiting greedy cost is $H_n+X_n$, where the interaction of the two lists is

$$
X_n=\sum_{i,j=1}^n\min(a/i^2,b/j^2).
$$

Put $s=\sqrt{a/b}\ge1$. For $j\le\lfloor n/s\rfloor$, the $\lfloor sj\rfloor$ terms with $i\le sj$ contribute $b/j^2$ each. For every $i\le n$ there are at least $i/s-1$ positive integers $j<i/s$, contributing $a/i^2$ each. These counts are disjoint, so, using $\sum_{i=1}^n1/i^2\le2$,

$$
X_n\ge bsH_{\lfloor n/s\rfloor}+(a/s)H_n-2.
$$

For fixed $k$ the difference $H_n-H_{\lfloor n/s\rfloor}$ stays bounded, and $bs=a/s=\sqrt{ab}$. Therefore $\liminf X_n/H_n\ge2\sqrt{ab}$. Since the feasible comparison upper-bounds $O$, the supremum of $G/O$ is at least $1+2\sqrt{ab}$. Combined with the upper bound this proves the theorem. The construction has rational data that can be scaled to integers without changing either objective ratio.

## A second test with smaller cap parameter

The [other checker](k3.py) uses the same template for $k=3$, capacity 3001, unit times, and scales $16,8,8,4,4,4,2,2,2,1$. Per family use two jobs of weight $1001w$ and volume 1000, one of weight $2w$ and volume 2, then one of weight $999w$ and volume 1000. Greedy gives 916344 and packing the large jobs together gives 523542. The difference $4G-7C$ is 582.
