# A finite gap for online total completion time with extra machines

## Question and result

See [Epstein and van Stee, §4.2 immediately after Theorem 9, and §5, printed p. 17](https://math.haifa.ac.il/lea/flow.pdf#page=17). Can a fixed number of unit-speed machines online attain competitive ratio one for total completion time against a single unit-speed machine offline? The answer below concerns the finite-threshold question. No matching rate is asserted.

Jobs with release times $r_j\ge0$ and processing times $p_j>0$ are revealed at release, including their processing times. Each job runs continuously on one machine from some $s_j\ge r_j$ to $C_j=s_j+p_j$. Occupation intervals are half-open. An online scheduler may idle and defer assignment. Two inputs with the same public parameters and identical jobs released strictly before time $t$ must give identical laws for all starts strictly before $t$, including job identities. This weak nonanticipation condition holds, for example, by using the same random tape in both runs. Either an algorithm completes all jobs almost surely or its expected cost is infinite on some input.

**Theorem.** Fix a positive integer $m$. Define

$$
N_{-1}=1,\qquad N_i=256N_{i-1}^5,\qquad p_i=N_i^{-2}\quad (-1\le i\le m),
\qquad n=2N_m,
$$

where the recurrence starts at $i=0$. For every online scheduler with $m$ machines, even randomized, some fixed input of $n$ jobs has

$$
\mathbb E\sum_j C_j  > \left(1+\frac1n\right)B,
$$

where $B$ is the minimum total completion time on one machine. All inputs used have rational data, minimum size $n^{-2}$ and maximum size $256^{-2}$. The algorithm may know all three parameters $n,p_{\min},p_{\max}$, and even the finite family of possible inputs, in advance. No input depends on realized random choices.

## The family

At stage $0$ release $N_0=256$ jobs of length $p_0$ at time $r_0=0$. At any stage $i$ the current batch consists of $N_i$ jobs of length $p_i$ released at $r_i$. At that node one can stop. To stop, include the batches through $i$ and release exactly $n-\sum_{j=0}^iN_j$ more jobs, each of length $n^{-2}$, at time $2$. Alternatively if $i<m$, release batch $i+1$ at one of the times

$$
r_i+k p_i/4,\qquad 1\le k\le K_i=\frac{p_{i-1}}{2p_i}.
$$

These times are right endpoints of bins of width $p_i/4$ partitioning $[r_i,r_i+p_{i-1}/8)$. Each $K_i$ is a positive integer since $N_i/N_{i-1}$ is an even integer. Label each batch consistently across all descendants. This defines a finite family independently of the algorithm.

Since $N_i\ge 2N_{i-1}$, each prefix uses strictly fewer than $2N_i\le n$ jobs and there is always padding. The upper endpoints $r_i+p_{i-1}/8$ are at most $\sum_{j=-1}^{i-1}p_j/8\le1/6$. The total workload of the real batches is at most $\sum_{j=0}^i1/N_j\le2/256$. In particular all real releases occur before time $1$.

## An explicit comparison schedule

For a stop input at stage $i$, wait until $r_i$ and process the real batches on a single machine, newest first. They finish before time $2$. Process the padding starting at $2$. Every completion time is at most $3$. Write $R$ for the sum of all release dates and let $F$ denote total flow time, the sum of completion times minus $R$. The newest batch contributes at most $N_i^2 p_i=1$ to this schedule's $F$, the padding contributes at most $n^2n^{-2}=1$, and there are at most $2N_{i-1}$ older jobs contributing at most $2$ each. This bound for older jobs also holds at $i=0$, when there are none. This gives two bounds.

$$
B\le R+6N_{i-1},\qquad B\le3n.
$$

It suffices to find a stop input with expected online flow at least $16N_{i-1}$. The expected total completion time then exceeds $B$ by at least $10N_{i-1}\ge 10$, which exceeds $B/n$.

## Forcing overlap

We follow a path in the finite family using only probabilities. Upon reaching stage $i$, define event $E_i$ on the corresponding stop input by requiring that for every $j<i$ some job of batch $j$ started in the bin $[r_{j+1}-p_j/4,r_{j+1})$. We maintain $\Pr(E_i)\ge p_{i-1}$. Initially $E_0$ is certain and $p_{-1}=1$.

On $E_i$ all these $i$ distinct jobs are still running throughout $[r_i,r_i+p_{i-1}/8)$. Indeed for any $j<i$, each chosen job runs until at least $r_{j+1}+3p_j/4$. Meanwhile

$$
r_i+p_{i-1}/8-r_{j+1}\le \sum_{a=j}^{i-1}p_a/8\le p_j/6,
$$

using $p_{a+1}\le p_a/4$. Hence at stage $m$ all machines are occupied throughout the window on $E_m$.

Let $D_i$ mean that no job of the newest batch starts before $r_i+p_{i-1}/8$. If $\Pr(D_i)\ge p_{i-1}/2$, the expected online flow is at least

$$
\Pr(D_i)N_i p_{i-1}/8\ge N_i p_{i-1}^2/16=16N_{i-1},
$$

which suffices. This case is compulsory at $i=m$ by the overlap just proved.

Otherwise $i<m$ and $\Pr(E_i\setminus D_i)>p_{i-1}/2$. On this event a job from batch $i$ starts in at least one of the $K_i$ bins. By the union bound some fixed bin contains such a start jointly with $E_i$ with probability greater than $p_{i-1}/(2K_i)=p_i$. Choose its right endpoint as $r_{i+1}$. All starts used in this event are strictly earlier than that endpoint. The next stop input agrees on releases strictly before that time. Thus nonanticipation proves $\Pr(E_{i+1})\ge p_i$ on the next input. The induction must stop successfully by stage $m$.

## Scope and relation to previous results

The earlier deterministic flow-time lower bound in §3, Theorem 3 of the cited manuscript already excludes an algorithm satisfying the pointwise inequality of ratio one, since the release sum cancels from that inequality. A multiplicative lower bound for flow time does not by itself give the same multiplicative lower bound for completion time, and the construction there responds to actual job starts. The finite family above directly gives a uniform positive gap and includes oblivious inputs for randomized schedulers. The method does not determine the optimal decay rate of the gap.

For this guide we use measurable random histories. See the [full proof](paper.pdf) for the outer measure formulation under a common seed and the fixed distribution.
