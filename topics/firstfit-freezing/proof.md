# An upper bound for reassignments with frozen slots

**Theorem.** Suppose a finite sequence of unit jobs with arbitrary finite feasible slot sets results in $m$ acceptances. Previously accepted jobs stay scheduled. Feasible sets of old jobs may shrink between arrivals, provided the current assignment remains feasible. At each acceptance use a shortest augmenting path, with any rule for ties. For every integer $L\ge 0$ with $2^L\ge m$, the total number of reassignments is at most $mL(L+1)$.

The same bound holds even if an adversary presents an arbitrary feasible assignment of the accepted jobs just before each arrival. As in malicious matching, count only the reassignments required by the augmentation.

**Reduction to the theorem.** In the over-time model of Abels, Anapolska and Büsing retain every accepted job in the graph. Once its slot freezes, reduce that job's feasible set to its assigned singleton. Remove slots at or before the current time from all movable jobs' feasible sets. The current assignment remains feasible and old sets only shrink. The new job can use only future slots. Frozen jobs and expired empty slots are now unreachable from a new job. The possible augmenting paths are exactly those of Algorithm 1. Rejected jobs are discarded. This covers both BMT and ICBMT, including the earliest-terminal-slot requirement. With $m\le n$ and $L=\lceil\log_2 n\rceil$ for $n\ge1$ the total is $O(n\log^2 n)$.

**Minimum changes and augmenting paths.** Let $M$ be the current assignment on $J$, and $M'$ any feasible assignment on $J\cup\lbrace v\rbrace$. Start at $v$, follow its $M'$ edge to a slot, and, if that slot is occupied under $M$, follow the old edge back to its owner. Continue in the same way. No slot can be the first repeated vertex by injectivity of $M'$. No job can be the first repeated vertex since $v$ has no $M$ edge and each old job can be entered only from its unique old slot. Thus the process ends at a free slot. Every old job on this path changes its assignment under $M'$. Conversely, moving along an augmenting path from the free end changes exactly the old jobs on the path. It follows both that an extension exists exactly when a path exists and that the minimum Hamming distance on the old jobs is the cost of a shortest augmenting path.

**Idea.** At each path length scale, measure how tightly a subset of jobs competes for its slots. Shrinking neighborhoods only increases this measure of competition. An arrival that can leave the most congested region has a short path by expansion. A job confined inside that region increases the measure by a known amount. Feasibility limits the sum of those increases.

**Lemma 1 (growth outside a maximizing subset).** Fix an integer $k\ge1$. For a set of jobs $X$ let $N(X)$ be its union of feasible slots. On the currently accepted job set $J$ define

$$
\Phi_k=\max_{X\subseteq J}\bigl((k+1)|X|-k|N(X)|\bigr).
$$

Take any maximizer $X$. Every $Y\subseteq J\setminus X$ satisfies

$$
k|N(Y)\setminus N(X)|\ge (k+1)|Y|.
$$

Indeed compare the values on $X\cup Y$ and $X$, using disjointness on the job side and counting only the new neighbors. Also $0\le \Phi_k\le |J|$ because the empty set is available and a feasible assignment gives $|N(X)|\ge |X|$.

**Lemma 2 (short augmentations away from the maximizing subset).** Before an acceptance, fix a maximizer $X$ and write $U=N(X)$. If the incoming job has a feasible slot outside $U$, there is an augmenting path reassigning at most $kL$ old jobs.

*Proof.* Let $S_0$ be the incoming job's feasible slots outside $U$. Given $S_i$ with no free slot, let $Y_i$ be the current owners of its slots and put $S_{i+1}=N(Y_i)\setminus U$. Every owner belongs to $J\setminus X$ and $|Y_i|=|S_i|$. Each $S_{i+1}$ contains $S_i$ because an owner can always keep its assigned slot. By Lemma 1,

$$
|S_{i+1}|\ge(1+1/k)|S_i|.
$$

Every slot in $S_i$ can be reached by an alternating path from the incoming job with at most $i$ old jobs. This holds at $i=0$. To reach a new slot in $S_{i+1}\setminus S_i$, choose a job in $Y_i$ that can use it. Follow a path to this job's current slot, then follow the matched edge to the job and its unmatched edge to the new slot. The path to its current slot uses only slots from $S_i$. Its last slot has not been visited before, so its owner, entered only via that slot, has not been visited either. Thus the extension is a path.

If all sets through $S_{kL}$ contained only occupied slots, Bernoulli's inequality would give

$$
|S_{kL}|\ge \bigl((1+1/k)^k\bigr)^L\ge 2^L\ge m.
$$

At most $m-1$ jobs have been accepted before this acceptance. This contradiction gives a free slot, as required.

**Lemma 3 (long arrivals).** For each $k\ge1$ there are at most $m/(k+1)$ acceptances with more than $kL$ reassignments.

*Proof.* The potential starts at zero and never decreases. Shrinking old feasible sets can only increase each candidate value. On an acceptance, all old subsets remain available. If a shortest path costs more than $kL$, Lemma 2 implies that the new job's neighborhood is a subset of $N(X)$ for the pre-arrival maximizer. Add the job to $X$ without changing its neighborhood. This increases the candidate value by $k+1$. The final potential is at most $m$, proving the bound.

**Summation.** The result for $m\le1$ is immediate. Otherwise $L\ge1$. Each acceptance costing $r$ reassignments has $r\le m-1\le 2^L L$. Count the first $L$ moves, then the moves in the $L$ successive bands $(2^iL,2^{i+1}L]$, where $0\le i<L$. Lemma 3 bounds the total cost by

$$
mL+\sum_{i=0}^{L-1} 2^iL\thinspace \frac{m}{2^i+1}
\le mL+mL^2.
$$

The theorem is proved.

**Scope.** This answers the $O(n\log^2 n)$ question in §5 after Corollary 17 of the published article. It leaves open the tighter ordinary $O(n\log n)$ question. Theorem 1 of Baligács et al., arXiv:2608.22524v1, gives the matching order for the enlarged model allowing arbitrary pre-arrival assignments even without freezing. Their instance admits a perfect final matching, hence every prefix is matchable, and their symmetric-difference cost per augmentation is $2r+1$. The lower bound for an adversary replacing matchings does not apply to ordinary FirstFit.
