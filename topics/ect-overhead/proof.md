# Three widths defeat the proposed ECT limit

The proposed limit for scheduling parallel jobs with overhead is $30/13$. We give a lower bound $630/271$ along a subsequence, also with a machine-dependent additive constant, for all ties. The actual limit is not determined here.

Take unit overhead and $m=25n$ processors. The input consists of $25nq$ copies of the same ordered triple, with positive integers $n,q$. Write $A,B,C$ for requirements $(21n)^2,(17n)^2,(25n)^2$. Jobs can start at any nonnegative real time and use a fixed set of $k$ processors throughout a single interval. Compare ECT, which irrevocably minimizes the completion time of each new job given the earlier intervals, with a feasible offline schedule. Even allowing the insertion of a job into idle gaps gives the same lower bound.

We want the first two jobs to use enough processors that their idle processors are unattractive for the next job. The third job occupies all processors and lets us repeat the argument. For requirement $w^2$ the duration is

$$
w^2/k+k-1=2w-1+(w-k)^2/k.
$$

The unique minimizing width is $w$. For $1\le k\le h\le w$, duration is at least $w^2/h+h-1$, since the difference is $(h-k)(w^2-kh)/(kh)$.

**One period.** Assume earlier triples are complete by $T$ and no job of the three types can start before $T$ given those triples. Initially $T=0$. Starting at $T$, ECT runs $A$ on $21n$ processors for $42n-1$. During this job at most $4n$ processors are free. The duration for $B$ at this capacity or less is at least $(305/4)n-1$, more than $(42n-1)+(34n-1)=76n-2$. So $B$ must wait until $A$ finishes, then use $17n$ processors for $34n-1$.

If $C$ starts during $A$, it lasts at least $(641/4)n-1>126n-3$. If it starts during $B$, it lasts at least $(689/8)n-1>84n-2$ on the at most $8n$ free processors. Thus it starts at the end of $B$ and takes $50n-1$ on all processors. None of the choices depends on processor identities.

No future job of any of the three types fits in the gaps. Each requirement is at least $(17n)^2$. Starting during $A$ requires duration at least $(305/4)n-1>76n-2$. Starting during $B$ requires at least $(353/8)n-1>34n-1$. In either case the job would overlap the full $C$. Starting during $C$ is impossible. The induction continues with $T+126n-3$.

**Comparison.** Give each processor $q$ triples offline, executing them serially at width one. The makespan is $1355n^2q$ since $441+289+625=1355$. ECT takes $25nq(126n-3)$, giving a ratio at least

$$
\frac{3150n-75}{1355n} \longrightarrow \frac{630}{271}>\frac{30}{13}.
$$

For fixed $n$, increasing $q$ rules out any strictly smaller ratio with an arbitrary additive constant. In particular a bound of $58/25$ fails for every $n\ge12$, since $25(3150n-75)-58(1355n)=160n-1875>0$. This gives a uniform separation from the prediction for arbitrarily large processor counts.
