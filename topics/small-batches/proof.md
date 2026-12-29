# Why the small-volume estimate fails

[Proposition 2](paper.pdf#page=2) and the [formal proof](lean/Resolution.lean) give two counterexamples to the [1992 conjecture](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=32). One suffices.

Take $k=7$ and capacity $7001$. Give two families scale $w=6$ and four families scale $w=1$. Each family has six jobs of volume 1000 and weight $1001w$, one of volume 2 and weight $2w$, and one of volume 1000 and weight $999w$. All batch times are one. Every volume is strictly below $7001/7$.

The three densities are $1.001w$, $w$ and $0.999w$. First fit in decreasing density packs the first seven jobs together. The last would take the volume to 7002 and needs another batch. The greedy weights are $6008w$ and $999w$. Putting all large jobs together and the small job by itself gives weights $7005w$ and $2w$. Both plans run batches in decreasing weight order.

| Schedule | Weights by position | Total weighted completion time |
|---|---|---:|
| Greedy | 36048 twice, 6008 four times, 5994 twice, 999 four times | 348156 |
| Comparison | 42030 twice, 7005 four times, 12 twice, 2 four times | 252444 |

Each total is the sum of position times weight starting at position one. Thus the greedy cost $G$ and the comparison cost $C$ satisfy

$$
8G-11C=8364>0.
$$

The optimum is at most $C$, so the proposed factor $11/8$ fails. The job order among identical jobs and the batch order among ties leave the totals unchanged. The [other example](k3.py) takes $k=3$ with ten families and yields $4G-7C=582$.

## Why the loss has a square root

Sections 3 and 4 of the [paper](paper.pdf#page=3) give the full sharpness proof. Put $a=(k-1)/k$ and $b=1/k$. Split each optimal batch into two fictitious batches of its original duration with weight fractions $a,b$. Before a new greedy batch opens, each earlier batch of that family is more than an $a$ fraction full. A density prefix argument shows that the greedy cost cannot exceed the cost of this split schedule when optimally sequenced.

For the optimal schedule let $D(t)$ sum the durations of batches whose weight per time is at least $t$. The interaction of the two split lists costs

$$
\int_0^\infty D(t/a)D(t/b)\thinspace dt.
$$

Cauchy–Schwarz bounds this by $\sqrt{ab}$ times the integral of $D^2$, itself at most twice the optimum. To approach equality, one wants the two dilations nearly proportional over a long interval. Family scales $1/i^2$ make the count above a threshold behave like $1/\sqrt{t}$. Taking the large job volumes to infinity first, then letting the number of families grow, gives the matching lower bound.
