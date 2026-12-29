# Why the proposed lists fail

Use [Problem 4.1, p. 138](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=138). The sample is a uniformly random six-subset of 37 sites and the threshold is $11/64$. An allocation giving $1/s$ to each of the first $s$ sites and zero elsewhere wins precisely when the number $j$ of sampled occupied sites satisfies $64j>11s$. Choosing the two parts of the sample independently of each other's identities gives the count

$$
W(s)=\sum_{j=0}^6 \mathbf{1}_{64j>11s}\binom{s}{j}\binom{37-s}{6-j}.
$$

As long as the required number of hits stays constant, extending the support cannot remove a winning sample. Thus the following right endpoints suffice. Each row comes from the displayed formula.

| Required hits | Support sizes | Wins at right endpoint |
|---|---|---|
| 1 | 1–5 | 1,418,592 |
| 2 | 6–11 | 1,370,974 |
| 3 | 12–17 | 1,363,536 |
| 4 | 18–23 | 1,377,838 |
| 5 | 24–29 | 1,425,060 |
| 6 | 30–34 | 1,344,904 |

No larger support wins. Also $W(28)=1{,}261{,}260$. So $s=29$ uniquely maximizes the count among uniform allocations. Its count is $8\binom{29}{5}+\binom{29}{6}$, whereas the best competing count is $\binom{37}{6}-\binom{32}{6}$.

By [Conjecture 4.5 and footnote 5](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=139), the four rounded terms at these parameters are the strict predecessors of $64/11,-32/21,384/11,800/21$, with odd parity for the second and fourth. They give $5,-3,34,37$. The nine constants are all at most 26. The remaining entries are 37 or have offsets $10,7,6,5,4,3$ from 37. Even adding the [earlier offsets](https://arxiv.org/pdf/1505.06984v2#page=5) of $9,12,13,15,18,21,24$ leaves out the winning offset eight.

Thus the feasible uniform allocation of size 29 beats every proposal. Establishing the best possible allocation over arbitrary real weights is unnecessary for the disproof. See [Theorem 1 of the paper](paper.pdf#page=2) for an infinite family.
