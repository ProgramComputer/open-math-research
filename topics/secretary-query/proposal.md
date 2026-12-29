# A one-query secretary rule beating $1/e$ against an offline adversary

## Claim

Consider the single-choice SBOffAO1 model of Soto and Valdevenito, [*Secretary Problems with Interactive Ordinal Queries*, v1, §§2–2.2, pp. 5–7](https://arxiv.org/pdf/2609.19016v1#page=5). For every $n\ge1$, an ordinal algorithm with one count query immediately after sampling selects the maximum with probability at least $9197/25000=0.36788>1/e$ against every fixed preliminary order. This would disprove the [conjecture in §2.5.2, p. 12](https://arxiv.org/pdf/2609.19016v1#page=12). The exact optimal probability remains undetermined.

Write $x_1,\ldots,x_n$ in descending order of the distinct positive weights. These ranks are for analysis only. An adversary fixes a preliminary permutation before the random sample. The algorithm observes a uniform subset of its chosen size, then sees the remaining candidates in their induced order and may accept at most one irrevocably.

## Idea

Suppose the oracle says that six candidates beat the sample maximum. The strongest of those six could appear first or last. A candidate seen before the six, with weight between the top two sampled weights, hints at which extreme to favor. The adversary could position rank eight to suppress this signal. But the same order must then serve when eight candidates beat the threshold. If the best is last among eight and rank eight was too late to signal, rank eight must be a nonrecord before the best. This gives the algorithm a free retry. We use the two sample outcomes to compensate for each other's worst cases.

## Algorithm

Put $p=7/19$ and $q=12/19$. Draw the sample size from the binomial distribution with parameters $n,p$. Receiving a uniform subset of this size is equivalent to sampling ranks independently with probability $p$, since each specific subset of size $s$ has probability $p^s q^{n-s}$.

Query the count $r$ of unseen candidates heavier than the sample maximum, using threshold zero for an empty sample. The empty sample already determines $r=n$ without a query. A full sample gives zero without a query. Use fresh private randomness for every slot draw. Call these $r$ candidates high. Ignore all other candidates for acceptance. When $r=0$, accept none.

Normally select a uniform slot among the $r$ high arrivals, as in Algorithm 2 of the source. For $n\ge9$, change this rule in two cases. All slot numbers below count only high arrivals.

* If $r=6$, let $Y$ equal one if, **before the first high arrival**, some arrival had weight strictly between the highest and second-highest sampled weights. Use zero for the second threshold when only one element was sampled. Set $Y=0$ otherwise. The first high arrival is still under consideration when this bit becomes available. Draw a slot with probabilities given by the following six weights divided by 228, and accept that slot.

$$
(48-19Y,36,36,36,36,36+19Y).
$$

* If $r=8$, draw a slot with probabilities given by the following eight weights divided by 576.

$$
(57,85,85,85,85,85,85,9).
$$

Accept the chosen slot if it is a record, meaning that it beats every previous observation. Otherwise accept the eighth high arrival if still available.

The weights in each row are nonnegative and have the displayed total. The rules use comparisons, counts and private randomness. No sampled candidate is eligible for acceptance.

## The two corrections

For a fixed preliminary order, let $J_k$ be the position of $x_1$ in the induced order on the top $k$ ranks. On $r=k$ the high arrivals are precisely these ranks. Use the following indicators of properties of the fixed order.

* $I=[J_6=6]$ and $L=[J_6=1]$.
* $A=[J_8=8]$ and $B=[J_8=1]$.
* $C$ indicates that $x_8$ precedes all top six.
* $D=A(1-C)$.

In particular $A\le I$, $B\le L$, and $BC=0$. Let $\Delta_k$ denote the conditional change in success probability relative to drawing a uniform high slot when $r=k$.

**Six-slot estimate.** Write $z=\Pr(Y=1\mid r=6)$. Conditioning on $r=6$ leaves the sample bits of $x_8,x_9$ independent with their original probabilities, since $x_7$ is then the highest sampled candidate. If $x_8$ is sampled the signal is impossible. If $C=1$ and $x_8$ is unsampled, it gives the signal. If $C=0$ and $x_9$ is sampled, no signal is possible, since among ranks below seven only $x_8$ could lie above $x_9$, and it would be too late. Thus

$$
0\le z\le q,\qquad C=1\implies z=q,\qquad C=0\implies z\le q^2.
$$

Each uniform slot would have weight 38. Therefore

$$
228\Delta_6=-2+(12-19z)L+19zI
\ge -2+12pB+12(A-D).
$$

Indeed, both nonconstant terms are nonnegative. On $B=1$ the first contributes at least $12-19q^2=12p$. On $A-D=1$ the second contributes $19q=12$.

**Eight-slot estimate.** Before retries the change in success is $(13-28B-76A)/576$, since uniform slots have weight 72. A nonrecord cannot win, so retries never remove a success. When $D=1$, some top-six candidate appears before $x_8$ and the best appears last among the top eight. Thus $x_8$ occupies a slot from two to seven, is a nonrecord, and choosing it triggers a successful retry. This accounts for at least 85 extra units. Consequently

$$
576\Delta_8\ge 13-28B-76A+85D.
$$

**Uniform gain.** The probabilities of $r=6$ and $r=8$ are $pq^6$ and $pq^8$. The preliminary order is the same for both events. This is where the offline assumption is essential. Since $4332/228=19$ and $4332q^2/576=3$, the two estimates give

$$
\begin{aligned}
4332(\Delta_6+q^2\Delta_8)
&\ge19(-2+12pB+12A-12D)+3(13-28B-76A+85D)\\
&=1+27D\ge1.
\end{aligned}
$$

The gain in overall success is therefore at least $pq^6/4332$ for every $n\ge9$. The small changes to the six and eight rows were chosen to cancel both extreme-position terms $A,B$. The retry absorbs the residual term involving $D$.

## Checking the constant

The uniform-slot baseline has success

$$
b_n=p\sum_{k=1}^{n-1}\frac{q^k}{k}+\frac{q^n}{n},
$$

since $r=k<n$ requires missing the top $k$ and sampling the next, and $r=n$ means the sample is empty. The identity $b_n-b_{n+1}=q^{n+1}/(n(n+1))$ shows that the baseline decreases with $n$. For $1\le n\le8$, use $b_n\ge b_8>9197/25000$. For $n\ge9$ one has $b_n\ge p\sum_{k=1}^{22}q^k/k$, by monotonicity through $n=23$ and by term inclusion above that. Hence success is at least

$$
p\sum_{k=1}^{22}\frac{q^k}{k}+\frac{pq^6}{4332}>\frac{9197}{25000}.
$$

Both comparisons are finite rational inequalities. Finally $(9197/25000)\sum_{j=0}^8 1/j!>1$ gives the strict comparison with $1/e$. The exact checker in the manuscript package checks all constants exactly, the local order implications and the response to all legal signal bits on the top eight, with an adversarial lower tail.
