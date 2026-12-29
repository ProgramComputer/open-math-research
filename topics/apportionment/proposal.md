# Proposed disproof for six parties

Haris Aziz, Simon Mackenzie and Mashbat Suzuki ask in the [final paragraph of §6, p. 18](https://arxiv.org/pdf/2609.27956v1#page=18) whether threshold monotonicity can hold alongside house monotonicity. We impose the quota and exact expectations of §3.1 and the coalition axiom of [Definition 3.4, p. 7](https://arxiv.org/pdf/2609.27956v1#page=7). For house monotonicity, at any fixed votes there must be a coupling of each pair of consecutive house sizes in which no party loses a seat. This is the ex-post property discussed in §2. The conclusion concerns the four requirements together.

**Proposed theorem.** No randomized apportionment method satisfies these four requirements. The contradiction uses six parties with positive integer votes, five vote vectors of the same total, and four threshold comparisons involving three parties each. Appending zero-vote parties gives the same obstruction for every larger number of parties on the stated nonnegative domain.

## Why these profiles work

At a fixed house size, the first two parties should share one extra seat and so should the last two. Quota alone allows either pair to get none. The first step uses smaller houses to make these two exceptions rare. Now suppose party 3 gets an extra seat. Typically a party from each pair also does. For each possible triple we move one vote from the other member of the first pair to the chosen member of the last pair. The coalition of three is reinforced. But reaching the old threshold now requires the first three parties to exceed their joint quota. A smaller house again makes this unlikely.

## A bound from a smaller house

Let $X_h(S)$ denote the number of seats held by $S$ under a fixed vote vector $w$ of total $D$. Suppose its joint quota at size $H$ is an integer $Q$, and at size $H-t$ its individual lower quotas total $Q-t$. Then

$$
\Pr[X_H(S)>Q] \le \frac{t\sum_{i\notin S}w_i}{D}.
$$

Indeed, at every step the coalition can gain at most one seat, since the house gains one and outsiders lose none. Iterating the resulting upper-tail inequality gives

$$
\Pr[X_H(S)>Q]\le\Pr[X_{H-t}(S)>Q-t].
$$

By quota the integer $X_{H-t}(S)-(Q-t)$ is nonnegative. Its expectation bounds the last probability from above. Exact proportionality gives the displayed bound. This argument needs only the adjacent couplings, with no common randomness across vote profiles.

## The five profiles

Take $H=567$, $D=1134$ and

$$
v=(567,495,63,7,1,1).
$$

All quotas at $H$ are half-integers, with lower quotas $b=(283,247,31,3,0,0)$. Write $U_i=X_H(\{i\})-b_i$ at the base profile. Each $U_i$ is a zero-one variable of mean $1/2$.

For $a\in\{1,2\}$ and $r\in\{5,6\}$ write $w^{ar}=v-e_a+e_r$. Use $[j]=\{1,\ldots,j\}$. The four applications of the bound follow by multiplying the votes in $[j]$ by $(H-t)/D$ and taking floors.

| Votes | Coalition | $Q$ | $H-t$ | Individual lower quotas there | Bound times $D$ |
|---|---|---:|---:|---|---:|
| $v$ | $[2]$ | 531 | 566 | 283, 247 | 72 |
| $v$ | $[4]$ | 566 | 504 | 252, 220, 28, 3 | 126 |
| $w^{1r}$ | $[3]$ | 562 | 559 | 279, 244, 31 | 80 |
| $w^{2r}$ | $[3]$ | 562 | 558 | 279, 243, 31 | 90 |

Since $U_1+U_2$ takes values $0,1,2$ with mean one, its probabilities of zero and two are equal. The first row bounds both by $72/D$. If $U_5+U_6=0$, the first four parties have all 567 seats. The second row bounds this probability by $126/D$.

For each $a,r$, let $T=\{3-a,3,r\}$ and take the threshold $k=\sum_{i\in T}(b_i+1)$, which is 281 for $a=1$ and 317 for $a=2$. At $v$ the event $X_H(T)\ge k$ is exactly that all three are rounded up. Moving from $v$ to $w^{ar}$ raises the recipient's quota, lowers the outsider donor's quota and leaves all others fixed. Threshold monotonicity bounds the old probability by the new one.

At $w^{ar}$ the recipient has exactly one seat, and the donor has exactly $b_a$ seats. To reach $k$, parties $3-a$ and 3 must both attain their upper quotas. The first three then have $283+247+31+2=563$ seats. This exceeds their joint quota of 562. The last two rows therefore bound the old triple probabilities by $80/D$ for each recipient when $a=1$, and $90/D$ for each recipient when $a=2$.

Whenever $U_3=1$, either one of the outer pairs has neither member rounded up, or one of the four triples is rounded up. Thus

$$
\frac{567}{1134}=\Pr[U_3=1]
\le\frac{72+126+2\cdot80+2\cdot90}{1134}
=\frac{538}{1134},
$$

a contradiction.

## Verification and scope

Run `python3 check.py` with Python 3.9 or later. The script uses integer arithmetic to reconstruct the table and all coalition thresholds. It checks the covering implication over all 20 base allocations and the excess implication on every feasible modified allocation. The last line should display the contradictory inequality. The proof uses no solver, limit or rounding-method assumption. Independent review and Lean verification are pending. No classification for five or fewer parties is claimed. No priority claim.
