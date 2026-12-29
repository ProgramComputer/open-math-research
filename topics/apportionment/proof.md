# Threshold and house monotonicity conflict in proportional randomized apportionment

**ProgramComputer · 29 December 2026**

Haris Aziz, Simon Mackenzie and Mashbat Suzuki ask in the [final paragraph of §6, p. 18](https://arxiv.org/pdf/2609.27956v1#page=18) whether threshold monotonicity can hold alongside house monotonicity. The final sentence names only the two monotonicities. We use [Definition 3.4, p. 7](https://arxiv.org/pdf/2609.27956v1#page=7) for thresholds and retain quota and exact expectations from §3.1. If both proportionality restrictions are dropped, a rule that gives every seat to the same fixed party satisfies both monotonicities.

Our source for the question is [arXiv:2609.27956v1, 24 August 2026](https://arxiv.org/abs/2609.27956v1). Its printed and PDF page numbers agree. [Section 2, pp. 3–4](https://arxiv.org/pdf/2609.27956v1#page=3) discusses the no-loss interpretation of house monotonicity. [Gölz, Peters and Procaccia, §2, p. 8](https://arxiv.org/pdf/2202.11061v2#page=8) draw one deterministic rule respecting house monotonicity across inputs. Evaluating the same draw at consecutive house sizes gives the coupling we need. [Correa and coauthors, Definition 4.1, printed p. 18, PDF p. 19](https://arxiv.org/pdf/2405.03687v1#page=19) introduced threshold monotonicity. Aziz, Mackenzie and Suzuki [proved it for Sampford apportionment](https://arxiv.org/pdf/2609.27956v1#page=7). The present question concerns compatibility across house sizes.

**Theorem 1.** No randomized apportionment method for six parties satisfies all four requirements below. The contradiction uses six parties with positive integer votes, five vote vectors of the same total, and four threshold comparisons involving three parties each. Appending zero-vote parties gives the same obstruction for every larger number of parties on the stated nonnegative domain.

## Requirements and proof strategy

Let $w$ be a nonnegative vote vector with positive total. At positive house size $h$, write $X_i(w,h)$ for the nonnegative integer seat count of party $i$ at votes $w$, and $X_h^w(S)$ for the sum over coalition $S$. The standard quota is $q_i(w,h)=h w_i/\sum_j w_j$.

1. The seat counts sum to $h$. Quota gives each party the floor or ceiling of $q_i(w,h)$.
2. Ex-ante proportionality gives $\mathbb E X_i(w,h)=q_i(w,h)$.
3. For each profile and each pair of consecutive sizes, a coupling must leave every seat count weakly larger at the larger size.
4. If $q_i(w',h)\ge q_i(w,h)$ inside $S$ and $q_i(w',h)\le q_i(w,h)$ outside $S$, then $\Pr[X_h^{w'}(S)\ge k]\ge\Pr[X_h^w(S)\ge k]$ for every nonnegative integer $k$. Equality of some quotas is allowed.

In our example the first two parties expect one extra seat between them, as do the last two. Quota alone allows either pair to get none. The first step uses smaller houses to make these two exceptions rare. Now suppose party 3 gets an extra seat. Typically a party from each pair also does. For each possible triple we move one vote from the other member of the first pair to the chosen member of the last pair. The coalition of three is reinforced. But reaching the old threshold now requires the first three parties to exceed their joint quota. A smaller house again makes this unlikely.

## A bound from a smaller house

**Lemma 2.** Let $X_h(S)$ denote the number of seats held by $S$ under a fixed vote vector $w$ of total $D$. Take an integer $t$ with $1\le t<H$. Suppose the joint quota of $S$ at size $H$ is an integer $Q$, and at size $H-t$ the individual lower quotas in $S$ total $Q-t$. Then

$$
\Pr[X_H(S)>Q] \le \frac{t\sum_{i\notin S}w_i}{D}.
$$

Indeed, at every step the coalition can gain at most one seat, since the house gains one and outsiders lose none. Iterating the resulting upper-tail inequality gives

$$
\Pr[X_H(S)>Q]\le\Pr[X_{H-t}(S)>Q-t].
$$

By quota the integer $X_{H-t}(S)-(Q-t)$ is nonnegative. Its expectation bounds the last probability from above. Exact proportionality makes this expectation

$$
\frac{H-t}{D}\sum_{i\in S}w_i-(Q-t)
=\frac{t}{D}\sum_{i\notin S}w_i.
$$

This argument needs only the adjacent couplings, with no common randomness across vote profiles.

## The five profiles

Take $H=567$, $D=1134$ and

$$
v=(567,495,63,7,1,1).
$$

All quotas at $H$ are half-integers, with lower quotas $b=(283,247,31,3,0,0)$. Write $U_i=X_H(\lbrace i\rbrace )-b_i$ at the base profile. Each $U_i$ is a zero-one variable of mean $1/2$.

For $a\in\lbrace 1,2\rbrace$ and $r\in\lbrace 5,6\rbrace$ write $w^{ar}=v-e_a+e_r$, where $e_i$ is the unit vector in coordinate $i$. Use $[j]=\lbrace 1,\ldots,j\rbrace$. The four applications of the bound follow by multiplying the votes in $[j]$ by $(H-t)/D$ and taking floors.

| Votes | Coalition | $Q$ | $H-t$ | Individual lower quotas there | Bound times $D$ |
|---|---|---:|---:|---|---:|
| $v$ | $[2]$ | 531 | 566 | 283, 247 | 72 |
| $v$ | $[4]$ | 566 | 504 | 252, 220, 28, 3 | 126 |
| $w^{1r}$ | $[3]$ | 562 | 559 | 279, 244, 31 | 80 |
| $w^{2r}$ | $[3]$ | 562 | 558 | 279, 243, 31 | 90 |

For example, $504/1134=4/9$. The first three vote counts are multiples of nine, and party 4 has quota $28/9$ at size 504. The first four parties thus hold at least $252+220+28+3=503=566-63$ seats. Going back 63 seats costs only $126/D$ in the bound because the last two parties have just two votes.

**Lemma 3 (the two outer pairs).** Since $U_1+U_2$ takes values $0,1,2$ with mean one, its probabilities of zero and two are equal. The first row bounds both by $72/D$. If $U_5+U_6=0$, the first four parties have all 567 seats. The second row bounds this probability by $126/D$.

**Lemma 4 (four reinforced triples).** For each $a,r$, let $T=\lbrace 3-a,3,r\rbrace$ and take the threshold $k=\sum_{i\in T}(b_i+1)$, which is 281 for $a=1$ and 317 for $a=2$. At $v$ the event $X_H(T)\ge k$ is exactly that all three are rounded up. Moving from $v$ to $w^{ar}$ raises the recipient's quota, lowers the outsider donor's quota and leaves all others fixed. Threshold monotonicity bounds the old probability by the new one.

At $w^{ar}$ the recipient has exactly one seat, and the donor has exactly $b_a$ seats. To reach $k$, parties $3-a$ and 3 must both attain their upper quotas. The first three then have $283+247+31+2=563$ seats. This exceeds their joint quota of 562. The last two rows therefore bound the old triple probabilities by $80/D$ for each recipient when $a=1$, and $90/D$ for each recipient when $a=2$.

**Proof of Theorem 1.** Whenever $U_3=1$, either one of the outer pairs has neither member rounded up, or one of the four triples is rounded up. Thus

$$
\frac{567}{1134}=\Pr[U_3=1]
\le\frac{72+126+2\cdot80+2\cdot90}{1134}
=\frac{538}{1134},
$$

a contradiction.

## Verification and scope

The [exact checker](check.py) uses Python 3.9 or later and the standard library. From this directory run

```sh
python3 check.py
```

The script reconstructs all four table rows by integer arithmetic. It checks the covering implication over all 20 base allocations and the excess implication on every feasible modified allocation. Its last line gives `Contradiction: 567/1134 <= 538/1134.`

The [Lean statement](lean/ApportionClaim.lean) and [theorem](lean/Resolution.lean) concern arbitrary lotteries for six parties with positive integer votes and positive house sizes. The extension to larger numbers of parties by appending zeros is a consequence of the written argument. We do not claim minimality of six. See the [verification record](verification.md), [manuscript](paper.pdf) and [LaTeX source](paper.tex) for details and references.

ProgramComputer used OpenAI Codex for research, exposition, exact arithmetic checks and formalization.
