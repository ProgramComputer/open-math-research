# Independent audit of the two-mark budget

26 December 2026 UTC. Agent-assisted review of [the cost argument](donor-budget.md), using the inputs checked in the [separate geometry review](donor-geometry-review.md). No Lean or Rocq verification.

**Verdict.** The local inequalities suffice for the stated two-mark bound, and I reproduce all four exact minima. The argument needs neither independence between the final face costs nor independence between the late requests. It uses linearity of expectation and the conditional estimates in the geometry note.

## Accounting

An ordinary split costs two including the separate spoke if needed, except that a retained mark moves its spoke cost to the unit. Thus the outside expectation with two retained marks is $(3+1+1+2)/4=7/4$. At a donor the extra cost before the units is one with probability $1/32$. This leaves $7/64$ per donor position. That position is in one pair demand with a uniform neighbor. Both use the same label, hence the transfer uses the same size on both sides. A uniform owner initially pays $(3+1+2+2)/4=2$ outside the units. An omission saves one. On cancellation, the separate purchase balances the omitted edge. A fixed owner pays $3/2+1/2=2$ outside and contributes neither an ordinary request nor its allowance. The separate treatment of faces with one distinguished slot of size at least seven does cover its share, since the worst ordinary deficit is attained at five requests and the remainder is $2043/12800>1/7$.

For a fixed choice of prepaid slots I used the following charges directly.

* With no prepayment, the cost above two before cancellations equals the indicator of at least two active slots. For independent activities this has mean $(1-F_0)(1-F_1)F_2+F_0(1-F_1)(1-F_2)+(1-F_2)(1-F_0)$. The last summand includes three active slots.
* With prepayments, the cost above two is the number of active slots minus two plus one if no prepaid slot is active. This gives $1-\sum F_i+\prod_{j\in J}F_j$.
* For each choice, charge the cancellation credit and the late fee in the geometry note, using the reduced rebate of one third when at least two slots were prepaid. Averaging the credits over nonempty $J$ with $i\notin J$ gives $2F_i(a_i-\eta)$. When $i\in J$, the two tests of the other prepaid slots average to the products of the corresponding $\beta$ and $\gamma$ factors. This gives exactly the coefficients in the budget. The no-prepayment cancellation factor is nonnegative since $1/F_b+1/F_c\ge 2+(g_b+g_c)/4$.
* Selections for duplicate savings only need the empty prepayment set on this face. Dividing that contribution by the probability that the primary label is unpaid gives the conditional probability bound used before clipping. A fully prepaid label gets no such credit. The total debit for a label of size $s$ is exactly its prepayment probability, including any separately handled faces.

## Exhaustion and reproduction

The functions in the degree reduction are integrals over $[0,1/4]$ and $[1/4,1/2]$ of $(1-u)^f$. Increasing $f$ with the other arguments fixed decreases both. My calculation still considers **every** allowed positive degree, using the binomial expansion of the integrals. For three distinguished slots, requiring one to have degree at most one costs at least the minimum of the three changes. It may cost zero on a slot with no uniform occurrence. The checker tries every donor count consistent with the slot, including the mandatory donor when it has no uniform occurrences.

Only the denominators in the label debit and the clipped quadratic penalty change under the stated size reductions at two or three distinguished slots. Both changes make the smaller size harder. The lower estimate on the quadratic follows from $2tv-v^2/s\ge0$ on the clipped interval. The checker verifies the debit and individual contribution bounds. The donor lower bound increases with $n$, so the estimate at $n=2$ suffices for all larger values. The cutoff follows from $29/20-3/7>1$. My recursion orders distinguished and ordinary slots separately and prunes by the sum of the least possible lower bounds for the remaining slots. This allows a different traversal from the original implementation.

Run with Python 3.10 or later and assertions enabled.

```sh
python3 -B donor-recount.py
```

Each row gives the distinguished count, face count and exact minimum of the tested margins, in purchases.

```text
0 147 0
1 8425 27819/40960000
2 95469 3095781/1310720000
3 495981 161267/61440000
```

The [checker](donor-recount.py) uses terminating decimals with an exception for any inexact calculation. It measures costs in units of $1/1260$ so that the odd denominator factors in the integrals, label shares and reduced rebates cancel. The audit checks the finite inequalities and accounting. It does not certify the geometry by computer or establish the unrestricted conjecture.
