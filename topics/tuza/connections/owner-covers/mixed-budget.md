# A face budget for enlarged pair demands

26 December 2026 UTC. Conditional lemma for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

The [two-mark budget](donor-budget.md) assumes degree at most two at every competing slot. Replacing an ordinary connector by an edge of a one-mark owner can complicate the packing exchange. This note allows degree three at both slots of a two-slot face and at one slot of a three-slot face.

## 1. What the budget needs

Use the [owner definitions](README.md#setup). Pay the unique marked position and its opposite spoke for each one-mark owner. Use the [enlarged graph of demands](direct.md) on the remaining chosen owners, called core owners. The claim below is conditional on the request and independence estimates of [the two-mark proof](donor-geometry.md) applying to these demands. Degree at a uniform core owner counts **all** its neighbors in this graph.

**Lemma 1.** Suppose the following bounds hold on each packed face. Write $h$ for the number of distinguished slots and $s$ for the number of distinguished slots sharing the label of the slot in question.

1. At each uniform occurrence the degree is at most $s-1$.
2. At $h=2$ every uniform occurrence has degree at most three.
3. At $h=3$ one may choose a slot at which degree three is allowed. At the two other slots every uniform occurrence has degree at most two.

Then the expected cover cost can be made at most $2k+m$, where $k$ is the size of the maximum packing and $m$ counts exceptional owners outside the chosen type 3 family.

The slot in part 3 can contain any number of uniform owners of degree three. A single face may have different prepayment probabilities at its different slots. All slots of one label use the same coin.

## 2. Proof of Lemma 1

Keep the accounting and the request rules of the [budget proof](donor-budget.md#1-the-budget-outside-the-units). There the variable $r$ now counts only core owners, and the one-mark owners have already been paid separately at two each. In particular, keep $q=137/2000$ per ordinary position and $q_s=86/1000$ for a donor at $s=2$, $79/1000$ otherwise. Change the two parameters governing shared labels to

$$
t=11/100,\qquad
\rho_s=\begin{cases}
0 & s=2,\\
5/32 & s=3,\\
1/2 & 4\le s\le 6,\\
1 & s\ge7.
\end{cases}
$$

The parameter $t$ sets the common point for the square estimate in [the joint selection lemma](donor-geometry.md#4-joint-selections-at-arbitrary-distinguished-slots-of-one-label). Reducing it lowers the debit $t^2$ when several competing requests leave very little chance to select any particular slot. Prepaying some size-three labels compensates for the reduced credit on easier faces. The separate case $h=1,s\ge7$ is unchanged since its prepayment is certain.

Use the [local inequality](donor-budget.md#4-the-finite-inequality) with the new values. Keep exactly the initial charge, cancellation, late request and shared label expressions in [the averaging calculation](donor-budget.md#3-averaging-over-prepayments). Omit the old improvement for a degree-one slot. For a uniform occurrence with $f$ uniform and $l$ nonuniform neighbors, minimize its contribution over $f+l=d$. Use the respective caps

| Slot | $d$ |
| --- | --- |
| $h=1$ and $s\le6$ | $s-1$ |
| $h=2$, or the selected slot at $h=3$ | $\min(3,s-1)$ |
| Other slots at $h=3$ | $\min(2,s-1)$ |

This remains a lower estimate. Increasing $f$ at fixed $l$ decreases both omission and cancellation probabilities and leaves the transfers unchanged. The cancellation credit is nonnegative. The split into donor and ordinary counts is still linear, with a compulsory donor if a distinguished slot has no uniform occurrence. All such slots outside the separate case have a nonfixed occurrence. Omit the requests of a fixed owner on other faces as well.

The count reduction still uses $n=g+o+z\le28$ at each slot, where $g,o,z$ count uniform, ordinary and donor occurrences. Indeed the debit $\rho_s/s+(1-\rho_s)t^2$ is at most $1/7$. The finite degree checks still give at least $1/20$ per uniform occurrence before cancellation credits. A donor has a positive lower bound $q_s-(3/4)^n/24$, exceeding $1/20$ when $n\ge2$. Hence a slot with $n\ge29$ suffices by itself after allowing $3/7$ for debits. At $h\ge2$, label sizes above seven reduce to seven and size six to five. In each comparison the degree cap is unchanged, the prepayment probability is unchanged and the smaller label is at least as expensive.

For three distinguished slots first test the case where every occurrence has the lower cap. If the selected slot has $s\le3$ or $g=0$, this already covers it. For every other selected slot use the larger cap there and sort the other two slots. This enumerates the remaining cases without assuming which of the three slots may be more expensive. Add the resulting face inequalities, the already paid one-mark owners and three per unchosen exceptional owner to obtain $2k+m$. The existence of an outcome meeting this bound follows from the expectation. $\square$

## 3. Finite calculation

Run both scripts with Python 3.10 or later and assertions enabled. They require only the standard library.

```sh
python3 -B mixed-prices.py | diff -u mixed-prices.log -
python3 -B mixed-recount.py | diff -u mixed-recount.log -
```

Expect no differences. The [integer calculation](mixed-prices.py) minimizes at the cap and averages the analytic expressions. The [second implementation](mixed-recount.py) enumerates the prepaid sets, every donor count and every positive degree up to the cap. Its exact decimal arithmetic traps every inexact operation. The [integer output](mixed-prices.log) and [separate recount](mixed-recount.log) give the following numbers of tests and least margins, in units of one edge.

| Distinguished slots | Tested | Minimum |
| --- | ---: | ---: |
| None | 147 | $0$ |
| One | 8,192 | $5414323/1310720000$ |
| Two | 127,495 | $134689289/10485760000$ |
| Three, all lower caps | 546,259 | $11320151594957/687194767360000$ |
| Three, designated higher cap | 932,886 | $107638434121/12884901888000$ |

The counts measure evaluations of local inequalities. The two three-slot rows can overlap at the level of actual graphs. These checks determine no degree bound by themselves.
