# Why the window length matters

[Theorem 1 and proof](paper.pdf#page=2) · [Source](paper.tex) · [Formal disproof of a uniform improvement](lean/Resolution.lean)

In the [original model](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=4), moving a booking to another date is forbidden. Repacking a date is allowed. The following instance isolates the cost of making that first decision immediately.

## A sequence with no simultaneous releases

Fix a positive integer $n$ and put $\delta=2n+1$. For group $i=1,\ldots,n$, take $r_i=4^{i-n-1}$, $a_i=(i-1)\delta$ and $b_i=a_i+2(n-i+1)$.

| Item | Release | Size | PFD date | Comparison date |
|---|---|---|---|---|
| Small | $a_i$ | $r_i/2$ | $a_i+\delta$ | $b_i+1$ |
| Filler | $b_i-1$ | $3r_i/4$ | $a_i+\delta$ | $b_i+\delta-1$ |
| Large | $b_i$ | $1-r_i$ | $b_i+\delta$ | $b_i+1$ |

At the start of group $i$ the previous small item's date has expired. If an earlier large item is still available, its bin has free space at most $r_i/4$. None of the three new items can use it at no extra cost. PFD sends the small item to its deadline. The filler can join it. Their total load is $5r_i/4$, so adding the large item would give $1+r_i/4>1$. Repacking cannot make this one bin. The large item gets a second date.

The comparison puts the small and large items together. Each filler except the last joins the next such pair because $b_{i+1}+1=b_i+\delta-1$. This is a permitted date for all three. The combined load there is $1-r_{i+1}/2+3r_{i+1}/16<1$. The last filler costs a single separate bin.

Thus PFD costs $2n$ against a feasible $n+1$. Given any nonnegative $c<2$, choose an integer $n>c/(2-c)$. Then $2n>c(n+1)$, so PFD also costs more than $c$ times the optimum. This is the [Lean theorem](lean/TargetClaim.lean). A separate volume argument proves the comparator optimal, since total volume exceeds $n$.

## Why a fixed window is different

The difference $b_i-a_i$ decreases by two at each step. With equal release times allowed, [Proposition 2](paper.pdf#page=2) makes it decrease by one. This explains why these families need increasing window lengths. To show the same obstruction affects all inputs, the paper analyzes what a ratio near two requires.

1. [Proposition 4](paper.pdf#page=3) partitions the dates into runs. The mean loads of consecutive bins in a run sum to more than one. The proof keeps enough volume to make different runs require disjoint offline bins.
2. [Section 4](paper.pdf#page=4) measures the excess over one in those sums and the unused space in offline bins. Their total is bounded in terms of twice the optimum minus the PFD cost. A nearly tight interval therefore forces little filler volume.
3. [Section 5](paper.pdf#page=6) excludes long intervals of very small excess and unused space. Near half load the order of the tests prevents moving the necessary filler. With alternating high and low loads, moving it forces strictly decreasing positive integer offsets.
4. [Section 6](paper.pdf#page=7) counts disjoint blocks of $12\delta$ origins. It gives an improvement of at least $1/(3000\delta)$ for every fixed $\delta\ge2$.

These all-input arguments are written proofs. The finite Python checks are independent illustrations.
