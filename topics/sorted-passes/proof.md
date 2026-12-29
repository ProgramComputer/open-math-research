# A residual bin that never accepts a later item

Consider the sorted-list version of $k$-times bin packing. Sort the list once in decreasing order, concatenate $k$ such copies and use First Fit with the prohibition on having two copies of the same item in a bin. The proposed bound is $9\mathrm{FFD}_k\le 11\mathrm{OPT}+6$.

Let $h\ge6$ be an integer. Use capacity $2h$, two distinct items of size $h$, and $h+1$ distinct unit items. Take $k=2h$. Every pass pairs the two large items in a new bin and puts the unit items together in another new bin. Indeed all earlier large bins are full. Each old small bin has room for only $h-1$ units, so it cannot take either large item. It already holds every unit identity, so it cannot take any small item either. Thus each pass starts afresh regardless of ties, and the total is $4h$ bins.

Use $h-1$ bins containing both large items. For each of the two large identities, make $h+1$ further bins, each with that one large item and all but one of the small items, cycling once over the omissions. Every bin is full, and every large identity occurs $h-1+h+1=2h$ times. Each unit occurs $h$ times in each of the two groups. This is a legal packing in $3h+1$ bins. The total size of one pass is $3h+1$ and the repetition count equals the capacity, so it is optimal.

Since $9(4h)-11(3h+1)-6=3h-17>0$, the bound fails. For $h=6$, $24$ bins against $19$ give $216>215$. As $h$ grows the ratios tend to $4/3$. This last assertion allows $k$ to vary.

See [Theorem 1](paper.pdf#page=1) for the exact optimum when the capacity and repetition count vary independently.
