# A single active head can cost arbitrarily many extra purchases

[Reviewed obstruction](../four-review/REVIEW.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). Read [the propagation note](../adjacent/propagation.md) for terminology. No Lean or Rocq verification.

## Seven owners

Use heads $`a,b,c,d,e,h,j`$ and distinct exterior vertices $`R,T,V,W,S,P`$. Take all the edges of these seven triangles

$$
abR,\quad acT,\quad aeV,\quad bdT,\quad edW,\quad ahS,\quad ajP.
$$

Add just $`aW,cV,RS,RP`$. Take $`M=\varnothing`$. The head graph is a four-cycle $`abde`$ with three pendant edges at $`a`$. The only contacts are $`aRS`$ and $`aRP`$. Both labels reach the free leg $`aW`$ along

$$
aR\longrightarrow aT\longrightarrow aV\longrightarrow aW.
$$

Every packing larger than seven in $`F+xU`$ would need one contact and a triangle on every base, because the two contacts share $`aR`$. The contact forces $`xah`$ or $`xaj`$, using $`xa`$. Thus $`ab`$ must use $`T`$, then $`ac`$ must use $`V`$, and $`ae`$ must use $`W`$. This leaves only $`xbd`$ and $`xed`$ for the two remaining cycle bases, which conflict on $`xd`$. So all three ranks equal seven. Removing $`ajP`$ and $`RP`$ gives the same obstruction for a single label with six owners.

Buying $`xa`$ and switching from bases to thick legs at $`a`$ misses $`aeW`$. The next construction shows that one cannot always rescue the cost bound by rearranging the purchases.

## A family with an exact cover number

Let $`H`$ be any triangle-free simple graph on $`m`$ vertices. Take one common head $`a`$. For each vertex $`i`$ of $`H`$ introduce four new heads $`b_i,c_i,d_i,e_i`$ and four exterior vertices $`R_i,T_i,V_i,W_i`$. Suppress subscripts within a single copy. Take the edges of

$$
abR,\quad acT,\quad aeV,\quad bdT,\quad edW
$$

and add $`aW,cV`$. Join $`R_i`$ and $`R_j`$ precisely when $`ij\in E(H)`$. Again $`M=\varnothing`$. The head graph has girth four for positive $`m`$. Its only active head is $`a`$ when $`H`$ has edges. In each nonisolated copy, all incident labels at $`R`$ reach $`aW`$ as above.

Write $`\beta(H)`$ for the minimum size of a vertex cover of $`H`$. Then

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=5m,\qquad
\tau(F+xU)=5m+\beta(H).
$$

Indeed, there are no exterior or head triangles. The only contacts are $`aR_iR_j`$ for $`ij\in E(H)`$. Other than $`x`$, the possible tips of each base within one copy are

| Base | Tips |
|---|---|
| $`ab`$ | $`R,T`$ |
| $`ac`$ | $`T,V`$ |
| $`ae`$ | $`V,W`$ |
| $`bd`$ | $`T`$ |
| $`ed`$ | $`W`$ |

A packing of $`k`$ contacts uses $`2k`$ copies, since the contacts give a matching in $`H`$. Each used copy must lose at least one base unless it uses $`xa`$. Otherwise the forced sequence $`abT,acV,aeW,xbd,xed`$ contradicts disjointness. At most one copy uses $`xa`$. Thus when $`k>0`$ the packing has size at most $`5m-(2k-1)+k\le 5m`$. The original owners give equality.

For the cover, place the spoke $`xa`$ and the label edges outside the individual copies. Count all remaining edges in their unique copy, including the other spokes. Each copy needs at least five purchases for the five disjoint owners. Suppose a copy buys $`aR`$ with only five purchases. They must all be owner edges. To cover $`xbd`$ and $`xed`$ we must buy $`bd`$ and $`ed`$. Thus $`abT`$ forces $`aT`$, since $`ab`$ and $`bT`$ would double-pay their owners. Then $`acV`$ forces $`aV`$, as $`cV`$ is free. Now $`aeW`$ is uncovered, a contradiction. Every purchased $`aR`$ therefore costs at least one extra purchase in its own copy. The selected $`R_i`$ together with one endpoint of every purchased label give a vertex cover of $`H`$. This proves the lower bound. All bases together with the legs $`aR_i`$ of a minimum vertex cover attain equality.

In particular take $`H=C_4`$. Every initial leg $`aR_i`$ is thick, yet covering the triangles requires at least $`q+2`$. Taking $`H=K_{r,r}`$ for $`r\ge2`$ makes the extra cost $`r`$ at a single active head. The obstruction concerns paying once for that head. All these graphs satisfy the desired $`2q`$ bound.

## Finite checks

Run `python3 check.py` in this directory. It constructs the graphs, enumerates triangles, and independently optimizes the two parameters by exhaustive branching with memoization. The six-owner, seven-owner and four-copy examples return packing and cover numbers $`(6,7)`$, $`(7,8)`$ and $`(20,22)`$, respectively.
