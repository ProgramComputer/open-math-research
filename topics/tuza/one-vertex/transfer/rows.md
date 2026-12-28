# Two odd cycles prevent a transfer that keeps every base

This note concerns the [AI Math Experiments transfer problem](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md). It rules out one extension of the unused-vertex cover argument. The proposed transfer inequalities themselves hold in these examples.

Let $n=2m+1\ge 5$. Work with the head set $`U=\lbrace a,c,b_0,\ldots,b_{n-1}\rbrace `$ and exterior vertices $`R_i,S_i`$, with indices read modulo $n$. Form $F$ from the following edges only.

- Include each triangle $`ab_iR_i`$ and $`cb_iS_i`$. These $2n$ members are edge-disjoint, with bases $`ab_i,cb_i`$.
- Include the edges of the two cycles on the $`R_i`$ and on the $`S_i`$ in that order.
- Include $`M=\lbrace R_iS_i:0\le i<n\rbrace `$.

Put $K=(F-M)+xU$ and $G=F+xU$, where $x$ is a fresh vertex with neighborhood $U$.

**Proposition.** The three graphs $F-M,F,K$ have packing number $2n$. Every induced head edge is compulsory in $F-M$. The least cost of a triangle cover of $G$ containing every base is $4n+1$, while $\tau(G)=2n+3$.

*Proof.* Besides the displayed members, the triangles of $F$ are exactly

$$
aR_iR_{i+1},\qquad cS_iS_{i+1},\qquad b_iR_iS_i.
$$

Indeed the exterior graph and the graph induced by the heads are both triangle-free. At a single head the triangles are the edges induced by its exterior neighbors. Each head pair with an edge has a single common exterior neighbor. Each triangle of $F$ therefore uses two of the $4n$ head-to-exterior edges. This gives the upper bound $2n$, attained already in $F-M$.

In $K$ the last family of triangles has been removed. The triangles remaining split into two rows at $a,c$, with additional triangles $`xab_i,xcb_i`$. In the first row, a packing using $t$ cycle triangles and $s$ original members needs $2t+s\le n$ legs $`aR_i`$. If $t>0$ this gives $t+s\le n-1$, and at most one extra triangle uses $xa$. If $t=0$, a triangle $`xab_i`$ would block its corresponding original member. Either way at most $n$ triangles can be taken from this row, and similarly at most $n$ from the other. Thus $\nu(K)=2n$. Omitting any head edge from a maximum packing of $F-M$ would allow another triangle at $x$, so every such edge is compulsory.

With all bases paid, the two rows of cycle triangles each require at least $m+1$ payments because one edge hits at most two of the $n$ triangles in a row. This is attained by legs corresponding to an ordinary vertex cover of the cycle. The $n$ remaining triangles through $M$ are edge-disjoint and share no edge with either row of cycle triangles. Hence the forced cost is

$$
2n+2(m+1)+n=4n+1.
$$

For the unrestricted upper bound, pay $xa,xc$. In the first row pay all $`aR_i`$ except at indices $0,2,\ldots,n-3$. In the second pay all $`cS_i`$ except at indices $1,3,\ldots,n-2$. Replace each omitted leg payment by the other leg of its original member. Both sets of exceptions are independent in their cycles. The $2n$ leg payments thus cover the original members and both cycles. They also cover every triangle through $M$ except at $n-1$. Pay $`R_{n-1}S_{n-1}`$, giving $2n+3$.

For the lower bound, the triangles of $F$ need at least $2n+1$ edges. With only $2n$, every payment must lie on a distinct original member. Meeting the cycle triangles uses at least $2(m+1)=n+1$ of these purchases on the legs $`aR_i,cS_i`$. That leaves fewer than $n$ edges to hit the edge-disjoint triangles through $M$. Hence any cover with at least two spokes at $x$ costs at least $2n+3$. With no spokes every base is compulsory in the cover. With one spoke, at least one row, say $c$, lacks its central spoke $xc$. If the one spoke is $xa$, all $n$ bases $`cb_i`$ must be bought. The $m+1$ additional purchases for that row's cycle and the $n$ purchases on the first row's members give more than the required bound together with $xa$. If the only spoke is $`xb_i`$, at least $2n-2$ bases and $2(m+1)$ cycle payments are necessary, again giving the bound. This proves the formula.

Thus even when each packed member has exactly two heads and no internal members occur, paying every base removes a necessary option. The example points to the usefulness of buying a shared spoke to release many bases at once. No Lean or Rocq coverage is claimed.
