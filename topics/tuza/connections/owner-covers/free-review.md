# Review of the two leg-cut improvements

26 December 2026 UTC. Agent-assisted review of [the leg-cut note](free-gain.md), SHA-256 prefix `66559f7acd39`. I contributed to [the two-page argument](multiple.md) and several earlier type 3 arguments. This review concerns the two further savings in the leg-cut note only. It is not a blind review or a separate verification of the underlying theorems. No Lean or Rocq coverage.

**Verdict.** Both propositions and their examples pass. No mathematical correction is needed.

## Which random bits must be preserved?

In [the type 3 proof](all-type-three.md), revision `5e20d50b8128`, the one-mark purchases and the corresponding connector list are deterministic. At [the request step](donor-geometry.md#2-the-random-requests), a monochromatic owner, a split, and its sole uncut position depend only on the three vertices of the core triangle. This includes the splits at fixed uniform owners and the neighbors' positions used to decide on omissions, cancellations and late requests. Unit choices use these requests, fixed geometric data and auxiliary randomness such as tie coins, ranks and label prepayments. Keep all these auxiliary draws independent of the new cut.

The budget proof sometimes conditions on entire unit faces. The new cut need not preserve that conditional distribution. To see why the same expected cost still applies, use the new bits on the core vertices and extend them with fresh independent fair bits elsewhere solely for the type 3 experiment. This gives the old full law and exactly the same purchases because the added bits are never consulted. The leg decisions use the actual new cut. Its bits agree with the old experiment at every core position. That agreement gives the pointwise coverage in [the final cover step](multiple.md#5-the-cover). A vertex serving only as a tip therefore remains free.

## The two gains

For Proposition 1, distinct neighbors of any one chosen center receive independent fair bits because the graph is simple and the centers are independent in the leg graph. The deficit below half its degree is half the absolute difference between the two neighbor counts. Pairing a count $j$ with $d-j$ gives the displayed lower-tail sum. The neighboring-binomial identity telescopes through $j=\lfloor(d-1)/2\rfloor$. The central term for even degree is zero. The gains for degrees one through four are $1/2,1/2,3/4,3/4$. Different stars have disjoint edge sets and need no independence from one another.

For Proposition 2, independent block reversals give independent fair bits on the core vertices because no block contains two such vertices. Every interblock edge is uncut half the time. A block with $e$ internal edges and $b$ crossing edges pays $e-b$, saving $b-e/2$. Each matched pair used as a block thus saves $1/2$, and putting a permissible bipartite component in a block saves half its edge count.

In both cases the new purchases replace three per additional owner by two on average before the saving. A strictly positive core or one-mark saving remains strict under the unchanged type 3 law. The threshold for $m$ follows from the integrality of the cover size, including equality at $m=1+W$ when the expectation bound is strict.
