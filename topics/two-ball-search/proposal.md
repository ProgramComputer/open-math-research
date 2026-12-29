# Two balls in any number of boxes

[Lidbetter and Lin, §2.3, p. 12](https://arxiv.org/pdf/1710.05332v1#page=12) ask about the existence of an optimal hiding law obtained by restricting the product weights to a support. We address exactly two balls, including [Kleiner's four-box question](https://arxiv.org/pdf/2608.05406v2#page=10).

Order the boxes by nonincreasing cost. For some prefix, the product weights on all placements with at least one ball in the prefix guarantee the value of the game. The proposed proof uses a weighted average of row costs. The searcher delays a new box through a random number of earlier price blocks and balances the remaining one-ball search. The [statement](lean/SearchClaim.lean) proves optimality by giving a best-response bound against every hiding distribution. The issue for larger numbers of balls remains open here.

The anonymous mathematical review passed. Export verification and the review of the formal scope are in progress.
