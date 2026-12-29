# An obstruction to the repeated First Fit guarantee

Take capacity 83 and six distinct items of each size $12,28,41,42,43$ in that order. Process the entire list twice. First Fit places each item in the earliest bin with enough room that lacks that particular item. The claimed upper bound of $11/8$ in [§5.1](https://arxiv.org/pdf/2605.12812#page=15) fails.

The first pass gives one bin of six 12s, three pairs of 28s, three pairs of 41s and twelve singletons. Their residual capacities are 11, 27, 1, 41 and 40 respectively.

The next 12s go two at a time to the 28-pair bins. The 28s go to the six 42-singletons. A 41 cannot fit with a 43. The 41s therefore add three more pairs. The larger items again add twelve singleton bins. Each reused bin previously held only items of a different size.

This gives $19+15=34$ bins. For each list copy use six triples $(12,28,43)$ and six pairs $(41,42)$ with one item of each indicated size per group. These 24 bins are full and legal. Thus $8\cdot34>11\cdot24$. The same reasoning with $6r$ items of each size gives $34r$ against $24r$ for every positive integer $r$.
