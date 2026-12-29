# Why a prefix law suffices for two balls

[Theorem 1](paper.pdf#page=2) gives the value, all the prefix laws attaining it and an optimal adaptive search. See [the manuscript](paper.tex) for the full construction. The argument has three parts.

**Count saved inspections.** An efficient search never returns to a box known to be empty. Run the search on a fictitious placement with an extra ball until the prescribed number of hits. Deleting the ball still present then gives a legal placement with exactly the observed history. If the survivor is in box $i$, the search saved a miss at $i$. Conversely every saved miss produces this experiment by adding a ball at that box. Multiplying the placement weight by the saved cost gives the product weight of the enlarged placement, even for a repeated box.

[Equation (2)](paper.pdf#page=3) sums these savings. For the full product law they are independent of the search. For placements required to meet a prefix, deleting a ball at the largest occupied index preserves membership whenever any deletion does. Exhausting boxes in increasing index order realizes this deletion. It therefore minimizes expected cost against every prefix law.

**Compute the target levels.** Sort the costs $c_1\ge\cdots\ge c_n>0$. For $i\le j$ the exhaustive cost is $c_i+\sum_{h\le j}c_h$. Row $i$ consists of the pairs whose smaller index is $i$. With weights $c_ic_j$, take the mean cost over the first $r$ rows. The largest such mean is a lower bound for the game value. Starting at the right, pool consecutive rows whenever their weighted means increase. [Lemma 3](paper.pdf#page=3) shows that the first block has exactly this largest prefix mean.

**Make the bound attainable.** Insert the most expensive box, of cost $a$, into the old policy. On old placements an immediate miss adds $a$ to the bill. Delay the new box beyond a random prefix of old blocks to save that miss just often enough to cap each old level at the new first level. [Lemma 4](paper.pdf#page=4) bounds the largest delay probability. It leaves enough probability of immediate inspection to adjust the order of the last search after a hit there.

[Lemmas 5 and 6](paper.pdf#page=6) compute the old and new costs. A single random threshold changes pairwise precedence probabilities so that all new-row costs agree. The full product identity then determines this common cost by subtraction. It is the first block's level. Induction gives the upper bound on every placement.

This last step uses the fact that a first hit leaves a single ball. The general extra-ball identity alone does not determine a policy for three or more balls.
