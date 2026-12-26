# Ordering the alternatives at each label

Proposed extension of [the third-case proof](third-case.md), 25 December 2026. No formal verification.

Retain all designated and auxiliary positions from that proof. At each label involved in the third case require its positions to lie in distinct four-clique units, but allow any number. Draw the following directed graph on these positions, using only those third-case demands to which this alternative was assigned. Draw an arrow from each of its two indicated positions to its corresponding auxiliary position of the same label. Assume that for each such label with more than two positions this graph is acyclic.

Then the same conclusion $\tau\le 2k+m$ holds. To see this, take the three matching colors from [the first proof](labels.md). Protected labels need no omissions. For an unprotected label with acyclic graph, work independently in each color. Among the unmatched positions, when nonempty, omit just one which has no arrow to another unmatched position. This is possible by acyclicity. The cost analysis for the singleton groups in the first proof applies verbatim.

Any indicated position omitted at such a label has its corresponding auxiliary position matched in this color. It is therefore omitted in at most one color if it participates in any third-case constraint as an indicated position. The same rule holds at labels of size two with different matching colors, using the complementary omissions from the third-case proof.

If a third-case demand has two indicated positions under these rules, their two auxiliary positions cannot both be matched in one color since they are on the same owner. At exceptional size-two labels with equal matching colors, the same greedy choice as before works. Each indicated position there gives at most one conflict, and the indicated partner can be omitted in at most one color.

A weaker acyclicity assumption suffices for a fixed coloring. At a label of size greater than two, if positions receive at least two colors then only the colors used at that label need an omission. If all positions receive one color then just one omission in either other color suffices. In each color where an omission is needed, the induced graph of the unmatched positions need only have a vertex with no outgoing edge.

Consequently an all-type-3 failure with no repeated group at a label would need a third-case dependency cycle at a label of size at least three, for every choice of localization witnesses. The [reciprocal exclusion](two-cycle.md) shows that cycles have length at least three. Its corollary handles cycles even when the label has exactly three positions.
