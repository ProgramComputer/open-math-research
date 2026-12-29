# Checking the two matchings from edges

Agent-assisted finite checks for [the theorem](exposed-cut.md), 29 December 2026 UTC. The argument and this implementation have the same author. These are regression tests, independent of any proof assistant. See the [separate mathematical review](../menger-review.md) and [scope check](../menger-column-review.md).

## Scope extension

One can weaken triangle-freeness of the head graph to the following condition.

> No head in $`A`$ belongs to a triangle entirely among the heads.

Indeed, in the short exchanges we only need simplicity and the absence of triangles containing the starting row $`a`$ in order to separate the auxiliary heads from $`b,h,c`$. In the final cover each head triangle now consists of three columns. Every column-to-column base is retained, so this triangle is covered. Neither matching uses the stronger hypothesis.

## Running the checker

Use Python 3.10 or newer with assertions enabled. No packages are required. Run the following command from this directory.

```sh
python3 -B cut-check.py | diff -u cut-check.txt -
```

Expect no differences from [the recorded counts](cut-check.txt). The [checker](cut-check.py) constructs the graph from the owners and the remaining specified edges. It rebuilds the triangle sets and checks the head assumptions and all three ranks. For the old rank it partitions the triangles into groups by exterior component, grouping head triangles and their pendant owners together. For the augmented rank it groups by prescribed pairs of rows or by the absence of rows. It computes each group's maximum packing size exactly by branching on including or excluding a triangle in the edge-intersection graph. Ignoring restrictions across groups gives an upper bound. The displayed owners in the graph with the matching removed attain the sum of the group bounds.

A split-vertex flow finds both a cut and disjoint paths. An augmenting-path matching routine checks the incidence matching against a vertex cover of equal size. It also matches the paths to column legs. Every inserted triangle is checked against the original edges and all previously inserted triangles. Finally the code checks the actual purchases against all triangles of the graph with the new vertex and with the matching restored.

## Cases and outputs

* The [nine-owner cycle](../../terminal.md#the-proposed-incidence-bound-can-fail-on-a-directed-cycle) has no path to a forbidden base. The chosen switch set makes its incidence matching size seven. The alternative scheme switching only required bases had a matching of size ten.
* In the [six-row obstruction](../forests/six.md) the check obtains six vertex-disjoint paths. It repeats the lift for all $`2^9=512`$ choices of column contacts on matching labels, for a single computed maximum incidence matching.
* The mixed case uses the same six-row owners, with new names, and changes the matching. The $`T_i`$ join partner pairs, and $`W_{ij}`$ join same-copy neighbors. The label joining $`T_0`$ and $`W_{02}`$ has contacts on both a row and a column. Both endpoints occur among the path slots. Another tip $`Y`$ has owners $`a_0g_2Y`$ and $`f_0b_1Y`$, giving a second alternate on the required base $`a_0b_1`$. The matching now pairs $`T_0`$ with $`W_{02}`$, $`T_1`$ with $`W_{24}`$, $`T_2`$ with $`S_4`$, $`W_{13}`$ with $`Y`$, and $`W_{04}`$ with $`W_{35}`$. The last pair has no contact. Append a head triangle on $`b_0,g_0,g_1`$, with separate pendant owners for each of its three bases. This tests the extension above.

In the output, the first six fields are the case, common rank, number of paths, incidence matching size, set-aside incidence count and actual cover size. The next field counts column-contact choices. The final four fields are totals across those choices. They count labels with both endpoints among the path slots, replacements of terminal incidences by designated contacts, native terminal owners inserted at unexposed tips, and second-matching triangles using an alternate rather than their slot's own base. The mixed case has positive counts in all four fields.

The tests do not enumerate all optimal cuts or incidence matchings and do not establish the general theorem.
