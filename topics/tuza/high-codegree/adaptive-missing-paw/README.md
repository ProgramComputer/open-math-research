# A seven-vertex block missing a paw

**Local theorem.** Let a finite simple graph contain an induced seven-vertex block with four missing edges forming a paw, a triangle with one pendant edge. The three vertices incident with no missing edge are the centers. Suppose each center has ambient degree at most eleven and each edge incident with a center lies in at most five triangles. Then the graph admits a nonempty packing–covering edge reduction. **Lean and Rocq coverage is ⬜ None.**

An edge-minimal counterexample to Tuza’s inequality at maximum degree eleven and book number five therefore excludes a five-vertex common-neighbor graph consisting of a vertex joined to a two-edge path and an isolated vertex. This is another of the five six-edge common graphs left by the [earlier six-edge bound](../three-missing/README.md). The degree-eleven, book-five conjecture remains open. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Corollary.** In that class of edge-minimal counterexamples, every triangle with four common neighbors has at most one edge induced among those neighbors. Four is the maximum possible number of common neighbors of a triangle at book number five. The statement for triangles with three common neighbors would require a further exclusion. [Proof of the corollary and ambient transfer](review/ambient-review.md)

## Local geometry and adaptation

Number the tips $0,1,2,3$ with missing edges $01,02,12,03$. In each center’s exterior site $W_i$, a tip has at most $mathopen{}(3,2,2,1)\mathclose{}$ exterior parents by position. Center pairs already have five common neighbors inside the block, so their exterior sites are disjoint. An actual exterior spoke in fewer than two triangles gives a direct singleton reduction. The verifier regenerates every remaining canonical site and uses explicit singleton witnesses to remove 61,722 of the 99,476 types.

The adaptive packing starts from a core packing and cover. At a tip it can pack a triangle on two adjacent exterior parents, select all three edges, and remove exactly those two tip contacts and their private edge from the remaining calculation. Tip zero can have a third parent. If its center spoke is free, the residual contact matching may use this third parent. If the center spoke is unselected and the contact remains unmatched, the required-spoke set includes that parent. The two full-star and partial-star constructions then fill the residual local packing and cover. Their deficits add to the core deficit. The ambient review proves that a nonpositive total produces an actual reduction, including coverage of every triangle on every marked edge. [Local and ambient argument](review/ambient-review.md)

## Offline replay

Run from this directory with Python 3.10 or later and a C++20 compiler.

~~~sh
python3 -B verify.py
~~~

The driver regenerates the domain, checks the positive singleton certificates, generates and checks every retained price by expanding its packing and cover on the literal local graph, and finds and checks positive domination witnesses before replaying the covering tree. Temporary binaries and price rows are generated in a scratch directory. The retained certificates give the singleton witnesses, maximal profile source identities, core templates, group restrictions, and tree decisions. [Verification record](verification.md) · [Replay result](results.json)
