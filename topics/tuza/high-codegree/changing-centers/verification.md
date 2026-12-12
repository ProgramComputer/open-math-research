# Verification record

From this directory run the following with Python 3.10 or newer.

~~~sh
python3 -B verify.py
~~~

Python 3.13.5 replayed 1,946,657 labelled assignments and found zero uncovered. The search used a C++ packing enumerator and a separate mask enumeration. The Python replay reconstructs both neighborhoods from the two private adjacency masks and their tip–parent masks, expands every stored packing, and checks coverage by bitsets. It requires no solver, downloaded data or network access. The [original two-star data](../fixed-center-obstruction/site-pair.txt) identify the same neighborhoods.

The two implementations were run by the same investigator. An independent, agent-assisted reviewer reconstructed the graph, verified all three groups and checked the ambient transfer. See the [review](../missing-fork/review/README.md). Formal verification is ⬜ None.
