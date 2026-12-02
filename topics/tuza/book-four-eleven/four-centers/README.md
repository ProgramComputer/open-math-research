# Reduction at four clique vertices

Take a four-clique whose four center links belong to the three types in the [proof](../README.md). Every central edge has two additional common neighbors. The six pairs are disjoint and a vertex private to one center belongs to none of the other center links. A complete site is thus determined by the links among six labelled tips and zero or two private vertices. The labels distinguish the other three centers and order the two tips for each.

The [checker](check.py) enumerates all ordered triangles in each of the three possible links, orders each tip pair both ways and quotients by the permutations of private vertices. The result is 17 site choices. It takes all $17^4=83{,}521$ ordered choices, even if an ambient graph would forbid some choices. It groups them using adjacent transpositions of the four centers and the two possible orders of each of the six tip pairs. Each group action transports the marked stars as well as the graph.

There are 188 orbits. Each record in the [witness list](witnesses.json) gives its representative, an edge-disjoint triangle packing and a set of selected edges. The checker reconstructs the inducing links, marks all edges incident to a center, verifies that every spent unmarked edge is selected, and requires at most two selected edges per packed triangle. For coverage it adds every edge between displayed noncenters whose ends have no center in common and checks all triangles of the enlarged graph on all marked edges. The packings and selected edges must belong to the original lower graph. An undisplayed vertex is adjacent to no center and consequently cannot lie in a triangle on a marked edge.

Run from the repository root with Python 3.10 or later.

```sh
python3 topics/tuza/book-four-eleven/four-centers/check.py
```

All counts and all witnesses can be checked without an optimization solver. Lean or Rocq coverage is ⬜ None. [Independent review](../review-four-centers/README.md)
