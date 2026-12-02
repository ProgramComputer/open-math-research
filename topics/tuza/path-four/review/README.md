# Independent review of the four-vertex path reduction

The reviewer accepts the local theorem for a finite simple graph of maximum degree at most eleven in which each edge lies in at most four triangles. If four common neighbors of an edge induce a path, the graph admits an edge reduction. This agent-assisted review was independent of the producer and non-blind. The ambient implication was checked on paper. Lean or Rocq coverage is ⬜ None.

The reviewer checked that each endpoint's link component includes the opposite endpoint, the four common vertices and at most six private vertices. Private sets on opposite sides are disjoint. A triangle using a marked spoke has both of its other vertices in the retained link component. The path contact limits are $(2,1,1,2)$. The dense-neighborhood exclusions are applied only when the ambient codegree bound makes the observed four-common set complete. These conditions justify the enumerated domain and the extension to arbitrary ambient graphs.

The [driver](check.py) uses an independent [degree-partition graph generator](../../four-cycle/review/canonical.py) over all labelled graphs through order six. It reconstructs every singleton core matching and cover and checks the fourteen certificates against the actual core triangles. For each private packing and private matching the [matching-first optimizer](../../code/private-matching-cost.hpp) minimizes the size of the remaining private cover using a maximum independent set with compulsory cover vertices removed. Contact matching endpoints are distinct and cannot be used by the private matching. This reverses the producer's order of optimization over matchings and covers.

The [side enumerator](check.cpp) retains maximal vectors on all 256 coordinates. It found 460,610 admissible sides, 430,937 admitting singleton reductions and 29,673 remaining. The latter have 2,395 maximal vectors. On all 5,736,025 ordered pairs, the least deficit among the fourteen checked templates is at most zero. The worst is zero. These counts agree with the producer on the common domain. The producer compressed to the thirteen coordinates actually used and obtained 43 maximal vectors. [Independent results](results.json)

From the repository root run

```sh
python3 topics/tuza/path-four/review/check.py
```
