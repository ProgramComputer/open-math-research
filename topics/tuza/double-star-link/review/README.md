# Independent review of the double-star link lemma

The reviewer accepts the WKE lemma for all graphs of order at most eleven, minimum degree at least two and maximum degree at most four, containing the specified induced double-star. The review was agent-assisted and non-blind. It used the stated forbidden configuration and an independently written, fully labelled enumerator. Lean or Rocq coverage is ⬜ None.

The two adjacent centers already have degree four. Every remaining edge must join a leaf to one of at most three extra vertices or join two extra vertices. The [checker](labelled.cpp) enumerates every subset of these allowed edges, keeping all vertex labels distinct. For each feasible completion it generates matchings, removes their edges, and searches for a vertex cover of the remaining graph of size at most the number of matched edges. Branching on the endpoints of a still-uncovered edge exhausts vertex covers within this budget. A successful check gives exactly the ordinary WKE witness used for a one-center reduction. For zero, one, two and three extras it found respectively 0, 0, 280 and 115,575 feasible labelled graphs. Every graph admitted a witness.

For the application, saturation of the two center degrees determines their three other neighbors on each side. An isolated common vertex has disjoint triples in its link, and there are no other center-to-leaf edges there. If all six leaves are independent, the lemma applies to this link (or its component containing the centers). In the case of four independent common neighbors at every codegree-four edge, the three leaves within either triple are already independent. A surviving graph must therefore contain a cross edge between the two triples.

From the repository root run

```sh
c++ -std=c++20 -O3 topics/tuza/double-star-link/review/labelled.cpp -o /tmp/tuza-labelled-double-star
/tmp/tuza-labelled-double-star
```
