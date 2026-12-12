# Independent review of reductions at an isolated five-clique

The marking criterion is exact for the specified family of reductions. Fix a five-clique $C$ in a finite simple graph. Let each exterior vertex have at most three neighbors in $C$. A nonempty edge-disjoint triangle packing $P$ consists of triangles in $C$ and pages $xyv$ on an edge $xy$ of $C$ and an exterior vertex $v$. We seek at most $2|P|$ edges meeting every triangle sharing an edge with $P$, including both exterior spokes of each packed page. Exterior edges and vertices with at most one neighbor in $C$ can be arbitrary. The census below uses additional constraints.

## Necessity

Suppose there are $k$ packed triangles inside $C$ and $s$ packed pages. Buying the $2s$ distinct page spokes leaves budget $2k$. If $k=0$, a packed page has a clique edge lying on an uncovered clique triangle. If $k=1$, the three edges of the packed clique triangle lie on seven clique triangles in total. Each additional purchase meets at most three of the seven, and there are at most two purchases. Three edge-disjoint clique triangles would use nine edges and leave a single edge. The degrees of the unused edges of the five-clique must all be even. Hence $k=2$.

The packed clique triangles share a single vertex. Their six edges $U$ leave a four-cycle and an isolated vertex, so every clique triangle meets $U$. The purchased clique edges must hit every clique triangle. A triangle-free graph on five vertices has at most six edges, with equality precisely for a complete bipartite graph of part sizes two and three. Indeed, maximum degree four gives a star, and maximum degree two gives at most five edges. At maximum degree three, the three neighbors of a degree-three vertex are independent. To achieve six edges the remaining vertex must see all three. Thus the budget buys four clique edges $X$ forming a triangle and its complementary disjoint edge. All other purchases are the page spokes.

The packed page bases form a subset $M$ of the four unused clique edges. An exterior vertex with at most three clique contacts cannot supply two packed pages because any two pairs in its contacts intersect. Thus the supplying vertices are distinct. For every exterior vertex whose contacts contain a pair in $(U\cup M)\setminus X$, the triangle on that pair requires a purchased spoke at this very vertex. It must supply a packed page.

## Sufficiency

Conversely, choose the two packed clique triangles, such a set $X$, and injectively assign a supplying exterior vertex to every edge in $M$. Require all the vertices just identified to occur as suppliers. Pack these pages and buy $X$ together with their spokes. Each triangle containing a packed spoke is hit by that spoke. A remaining triangle containing a packed clique edge is either in $C$, hit by $X$, or has one exterior vertex. If its base is unpaid, its exterior vertex is marked, and its base pair intersects that vertex's assigned pair since it has at most three clique contacts. The common endpoint gives a purchased spoke. This argument covers every completion of the exterior graph.

## Pair contacts alone

Call a clique edge bare if it has no exterior common neighbor. When all exterior vertices see at most two clique vertices, every edge of $U\setminus X$ must be bare. An exterior vertex whose unique pair lies in $U$ cannot be assigned to a free edge. At least two edges of $U$ are outside $X$. If there are three or more, two share an endpoint. If exactly two, $X$ is a subset of $U$. The triangle of $X$ is one of the two packed clique triangles, and the disjoint edge of $X$ joins the two unshared vertices of the other. Both remaining edges meet at the shared vertex. Conversely, for any two adjacent bare edges $va,vb$, pack $vab$ and $vcd$ with the other vertices $c,d$, buy the three edges of $vcd$ and $ab$, and use no pages.

## Computational review

The independent Python solver in `check.py` enumerates all permitted nonempty edge-disjoint triangle packings in each input graph. After purchasing required spokes, it branches on all three edges of an uncovered triangle to decide whether the remaining budget suffices. It separately evaluates the marking rule. The two searches and the bare-edge formula agree for all 1,024 labelled pair-presence masks, with 998 successes. Four explicit fixtures include a graph with edges between exterior vertices and a graph where testing only needs created by $U$ gives a false positive. The additional obligations from $M$ rule out the reduction in that graph.

The C++ census uses the following constraints on the multiset of two- and three-contacts.

- Each clique edge occurs in at most two contacts, since it already has three common neighbors inside the clique and the book bound is five.
- Each clique vertex occurs in at most seven contacts, since it already has four clique neighbors and maximum degree is eleven.
- Each specific triple occurs at most once, since its triangle already has two common neighbors inside the clique and the preceding triangle theorem bounds the total by three.

Single contacts may consume additional degree in an ambient graph. Omitting them projects onto a necessary local domain, sufficient to determine this specific reduction.

`census.cpp` enumerates the labelled ternary multiplicities of the twenty contact types. It checks the caps while recursing, fills each orbit using all 120 permutations of the five vertex labels, and checks its orbit tally against the number of labelled inputs generated. For each $U,X,M$, a dynamic program scans individual exterior vertices. Its states record subsets of the at most four ports in $M$ already assigned. A required vertex must occupy an unused incident port, an optional vertex may also skip. The search succeeds if every port can be occupied. This independently checks both the mandatory-vertex condition and injectivity, while allowing optional suppliers.

| Domain | Labelled | Admit | Obstructed | Orbits | Admit | Obstructed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All three constraints | 543,102 | 374,142 | 168,960 | 5,725 | 3,901 | 1,824 |
| Only book and degree constraints, permitting two identical triple contacts | 589,417 | 401,167 | 188,250 | 6,261 | 4,211 | 2,050 |

The obstruction counts concern this packing and purchase rule. The general packing–covering inequality remains open.

Run from this directory with Python 3.10 or later and a C++17 compiler.

```sh
python3 -B check.py
c++ -std=c++17 -O2 -Wall -Wextra -pedantic census.cpp -o census
./census --dump orbits.txt
./census --repeat-triples
```

After the independent verdict, `compare.py` converts the producer's contact order to the ternary orbit key, compares each orbit size and decision, and rechecks the 3,901 positive producer witnesses by forming their literal packed triangles and purchased edges. Its second argument is the producer's decompressed `classes.jsonl`.

```sh
python3 -B compare.py orbits.txt /path/to/classes.jsonl
```

Review was agent-assisted, with finite computation and a mathematical proof of the transfer.
