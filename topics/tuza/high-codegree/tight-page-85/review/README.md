# Independent review of the three-center exclusion

**Verdict.** The certificate excludes signature 85 for every page of a tight edge in an edge-minimal counterexample to Tuza's conjecture with maximum degree eleven or less and at most five triangles per edge. The reviewer reconstructed the rootings, checked every assigned core packing and cover, and used an independent recurrence to price all three stars. This was a non-blind, agent-assisted review. The general conjecture and its degree-eleven, book-five case remain open. This argument has no Lean or Rocq verification.

## Rooted domain

A tight edge $xy$ lies in six four-cliques. Earlier results show that tight edges form a matching, that both endpoints have degree eleven, and that their five common neighbors induce $K_{2,3}$. The verifier uses the previously checked exhaustive catalogue of 100,119 two-star pairs. With that input it reconstructs each graph and tests all five tips $z$ directly. For signature 85 the three common neighbors $D$ of $x,y,z$ are independent. The vertices $x,z$ have one further common neighbor $p$ besides $y$ and $D$, and $y,z$ have one such vertex $q$ besides $x$ and $D$. After orienting $xy$, $p$ misses $D$ and $q$ sees two vertices of $D$. This agrees with entry 85 of the public zero-based dictionary.

There are 5,316 eligible degree-eleven pairs at this stage. Eight imply another tight spoke at one endpoint. The reviewer checked a two-center reduction for each of 4,826 more, including the identity of the two sites, the packing, the budget and the cover of every triangle on an unpaid packed edge. This leaves 482 pairs and 515 rootings. The adjacencies of the other common neighbor $O$ to $p,q$ are already known from the endpoint stars. In binary mask order $0,1,2,3$, their frequencies are 243, 210, 16 and 46. Both possibilities for $pq$ were checked at every rooting.

The two neighbors of $q$ in $D$ can exchange names. The verifier takes the least pair of endpoint-wing codes over these two orders, breaking a tie by the core labels. For each endpoint it tests all 24 orders of its four private vertices. The same anchor order indexes the wing code and the core spoke masks, so these choices preserve every literal witness.

## Ambient transfer

Put $C=\lbrace x,y,z\rbrace$. Each vertex outside the nine-vertex core adjacent to $C$ has exactly one neighbor in $C$. In particular, the stars of $x,y$ specify all old vertices adjacent to $z$. Besides its seven named neighbors, $z$ may have up to four new ones. All three private vertex sets are disjoint. Every triangle meeting $C$ is on the core, or belongs to the wing of its unique center and uses a private vertex there. Its other rim endpoint is a private vertex of that wing or one of the five specified core anchors. An unrecorded cross-wing edge cannot complete a centered triangle.

The verifier checks that each core packing uses edge-disjoint triangles, all its noncentral packed edges are selected, and every centered core triangle meets the selection. In a wing let $B$ be the occupied anchor spokes, $F$ the already selected ones, and $L$ its graph of possible rims. Each rim has a private endpoint. Buy a set $S$ of additional spokes and take a matching $M$ of rims avoiding the occupied spokes. All rims with neither endpoint in $F\cup S$ must belong to $M$. Add the triangle on every matched rim, and select $S$ and the matched rims. This hits every centered wing triangle and changes the budget $|X|-2|P|$ by $|S|-|M|$. Wings can share anchor vertices. Their added spokes belong to different centers and their rims have distinct private vertex sets. Thus their packings and prices combine, and every unpaid edge of the resulting packing lies on a fully checked center. The centered core triangle $xyz$ forces a nonempty selection, so a successful budget gives a nonempty packing. Deleting the packed edges leaves a proper subgraph to which edge-minimality applies. Adding the packed triangles and selected edges gives Tuza's inequality for the original graph.

## Independent price recurrence

Consider the induced graph $J$ on endpoints whose spokes are still unpaid. An unpaid edge incident to an occupied spoke forces purchase of one endpoint. Two unpaid edges $ab,ac$ force purchase of at least one of $a,b,c$. The checker branches on all these possibilities until $J$ is a matching avoiding occupied spokes. At this point a largest rim matching containing $J$ consists of $J$ and a maximum matching on the remaining available endpoints. Buying another spoke can relax at most one prescribed edge. Relaxing one prescribed edge can increase the maximum matching by at most one, because imposing it again removes at most two conflicting edges and inserts one. Each further purchase therefore costs at least its possible gain, proving the leaf optimum. The inner maximum matching uses the recurrence that a chosen private vertex is either unmatched or matched to one of its available neighbors.

## Exhaustiveness and replay

In the link at $z$, anchor degrees before adding any private vertices are $3,3,2,1+r,3+r$, where $r$ records $pq$. Each real spoke in an edge-minimal counterexample lies in at least two triangles. A triangle-free edge can be deleted, and for an edge in a unique triangle one may pack that triangle and select its other two sides. The book bound gives an upper link degree of five. The reviewer enumerates every actual private order from zero through four, with sorted five-bit attachment masks and all labeled internal graphs, imposing precisely these degree bounds. Sorting is allowed since all internal graphs are tried, including those on vertices with identical attachment masks. The encoding includes a private vertex with zero attachments as long as it has sufficient private neighbors.

| Edge $pq$ | Rootings | Core witnesses | Template assignments | Compact wing encodings | Padded encodings | Uncovered rooting–wing pairs |
|---|---:|---:|---:|---:|---:|---:|
| Absent | 515 | 515 | 10,656 | 491,441 | 492,028 | 0 |
| Present | 515 | 538 | 13,280 | 239,781 | 240,438 | 0 |

A compact encoding of $k$ real vertices, of which $h$ have zero attachments, represents $\binom{h+4-k}{4-k}$ padded encodings. Empty slots can be inserted anywhere among the zero attachment rows and have no internal edges. The checker independently totals these multiplicities. For each compact wing, it tests sufficient templates to cover all 515 rootings using the sum of the three wing prices and the literal core budget. The check requires no exclusion based on other unknown ambient edges and uses no family-89 result.

From the package directory, run the following with Python 3.10 or later and a C++20 compiler.

```sh
python3 -B review/check.py data --high ..
```

If an earlier verification step already exported the ordered 100,119-pair catalogue, append `--survivors "$catalogue"`. The full command regenerates the catalogue with its predecessor checkers. The final two output rows give the cross bit, number of rootings, number of distinct pivot budget tests, compact encodings, gaps, padded encodings, and the five compact counts by private order. [Recorded replay](replay.txt) · [Geometry and core checker](check.py) · [Independent price and domain checker](price.cpp)
