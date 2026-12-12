# Proof of the saturated-page exclusion

Use the hypotheses and notation of the [theorem](README.md). Call the common neighbor in the same part as $z$ by the name $o$. The vertices of $D$ are independent, and both $z$ and $o$ are adjacent to all three of them. Tight edges form a matching, and both ends of $xy$ have degree eleven. Write $C=\lbrace x,y,z\rbrace$. [Tight-edge matching and endpoints](../tight-edge-matching/README.md)

## A packing and cover for three stars

Suppose a set $X$ of edges meets every triangle through $C$. Suppose $P$ is a nonempty edge-disjoint triangle packing and every edge used by $P$ outside $X$ is incident to $C$. If $|X|\le2|P|$, delete $X$ and the packed edges. Every triangle lost in this deletion meets $X$. Add $P$ to a packing of the proper subgraph and add $X$ to its cover. Edge-minimality then gives $\tau(G)\le2\nu(G)$, a contradiction.

Take as the core the central seven vertices together with $p,q$. Exchange $x,y$ if necessary so that $p$ sees none of $D$, and label the two vertices seen by $q$ first. The complete endpoint stars determine whether $op$ and $oq$ occur. The edge $pq$ can be present or absent. This gives eight possible core graphs. The verifier compares each actual nine-vertex restriction with its specified core, up to the one undetermined edge $pq$.

Each of the three centers has a separate set of neighbors outside the core. The two endpoint sets each contain four vertices. All neighbors of $z$ outside the core are outside both endpoint stars, and there are at most four. Thus the three sets are disjoint. At $x$, a triangle using an outside neighbor can meet an old neighbor along a spoke to $D\cup\lbrace o,p\rbrace$. The possibilities at $y$ are $D\cup\lbrace o,q\rbrace$ and those at $z$ are $D\cup\lbrace p,q\rbrace$. In particular no outside neighbor of one center is a neighbor of another center. Edges joining different outside sets cannot appear in a triangle through $C$.

Fix a nonempty packing and an edge selection on the core. The selection covers every centered triangle of the core and contains every packed edge away from $C$. Its deficit is $d=|X|-2|P|$. At one center let $B$ mark its five old spokes already used by the packing, and let $F$ mark those already selected. Consider the new edges in its link, each with at least one outside end.

One may select extra old spokes $R$ and outside spokes $Q$. Choose a matching $M$ of new edges which avoids $B$. Require that every new link edge with neither endpoint hit by $F\cup R\cup Q$ belongs to $M$. Select every edge in $M$ and pack its triangle with the center. These operations cover the new centered triangles. They change the deficit by

$$
|R|+|Q|-|M|.
$$

The verifier minimizes this change locally. For fixed $R,Q$, the uncovered rims must form a matching avoiding $B$. A maximum matching on the remaining available vertices gives the best extension of this mandatory matching. The minimum over $R,Q$ therefore gives an attainable cost. The three sets of old spoke edges available for extension are disjoint, and the outside neighbor sets are disjoint. Consequently the three extending packings are compatible and the costs add. A core certificate whose initial deficit plus the three costs is nonpositive gives the reduction above.

## Finite domains

The [predecessor checker](../tight-page-expansion/two-paths/check.py) excludes all but 16,085 of the endpoint pairs in the tight-edge catalogue. Direct reconstruction finds 482 pairs admitting the stated contact pattern, with 515 choices of $z$. The four possibilities for the ordered pair of indicators of $op,oq$ occur respectively 243, 210, 16 and 46 times in the order $(0,0),(1,0),(0,1),(1,1)$. The complete endpoint stars supply 181 distinct labelled outside-link graphs for the two centers together.

For $z$, list up to four outside vertices by their five-bit old-neighbor masks in nondecreasing order, padding with empty slots. Enumerate all six potential edges between slots. A present slot must have link degree two through five, and every old spoke must meet the same bounds in the completed link. The upper bound is the book hypothesis. An edge in zero triangles could be deleted. An edge in a unique triangle permits packing that triangle and selecting its two other edges. Thus an edge-minimal counterexample gives the lower bound. It also ensures that an isolated slot never represents a present outside neighbor.

Without $pq$ the old link degrees on the five spokes to $D,p,q$ are $(3,3,2,1,3)$, and with $pq$ they are $(3,3,2,2,4)$. These domains contain 492,028 and 240,438 encodings respectively. Each covers every possible completion for every rooted pair in its class. The [core packings and selections](data/cores.json.gz) and their [root assignments](data/assignments.json.gz) yield a nonpositive total deficit throughout both domains. This excludes the contact pattern. In the previously checked saturated-incidence potential, its zero-based signature is 85 and its weight is two. Removing this impossible signature from the fourteen positive types gives the stated thirteen-type consequence. [Weights](../tight-page-expansion/two-paths/data/saturated.json)
