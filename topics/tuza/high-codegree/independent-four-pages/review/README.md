# Independent replay of the one-edge common-neighbor certificate

**Verdict.** The finite certificate excludes the remaining case where four common neighbors of a triangle span exactly one edge. The earlier theorem bounds this graph by one edge. Together they give an independent set of common neighbors in every edge-minimal counterexample of maximum degree eleven and book number at most five. The new step uses the preceding bound of five four-cliques on every edge. This was an agent-assisted verification of the finite domain, local costs, literal rules and universal product certificate. Lean or Rocq coverage is ⬜ None.

## Labelled links and exclusions

At one of the three centers, the two other centers and four common tips occupy six places in its neighborhood. A private vertex is adjacent to at most one center, since an additional neighbor shared by two centers would give their shared edge a sixth triangle. The remaining at most five neighbors have four labelled tip attachment bits each. Their mutual graph has ten possible edges. The verifier orders their attachment masks and enumerates all private graphs, allowing empty padding slots. Each real private vertex has degree two through five in this link. On the two endpoints of the single tip edge, at most two private attachments per center are possible. On the other two tips, at most three are possible.

The [graph census](census.cpp) generates 1,156,247 encodings. Each triangle of a vertex link corresponds to a four-clique through the center. If a link vertex is incident to more than five link triangles, the corresponding spoke violates the five-four-clique bound. There is also a resource on the single tip edge. The three pairs of centers already give three four-cliques on this edge. Every private vertex touching both tips contributes one with its center, and every adjacent pair of such private vertices contributes another. These contributions are distinct within and between the three private sets. Their total is at most two. Thus a single link may be rejected if its own contribution exceeds two. These tests remove 23,764 encodings.

The reviewer independently tested for a single-center reduction. Selecting a set $Q$ of spokes leaves the link edges on the other vertices to be matched. These forced edges must form a matching and must extend to a matching of size at least $|Q|$. Such a matching gives one packed cone triangle and one selected rim per matching edge. If the remaining link contains a two-edge path, some vertex of that path must enter $Q$; the checker branches on its three vertices. When the remaining link is already a matching, purchasing one more spoke releases at most one forced edge. Requiring a formerly released edge in a maximum matching costs at most one in matching size, by adding that edge and dropping its incident matching edges. Thus a failed terminal test cannot improve by buying more spokes. This test removes 776,287 encodings, leaving 356,196.

## Independent price computation

Let $B$ be the mask of occupied or protected old spokes at this center and let $F$ be the selected old spokes. The [price computation](price.hpp) enumerates actual matchings $M$ of new link edges. It selects every rim in $M$ and packs the cone on that rim. For each matching it enumerates all purchases of private and old spokes. A rim left uncovered after the purchases and deletion of the matching edges may not touch an endpoint of $M$ or a protected old spoke in $B$. These tests ensure that any triangle using a freshly packed unselected spoke is hit and preserve the requirements of the core. Every old spoke used by $M$ must also avoid $B$. The cost is the number of purchased private spokes plus the number of purchased old spokes outside $F$, minus $|M|$.

The table is accumulated by the permitted old occupation mask and the proposed old purchases. Taking minima over supersets of $B$ permits all legal matchings. A four-bit subset transform then charges one for each purchased old spoke outside $F$. This directly enumerates purchases and unpaid rim edges.

A second local option packs a triangle on at least two private vertices and a third private vertex or anchor. It selects all three triangle edges, giving an initial deficit of one. Its edges are removed before applying a full-coverage matching extension on the remainder. Every deleted rim triangle through the center already meets a selected edge. The verifier enumerates every such outer triangle and takes the minimum over these options and the selective extension. Private and anchor relabelings are used only to share the price calculation, with $B,F$ carried through the same permutation. The paired tips used by the degree and four-clique tests are recorded separately.

Each profile keeps 256 prices, four negative attachment counts and the negative tip-edge contribution. The independently regenerated set of **227,638 distinct full 261-coordinate profiles** agreed exactly with the producer's set in a byte-for-byte comparison of the full rows. The archived replay reconstructs the census and checks the certificate without a precomputed profile file.

## Core literals and triple coverage

Only 35 distinct rules occur in the supplied product certificate. Every packing edge mask was decomposed into actual edge-disjoint triangles in the seven-vertex core. The verifier checks the core selection, its deficit, payment for the packed noncenter rim, and the three exact occupied/protected and selected spoke masks. For each unhit core triangle all its edges must be disjoint from the core packing, and its boundary spokes are protected from the wing matching. A positive-cost empty packing may support a rule, but an empty selection and packing together are disallowed. A nonempty selection in any successful budget forces a nonempty final packing.

The four total tip attachment bounds are $7,7,8,8$, obtained by subtracting the three center edges and any tip edge from the maximum degree. The total tip-edge contribution bound is two. A special rule declaring an illegal combination must use the corresponding negative resource in all three coordinates and the correct integer threshold.

Starting from the full ordered product, the [checker](verify.py) rebuilds the profile groups by equality at their split coordinates. For every box it obtains every coordinate value actually present in each group. At a leaf it checks the rule over the entire product. At a split it follows every triple of values for which the rule fails, checking equality restrictions, strict decrease and the availability of a verified child. Sorting the three group labels is permissible because the three centers can be permuted while the four tips keep their labels. This visits all 65 nodes using 43 coordinates and 83 nonempty groups. All 36 leaves pass and the maximum depth is six.

## Reproduction

With Python 3.10 or later and a C++20 compiler, run the following command from this directory.

```sh
python3 -B verify.py
```

The [compact certificate](certificate.json) contains the original core masks and the split and leaf records that are actually used. To compare it against the producer's unsliced `basis.tsv`, `group-defs` and `box-certs`, pass their directory with `--records`. [Recorded replay](replay.txt)
