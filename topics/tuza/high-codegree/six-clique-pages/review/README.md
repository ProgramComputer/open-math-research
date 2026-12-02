# Independent review of six centers with separated pages

## Uniform full-page construction: accepted

The producer's following paper construction is valid. Let G be a finite simple
graph of maximum degree at most eleven and maximum triangle-codegree at most
five. Let K be a six-clique. Suppose each of its fifteen edges ij has an exterior
common neighbor p_ij, and these fifteen page vertices are distinct. Then G has
a nonempty packing–covering edge reduction marking all six center stars.

This is an independent agent-assisted, nonblind review of that local result.
It is not a proof of Tuza for all graphs under the degree/book bounds.
**Formal verification: none.** No Lean or Rocq statement is claimed.

### Completeness of the geometry

Every central edge already has four common neighbors in K, so the book bound
makes p_ij its unique exterior common neighbor. An exterior vertex cannot see
three centers: it would be the page vertex of all three edges among them,
contrary to the distinctness assumption. Thus the exterior neighborhoods of
two centers intersect in exactly their one common page. A center has its five
other centers and five distinct pages as neighbors, leaving at most one private
neighbor. Private vertices are distinct from the pages and from other centers'
private vertices.

These statements concern complete ambient neighborhoods. In particular there
is no undisplayed vertex adjacent to a center after its optional private
neighbor has been included. Arbitrary edges between noncenters remain allowed.

### Construction and budget

Partition K into two triples. Initially pack the fifteen triangles ijp_ij.
Select the six central edges within the two triples. At each center i, also
select its three spokes to pages across the partition. These are eighteen
distinct spokes in total.

The remaining exterior neighbors R_i consist of its two same-color pages and
its optional private vertex. If R_i has two vertices, select one of their
spokes. If it has three vertices and a nonedge ab, select the spoke to its
third vertex. Either choice covers all triangles iab with a,b in R_i and costs
at most one selected edge. If R_i is a triangle, pack that exterior triangle
and select all three of its edges instead. This costs three selected edges and
adds one packed triangle, an effective cost of one.

If there are k exterior triangles of the latter kind, the packing S and
selection X satisfy

$$
|S|=15+k,\qquad |X|\le 6+18+(6-k)+3k=30+2k=2|S|.
$$

The exterior triangles have disjoint edge sets: the exterior neighborhoods of
two centers have at most one vertex in common. They use no center edge or
center spoke, so they are also edge-disjoint from the fifteen page triangles.

### Complete cover and ambient safety

Take F to be every edge incident to a center. Every triangle touching F is of
one of the following forms.

* Three centers: two have the same color, and their central edge is selected.
* Two centers and their unique page: a same-color pair has its central edge
  selected; a crossing pair has both page spokes selected.
* One center and two exterior neighbors: if either is a crossing page, its
  spoke is selected. Otherwise both lie in R_i and the local rule covers it.

Every spent edge outside F belongs to one of the added exterior triangles and
is selected. Unknown exterior edges do not invalidate any step: edges incident
to a crossing page in a center's exterior link are covered by its selected
spoke, and the actual edges on R_i were explicitly handled. An outside vertex
has no center neighbor. Thus all triangles on F have been covered in G, not
just in a smaller displayed graph.

Deleting F union X allows every residual packing to be extended by S and every
residual transversal to be extended by X. This is the required reduction.

## The original fixed fifteen-triangle packing can fail

There is a concrete obstruction to the original cover-only proposal, even
when the six sites individually pass the producer's singleton screen. It also
explains why allowing exterior packed triangles is substantive.

Pair the six centers by M = {01,23,45}. At center i introduce one private q_i,
join it to all five pages, and make the four pages other than the partner page
p_ij (ij in M) a clique. The partner page has only q_i as a neighbor inside
this exterior site. Thus the complement on the five pages is a star centered
at the partner page, while q_i is isolated in that complement.

The resulting graph has 27 vertices, maximum degree eleven and maximum
triangle-codegree five. The producer census's canonical site mask is 27511,
which occurs among its 122 singleton-surviving types. The graph check here does
not rely on that census membership for its mathematical claim.

For the fixed packing of all fifteen page triangles, **any** selected set
covering all six stars needs at least 31 edges, even if exterior rim edges are
allowed in the cover. Here is the lower bound.

1. Covering the central K6 triangles requires at least six central edges. If
   exactly six are used, their complement is the extremal triangle-free graph
   K3,3; hence the six selected edges are the two monochromatic triples of a
   balanced cut.
2. At site i, its private vertex and four nonpartner pages form K5. To cover
   the ten triangles formed with center i, if t of those five spokes are
   selected, at least binomial(5-t,2) of the rim edges must be selected. Thus
   this site's contribution is at least four. The six sites' edge sets are
   disjoint. None of these required edges is the partner-page spoke.
3. A total cover of thirty would therefore use exactly six central edges and
   exactly four edges at each site, selecting no partner-page spoke. A perfect
   matching on six vertices cannot lie wholly inside two odd triples. A
   crossing partner edge ij consequently has neither ij nor either of its
   two page spokes selected, leaving ijp_ij uncovered.

A 31-edge cover is exhibited by `check.py`. The same program verifies a repair
using sixteen packed triangles and thirty-two selected edges: under the cut
012 | 345, use one exterior triangle at center 2 and select its three crossing
page spokes, while keeping the four-edge local covers at the other centers.
It also checks the producer's uniform construction, which here uses seventeen
triangles and thirty-four selected edges. Both are ambient-safe full-star
reductions. The example is therefore **not** a Tuza counterexample or an
obstruction to six-center reductions.

Run the direct graph and certificate check with the Python standard library:

```sh
python3 topics/tuza/high-codegree/six-clique-pages/review/check.py
```

`results.json` records the exact graph parameters and witness sizes. The
31-edge lower bound is the paper argument above, not a purported independent
integer-optimization result.

## Exact scope of the fractional omission criterion

For a site with a private vertex q, let H be the complement on q and its five
pages. The requirement of a distribution on independent omission pairs with
page marginals at most one third is equivalent, after multiplying weights by
three, to an H-edge weighting of total weight at least three with page
capacities one and no capacity on q.

Let k be the number of page neighbors of q in H, and let R be the remaining
pages. The maximum weight is exactly

$$
k+\nu_f(H[R]).
$$

One may saturate each neighbor of q using its edge to q: replacing its other
incident weighted edges cannot decrease the objective and frees their other
ends. What remains is an ordinary fractional matching on R. Consequently the
criterion holds automatically for k at least three; for k=2 it requires an
edge in H[R]; for k=1 it requires a perfect matching on the four vertices R;
for k=0 it fails. On the producer's 122 survivor masks this tests positively on
93 and fails on 29: twelve k=0, fourteen k=1 and three k=2. These are a direct
analysis of supplied survivor data, not an independently regenerated singleton
census. The uniform construction above makes this restriction unnecessary.

## Missing-page sufficient condition: accepted

The producer's extension is also valid, without a site census. Retain the
degree and book bounds, but allow some central edges to have no outside page.
Every central edge has at most one page, and suppose all pages which exist
are distinct. Let m be the number of missing pages, h the number of centers
of ambient degree at most ten, and t the maximum number of edge-disjoint
triangles in the graph of missing edges on K. Then the full six stars reduce
whenever

$$
2(m-t)\le h.
$$

Choose any balanced cut of K. Select its six monochromatic clique edges.
Pack the 15-m present page triangles and t edge-disjoint all-missing central
triangles. These two parts use disjoint central edges and therefore have
disjoint edge sets.

Assign each crossing page to one endpoint. One orientation of K3,3 with
assignment load at most two at every center sends a perfect matching to the
left and every other edge to the right. Restricting it to the present pages
retains that load bound. Select the assigned page spokes. At center i let
n_i be the number of its exterior neighbors and f_i its assignment load.
Thus n_i is at most six and f_i is at most two. Add arbitrary exterior spokes
until q_i = max(f_i,n_i-3) spokes are selected, leaving at most three exterior
vertices R_i. Handle R_i by the preceding local rule: select at most one
additional spoke, or pack its exterior triangle and select the three rims.
With zero or one residual vertex nothing additional is needed.

The effective site cost (selected edges minus twice the additional local
packing size) is at most four. If the center has degree at most ten, n_i is
at most five, q_i is at most two and the effective cost is at most three.
This includes the case f_i=2 leaves only two residual vertices; selecting
one further spoke still stays within three.

If k residual exterior triangles are packed, the totals consequently satisfy

$$
|X|\le 6+4(6-h)+3h+2k=30-h+2k,
$$

$$
2|S|=2(15-m+t+k)=30-2m+2t+2k.
$$

The stated numerical condition gives the required inequality. The cover
classification is unchanged, except a crossing page now needs only its one
assigned spoke. Every central triangle is still hit by a monochromatic edge.
Residual exterior triangles are edge-disjoint from each other and from the
central/page packings; all their nonstar edges are selected. Exterior
neighborhoods still have intersection of size zero or one, so all ambient
completeness arguments remain valid.

The replay independently checks all 84 small residual-rule cases and all 512
crossing-page presence patterns. It also constructs and verifies complete
global certificates at the tight parameter values (m,h,t) = (1,2,0), (2,4,0),
(3,4,1), and (4,6,1), including the degree/book bounds on those examples.
These finite checks support the paper proof; they are not a census of all
six-site configurations or a kernel-checked formalization.

## Remaining missing-page checkpoint

If not all central edges have exterior pages, and those pages remain distinct,
a center with d_i pages can have up to 6-d_i private vertices. A balanced cut
preselects c_i crossing page spokes; its residual exterior graph has at most
6-c_i vertices, including d_i-c_i same-color pages whose spokes are already
used by the original page packing. This is the precise new difficulty: the
residual set can now have four or more vertices.

In particular, with exactly one missing page, placing its edge inside a color
triple gives each of its endpoints a residual graph on one same-color page
and at most two privates. The other four centers retain the preceding
three-vertex residual rule. The construction must save two effective selected
edges, compared with the full-page case. A residual star from that page to two
independent privates has effective cost one, so the old exterior-triangle-only
rule does not automatically supply either saving.

There is a clean positive extension: if the unique missing edge has, at each
endpoint, either no private neighbor or two adjacent private neighbors, the
same approach gives a reduction. Put the missing edge inside a color triple.
At an endpoint without privates the residual set is a single page and costs
zero. With two adjacent privates, pack their triangle with the center, select
their private edge and the spoke to the remaining same-color page. This costs
two selected edges and adds one packed triangle, again effective cost zero.
The four other sites each cost at most one. The total effective selection is
at most 6+18+4=28, exactly twice the fourteen original page triangles. New local
packings are disjoint because private sets are disjoint and their spokes were
not used by any page triangle.

The remaining one-missing-page cases include a single private vertex and two
nonadjacent privates with contacts to the residual same-color page. No general
reduction or counterexample for these cases is established here. A possible
repair is to release one or two filled page triangles and pack center–page–
private triangles on their freed spokes; its coverage budget still requires
analysis. This is a research checkpoint, separate from the accepted full-page
lemma.
