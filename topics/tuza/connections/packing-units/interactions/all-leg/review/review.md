# Independent review of the all-leg case

Agent-assisted mathematical review, 24 December 2026. I received the proposed
argument and its numbered local cases before writing my own checker. This
review was independent and nonblind. There is no Lean or Rocq verification.

**Verdict.** The argument proves the stated special case of
[AI Math Experiments, TUZA-18, pure type one](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md)
with the row 22 correction below. Fix a maximum edge-disjoint triangle packing
$P$ in a finite simple graph. Require pages on exactly one edge of each
packed triangle, and a simultaneous choice of one page per member with every
hinge a packed leg. Then the bases and at most $|P|$ packed legs meet every
triangle. Outside choices into reciprocal pairs are unrestricted. The proof
leaves open the case in which some member has no leg hinge available, as well
as the full graph conjecture.

## Reduction from the original definitions

Call an edge red if unpacked. A triangle with no packed edge augments $P$.
A triangle with a single packed edge is a page, so that edge is a base.
After bases have been paid, a remaining triangle uses legs from distinct
owners. Two legs of the same owner determine its whole triangle.

Buy the chosen hinge of each unpaired owner in both covers. For a reciprocal
pair at apex $a$, write its sides as $a:zb[x]$ and $a:xc[z]$. The two
central legs are $az,ax$. Buying both legs of either side meets every triangle
using legs from both sides. Buying just the two central legs works if $bc$
is absent or a base, since $ab,ac$ could otherwise both occur in a remaining
triangle.

If the chosen page of a contributing owner uses a red edge of an unpaid
triangle, the other leg of that triangle joins the owner's apex to its tip.
Indeed the red edge joins a base endpoint to the tip, and the owner's leg
cannot end at its tip. This other leg is the hinge, covered either by the
unpaired rule or by the reciprocal-pair rule just explained. Otherwise
replace the contributing owners by their chosen pages and the unpaid
triangle. Two pages must share an edge, or the packing increases.

Two distinct contributing owners share exactly one vertex. If this vertex is
a base endpoint of both, the two pages can share an edge only at the common
endpoint with equal tips. Each tip is outside the other owner, by the red
edge to the common endpoint. If only one owner uses the shared vertex as a
base endpoint, the same red edge precludes an edge intersection of the pages.
If neither does, an intersection requires both tips to lie on the other
bases, giving a reciprocal pair already covered. Thus an unpaid triangle
has a common head with equal tips. This head is unique because a triangle
with oriented legs cannot have two vertices each receiving two legs.

## Independent finite argument

[The checker](verify_review.py) uses no data from the proposed enumeration.
Run it with Python 3.10 or later, assertions enabled, in this directory.

```sh
python3 -B verify_review.py
```

Compare with [the recorded output](review.log), ending in `PASS`.
I used Python 3.13.5. The checker prints the two head legs in order $vz,sz$,
then the connector $sv$ if packed. The symbol `-` asserts only that the
owner is unpaired. The labels M and L denote central and fringe legs,
respectively. O and I denote an unpaired owner pointing to a central leg
at the same or opposite apex, respectively.

A word `vztx` fixes the three packed edges of $vzt$, the base $zt$, the
red edges $xz,xt$ and the leg $vx$. The six letters of `vztx szdx` are
distinct because the owners meet only at $z$ and the common tip is outside
both. The connector can be red or directed $s$ to $v$, interchanging owners
if necessary. Each time a required leg still lacks an owner, the checker
tries both apex choices and every old or new vertex for the third vertex
and for the tip. One new name at each choice suffices up to renaming.
If a required edge already has an owner, its chosen tip is also fixed.

The only feasibility rejections are conflicting edge types, repeated use
of a packed edge, a red triangle, a page on a leg, or an augmentation. The
augmentation test uses only red edges and the packed edges of exposed
owners. Every other owner can remain in place. In particular, a required
leg whose owner is still unknown is excluded from this test. To seek
$r$ disjoint triangles, the checker removes $r-1$ classes of pairwise
edge-intersecting triangles. At most one member of each class can be used,
so every solution contains a triangle among those left. Branching on each
such triangle and keeping all compatible triangles from the original pool
except earlier branch choices is exhaustive.

The first closure exposes the connector owner when present and both hinge
owners. It then exposes the owner of every hinge of this enlarged list.
There are 42 oriented outcomes. Two reflected red outcomes duplicate rows
2 and 5. The checker keeps rows 1 and 3 in the numbering and verifies that
they too are reflections. One further closure at rows 29–32 gives one
extension each at 29, 30 and 32, and none at 31. These outcomes are
necessary local possibilities. Additional constraints elsewhere can only
remove possibilities.

For every pair requiring a dead fourth edge, the checker tries the fourth
as red and as a leg with every possible owner. For a request that could
drop a central leg, it identifies the five vertices of the reciprocal pair
with the requested side opposite the leg in question. It then maps every
remaining vertex of the request to any unused old vertex or one new vertex.
An existing owner can coincide with an incoming owner precisely when its
apex, unordered base and chosen tip all match. Each join tests the whole
resulting configuration again, including all previously required contacts.
A contact containing a known hinge of an unpaired owner is irrelevant.
The join for a request of type 12 or 19 requires a further join with a
mandate of type 7 or 20 on the opposite side of its connector. In particular
a possible selection of that side in just one cover does not generate a
request. Taking all identifications, including arbitrary outside vertices,
is what makes these checks independent of graph order.

## Payments at common heads

Apply the following rules only to contacts that avoid all unpaired hinges.
Selecting a side buys its two legs. Rows 7 and 20 mandate selecting the
connector's side in both covers. Rows 1, 3 and 8–19 request the fringe
owner at the head, with one exception. If their connector is central,
request that side only when the connector's opposite side is mandated.
Mandates are determined before requests.

Call the fourth edge live when red or a leg, and dead otherwise. For
unmandated pairs with live fourth edge select opposite sides in opposite
covers. Fix one total order on all vertices. For each pair with
dead fourth edge, assign a requested side to cover zero if its central leg
ends at the earlier of the two central endpoints and to cover one otherwise.
Reverse these two indices for the whole pair if either side receives any
request with a fringe connector directed out of the pair's apex. This is
exactly request type 9. Opposite sides always receive different indices.
In each cover select the assigned side if one exists, and buy both central
legs if neither side is assigned to that cover.

In each mandate, the two fringes are $sv,sx$, and the fourth edge is the
leg directed from $v$ to $x$. An opposite mandate would require the reverse
direction on the same edge. Every pair providing a head leg has dead fourth
edge, as does every pair supporting a charge below. Consequently none of
these pairs can also have a mandate. In an unmandated pair with live
fourth, taking the two sides in separate covers buys each central leg once.
In an unmandated pair with dead fourth, a central leg is dropped only for
an opposite request.

* Rows 7 and 20 are covered by their mandate. In rows 27, 28, 33, 34, 39
  and 40 the central connector has dead fourth and no possible request on
  its opposite side.
* In rows 4, 5, 20–26 and 35–38 the checker tests dropping every central
  head leg together. The first central head admits one request placement
  at row 4, five at 22, four at 25 and six at 26. All other first counts
  vanish. Only row 22 admits both requests together. At 26 this conclusion
  holds without relying on payment of the connector.
* **Correction to the proposed description of row 22.** The inward
  connector at $v$ can be paired. There are nine placements each of
  request pairs $(14,9)$ and $(18,9)$ in the order $v,s$. For example,
  the following full set of owners and pages gives the former.

```text
vztx szdx svab vxcz sxez sbfa hxgz hzix hcez hvjb hbkj fxlz fzmx fegz
```

Here $hv$ is a fringe directed into $v$, with `hvjb` paired with
`hbkj`. Taking exactly the prescribed edges realizes the example.
Every hinge is owned. The same feasibility tests exclude a leg page and
a larger packing. The rule only needs the direction and the absence of a
type 9 request at $v$. The checker excludes type 9 on **either** side
there. At $s$ the request has type 9. The two selections dropping $vz,sz$
would compare the same two endpoints $x,z$ but use opposite conventions,
so they occur in opposite covers. The extra paired case leaves the proof
intact.

* In rows 1, 3 and 8–19 the fringe at the head is requested unless the
  connector is central and its opposite side lacks a mandate. A requested
  side is bought in one cover. In the exceptional case the central connector
  is bought in at least one cover. At most one further payment is needed.

## Accounting

Let $U$ be the unpaired owners, $D$ the reciprocal pairs and $S$ the set of
distinct unpaired owners used for charges. The checker verifies all 24
listed charging positions, counting the two orientations of the red
O–L contact. In each case the charged owner's hinge is central in a pair
with dead fourth, and no valid request can drop it. Thus that pair pays it
in both covers. Each owner in $S$ frees two payments across the covers.
Give it one slot per leg. The leg names a slot even when the purchased
edge is different.

An O owner $v:zt[x]$ charged at $z$ determines the tip $d$ of the owner
of $vx$. Its partner must have base $zd$, so the slot determines the whole
triangle. This pays the missing cover in the O–L cases, and cover zero in
rows 2, 29, 30 and 32 after putting O on the left. In row 6 each of the
two I owners gives a head slot, one per cover. The tip of the owner of its
hinge determines the other apex, again fixing the triangle. Count each
actual contact once.

For the four other rows requiring both covers, cover one uses a secondary
slot. In rows 2 and 29 this is the I owner of $xs$, charged at $s$.
The tip $d$ of its hinge owner determines the leg $sd$ and therefore the
single edge $sz$ to buy, even if the same slot is used by several contacts.
In row 30 the owner of $xs$ is O. Its hinge owner's tip $a$ determines
base $sa$ and apex $v$. Reading the owner of $vx$ then recovers $d$ and
the same prescription $sz$. The slots on $xs$ in these three rows are
already hinges of unpaired owners. They cannot be primary slots of relevant
contacts or the secondary slot in row 32.

In row 32 the connector owner $v:sa[b]$ is O. Its slot at $s$ always buys
$vs$. Using this slot as an O primary would require the partner with
base $sc$, where $c$ is the tip of the owner of $vb$. That partner has
apex $x$, forcing the connector $vx$ already paid by an unpaired owner.
Such a contact is irrelevant. Thus every slot incurs at most one extra
payment across both covers.

After the bases, the total cost across the two covers is at most

$$
4|D|+2(|U|-|S|)+2|S|=2|P|.
$$

Both covers meet every triangle. The cheaper one uses at most $|P|$
additional packed legs, as claimed.

**Editorial correction after review.** In rows 2 and 29 the earlier report called $sd$ a base. In $s:zd[x]$ this edge is a leg. It still determines the owner uniquely by edge-disjointness.
