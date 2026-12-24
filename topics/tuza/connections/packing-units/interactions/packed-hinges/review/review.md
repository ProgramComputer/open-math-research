# Independent review of packed hinges and private four-cliques

Agent-assisted, independent, nonblind review on 24 December 2026. I read
the [proposal](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/interactions/packed-hinges/argument.md),
the checker and the adjacent
[all-leg proof](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/interactions/all-leg/argument.md)
at commit `d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d`. I independently
extended the earlier all-leg review calculation to include private
four-cliques. No Lean or Rocq verification is claimed.

**Verdict.** The partial theorem and its deletion corollary pass with
one clarification to the pair rule. The checker already implements the
necessary convention. I found no further mathematical gap.

## Clarification required for the fourth edge

A reciprocal pair $a:zb[x],a:xc[z]$ has fourth edge $bc$. **Dead**
means that $bc$ is absent or an ordinary base. **Live** includes a
red edge, an ordinary leg and any packed edge of a clique owner.
The last case is new. Importing the old all-leg vocabulary alone leaves
it unclassified. The function `dead` in the proposal correctly considers
clique ownership when trying to make the edge live.

This distinction can affect coverage. Take exactly the edges described
by `azbx axcz bcde+`. The three packed triangles are $azb,axc,bcd$.
The red edges are $xz,bx,cz,be,ce,de$. The actual graph has 14 triangles
and no four mutually edge-disjoint triangles. Its pages are
$bce,bde,bxz,cde,cxz$. The two ordinary owners form a reciprocal pair, and $bc$ is
a clique edge. The bases $bz,cx$, opposite clique edges $bd,ce$ and the
central legs $az,ax$ miss $abc$. Buying either side of the reciprocal
pair instead covers the graph. The [direct check](fourth_review.py)
reconstructs the graph and tests all four-element families of triangles.
This example explains the extra live case and leaves the stated theorem
intact.

## Scope and first reductions

Suppose a finite simple graph has a maximum edge-disjoint triangle
packing of size $k$, each packed triangle has a page, and each ordinary
owner has a chosen page whose hinge is an ordinary leg or a packed edge
of a clique owner. Then $2k$ edges suffice to meet all triangles.
[AI Math Experiments, TUZA-18, Candidate T1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md)
instead requires every owner to have pages at exactly one packed edge
and seeks a cover within the packed edges. Here the ordinary owners
must still admit the prescribed hinge choices and the payment for a
clique can use an unpacked edge. The proof does not settle general T1
or Tuza's conjecture.

Two pages on different edges of one owner with distinct tips would be
edge-disjoint, increasing the packing upon removal of that owner. Hence
if two packed edges support pages there is a common tip, red-adjacent
to all three owner vertices. The third edge has a page and every page
has that same tip. Two opposite edges of this four-clique meet all four
triangles in it. Sharing red edges with another clique cannot interfere
with this choice.

Ordinary owners pay their bases. An ordinary owner pointing to a clique
owner is unpaired. Its hinge is bought in both covers like every other
unpaired hinge. Reciprocal pairs consist of ordinary owners with common
apex. Buying one side meets every triangle using both sides. Central
legs alone suffice in a dead pair because an escape would need both
fringes and their fourth edge.

An uncovered triangle cannot be all red, contain a base, be a page,
or use two edges from the same owner. If every packed edge comes from
an ordinary owner, the all-leg common-head argument applies. A shared
red edge with a chosen page forces the other leg to be its hinge.
Otherwise replacing the contributing owners by their pages and the
triangle would augment the packing unless two pages share an edge.
Each pair of contributing owners meets at exactly one vertex. A common base
endpoint permits an intersection only at an equal tip, a mixed
apex and base endpoint cannot give one, and two apices would force a
reciprocal pair. This argument never needs the target of an unpaired
arrow to be ordinary.

## Independent enumeration and joins

[The second checker](join_review.py) adapts the
[independent all-leg checker](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/interactions/all-leg/review/verify_review.py).
It imports no proposed code or case lists. The word `abcd` supplies
packed $abc$, base $bc$, red $bd,cd$ and required hinge $ad$.
The word `abcd+` supplies packed $abc$ and red $ad,bd,cd$, without
a required hinge. At a required edge the checker reuses any assigned
owner. Otherwise it tries both directions for an ordinary owner and
one ordering for a clique edge whose packed endpoints are symmetric.
Each further vertex can be an old vertex or one fresh name. Later
choices can reuse the new name. This suffices up to relabeling in
arbitrary graph order.

Repeated packed edges and incompatible edge types are ruled out.
An ordinary hinge cannot be a red edge or an ordinary base. Two red
edges cannot close on a red edge or an ordinary leg, but they can close
on a hinge with no assigned owner or a clique edge. A compulsory
payment excludes a protected contact only when the target's fixed
owner and tip already establish nonreciprocity. With $j$ exposed owners
the augmentation test uses only their packed edges and the known red
edges. Unexposed owners can therefore stay in place. My search removes
classes of mutually edge-intersecting triangles to find candidates that
a larger packing must use. It branches over the remaining choices and
directly checks every successful witness. A missed augmentation would
only retain more cases.

The two head owners $v:zt[x],s:zd[x]$ have six distinct letters.
A packed ordinary connector can be directed from $s$ to $v$ by
interchanging the two heads. A clique connector is unoriented. The
checker keeps all red orientations. Closing the two hinges, then
all hinges of the enlarged list, produces 42 ordinary configurations
and six with a clique. Two reflected red configurations repeat rows 2
and 5. Rows 1 and 3 also reflect, so one suffices when testing requests.
After the first two duplicates are removed the 46 cases match the
proposed list. A further closure at rows 29, 30, 31 and 32 gives
respectively `btix`, `xaib`, no extension and `scib`.

The proposal extends a configuration locally at a requested fringe.
My calculation instead superimposes an entire independently generated
request row. It identifies the pair apex, both central endpoints and
both fringe endpoints with the required orientation. It maps all
remaining labels injectively into existing vertices or fresh vertices.
Two ordinary words can represent the same owner exactly when their
apex, unordered base and chosen tip agree. For a clique the packed
triple is unordered and the tip must agree. The combined graph is
retested, keeping all preceding contacts protected. In rows 12 and
19 a central connector triggers a request only in the presence of a
mandate on its opposite side. The checker joins an entire mandate row
there as well. This tests dependencies between requests without any
assumption about disjoint neighborhoods.

## New contacts and old simultaneous choices

Start with clique edge $sv$ in `svab+` and a vertex $z$ outside that
clique. The case of two additional red edges is a page. My check tests
both possible locations of one further red edge and the case of three
packed edges. It removes already paid triangles and sends ordinary
incoming legs with a common tip to the common-head calculation. The
only other surviving configuration is `svab+ zvcb zsdb`. Its three
closures have the following central legs.

| Additional words | Central legs retained in both covers |
| --- | --- |
| `zbea zafb` | $zb,za$ |
| `zbes` | $zb,zs$ |
| `zbev` | $zb,zv$ |

The pair is dead and neither side has a possible request in any of
these configurations. Mandates always have live fourth edge, so they
are also excluded. In the last two cases a central leg meets $svz$.
In the first case the owners of the two outgoing legs are unpaired.
Their common hinge $zb$ is paid by the pair. Use the $zv$ and $zs$ slots to buy
those legs in different covers. A primary O use of $zv$ would require
an ordinary owner with base $va$ because $a$ is the tip of the owner
of $zb$. Row 32 as a secondary use would also require this base.
The edge $va$ belongs to the clique instead. The other secondary
slots are compulsory and the special triangle avoids those. A second
special use of the same slot must involve the unique clique owning
$va$, which fixes $s$. It is the same triangle. The $zs$ case follows
by swapping $s,v$.

Among the new common-head rows, 41, 42, 44 and 45 have O and L heads.
They request the fringe and charge the O slot in any missing cover.
The connectors are ordinary unpaired legs or clique edges, so no
special reversal or central connector test arises. Rows 43 and 46 have
two central heads. The first central head cannot lose its payment.

All 46 paired head occurrences have dead fourth edge. The mandatory
rows 7 and 20 use a fourth edge directed $v$ to $x$. Mandating the
opposite side would reverse that same leg. The central connectors in
27, 28, 33 and 34 cannot be dropped. The same conclusion also holds
in rows 39 and 40. The only simultaneous central-head losses arise in
row 22. I found nine placements of requests $(14,9)$ and nine of
$(18,9)$ in order $v,s$. The inward connector at $v$ can itself be
paired. Neither side at $v$ can have an additional request of type 9.
The pair at $s$ does have such a request. The two opposite selections
compare the same endpoints $x,z$ with opposite conventions, so these
losses occur in different covers. This independently confirms that
the earlier row 22 correction survives the extension.

## Budget and deletion

The check finds 28 supported charging positions in the common-head
calculation. Each has its hinge paid by a dead pair that cannot lose
the indicated central leg. An O primary slot determines the other
base through the hinge owner's tip. An I primary slot determines the
other apex. Thus each fixes the contact. Use the orientation of the
all-leg charging table, with the O head at $v$. In rows 2 and 29 the
secondary slot $xs$ fixes $d$ through the hinge owner's tip and hence
the owner of leg $sd$ and the purchase $sz$. In row 30 the same
slot first fixes base $sa$, then apex $v$, then $d$ via $vx$.
The I and O slot types are distinct. These slots are compulsory,
so they cannot be primary slots of retained contacts. The row 32
secondary slot always buys itself in cover one. Its hypothetical
primary use would force a compulsory connector, already excluded.
The extra O primary slots obey the same uniqueness argument.

With $m$ ordinary owners the two covers together cost at most $2m$
for ordinary bases and $2m$ for the remaining ordinary payments.
A pair spends four payments across the covers. Each unpaired owner
retains two hinge payments or gets at most two slots when a pair pays
its hinge twice. Clique owners add at most $4(k-m)$ across both
covers. One cover hence has size at most $2k$.

For the deletion corollary, now let $m$ count **all** surviving owners.
Deleting exactly the packed edges of discarded owners keeps the red
edge set fixed. All surviving pages and their hinge choices can still
be read from the original graph with the target restricted to surviving
owners. Any larger residual packing would combine with the discarded
triangles to contradict maximal size. Every feasible subset survives
each deletion stage because every required target in the subset is
still available. At termination the survivors themselves are feasible.
Paying the discarded packed edges and covering the rest gives
$3(k-m)+2m=3k-m$.

## Reproduction

I used Python 3.13.5 with assertions enabled. The proposed
`python3 -B check.py` reproduced `check.log` byte for byte. Both
adjacent all-leg computations also reproduced their logs. Python 3.10
or later suffices for the independent checks. Run these commands in
this directory.

```sh
python3 -B fourth_review.py | diff -u fourth_review.log -
python3 -B join_review.py | diff -u join_review.log -
```

Expect no differences. The [fourth-edge output](fourth_review.log)
and [join output](join_review.log) end in `PASS`. The joins took
several minutes on the review machine.
