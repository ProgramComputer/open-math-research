# Independent review of mixed hinges with a red connector

Agent-assisted, independent, nonblind review on 24 December 2026. I read the
[proposed argument](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/interactions/two-leg/argument.md)
and its checker at commit `d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d`.
I wrote separate checks of the local alternatives and the slot collisions.
No Lean or Rocq verification is claimed.

**Verdict.** The stated partial theorem passes. I found no mathematical
gap. Fix a maximum edge-disjoint triangle packing of size $k$ in a finite
simple graph. Assume each packed triangle has pages on exactly one edge.
Choose a page at each owner once and for all. The bases and at most $k$
legs meet all triangles with an unpacked edge, all triangles containing a
chosen nonreciprocal leg hinge and all triangles using legs from both
members of a reciprocal pair. The proof meets those requirements
simultaneously. If the graph of legs has no triangles, this gives the
full desired cover for that packing.

## Comparison with the original target

[AI Math Experiments, TUZA-18, Candidate T1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md)
requires a cover of all triangles surviving deletion of the bases by
at most $k$ of the $2k$ legs. There is no global restriction on how tips,
apices or base endpoints can coincide at different owners.
[TUZA-19, Private-apex fibres](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-19/notes/packing_routes_private_fibre_gate.md)
distinguishes the constraints with two legs from the triangles of three
legs. The proposed result gives the whole two-leg part, including
triangles whose leg owners have different chosen tips. Hinge payments
handle these before the common-head reduction. The complementary set
of at least $k$ legs avoids all the realized two-leg constraints. It could still contain a triangle
of three legs. The argument leaves general T1 and Tuza's conjecture open.

## Reduction and payments

Unpacked edges are red. A triangle of red edges increases the packing.
A page uses a base and is already covered. Two edges of one packed
triangle determine that triangle, so an unpaid two-leg triangle uses
distinct owners. The chosen page of $v:zt[x]$ has red edges $xz,xt$.
Its hinge $vx$ cannot be red because that would also give a page on
$vz$. Thus each hinge is absent, is a base or is a leg.

If the chosen page shares the red edge of a two-leg triangle, the other
leg is the hinge. A nonreciprocal arrow buys that hinge in both covers.
In a reciprocal pair the two apices agree, since both must belong to
the intersection of the two owners and that intersection has size one.
For $a:zb[x],a:xc[z]$, selecting one side buys both its legs. Buying
both central legs $az,ax$ instead can miss only the combination $ab,ac$.
That choice is made only when $bc$ is absent or a purchased base.
These choices cover the reciprocal case.

Otherwise replace both contributing owners by the triangle and their
chosen pages. Maximum packing forces two pages to intersect in an edge.
At the one shared vertex of the owners, a base endpoint has a red edge
to its tip. This prevents that tip from being another vertex of the
other owner. Thus two base endpoints can give an intersection only
with equal tips, and one apex and one base endpoint cannot give an
intersection. Two apices would require each tip to lie on the opposite
base, giving a reciprocal pair. This verifies the reduction to the
common head and six distinct vertices without assuming all hinges
are legs. The same replacement with three contributing owners proves
the claimed necessary form of any remaining three-leg triangle.

## Reconstructing the local cases

[The independent atlas check](atlas_review.py) starts with the two head
owners and the red connector. It exposes all distinct hinges of that
list, then all hinges of the enlarged list. Each unresolved hinge may be
free or belong to an ordinary owner in either orientation. The owner and
its page are reused whenever present. At each extension the checker
chooses the positions occupied by new labels and injects all remaining
positions into the old labels. Fresh labels are named in order of first
appearance. This runs both orientations even for mixed cases. It gives
23 ordered configurations. The eight unlisted reflections are
`AN BN LN MN ON uA uM uO`. The other 15 match the proposed table. I checked all 23 against the
listed words and free hinges up to these reflections, renaming fresh
vertices and interchanging the endpoints of an unordered base.

Both independent checks reject conflicting packed edges, illegal red
edges, a leg on a declared free hinge, all-red triangles, pages on legs
and protected contacts containing a known compulsory hinge. Determining
that a hinge is compulsory requires knowing its owner and that owner's
tip. No still unassigned hinge is presumed to be a leg. In particular a
free hinge can have common red neighbors. To test an augmentation,
[the shared search](slot_review.py) enumerates triangles of the exposed
packed edges and known red edges, then branches on disjoint edge masks.
It checks each successful witness directly. With $j$ exposed owners,
$j+1$ such triangles suffice because every untouched packed member can
remain in place. The proposed search uses a different ordering and
rechecks its own witnesses. Missing an augmentation would only enlarge
the list of configurations.

For a live fourth edge, the atlas tries red and every possible leg
ownership. For a request opposite a central leg it attaches the entire
contact using that fringe and the prescribed tip. It retains the original
contact and all earlier assignments. In row 13 the two heads cannot both
lose their payments, even allowing either side's pair to be live. At
row 14 the central head is always paid twice. Every unpaired owner used
with a central hinge has that hinge in a dead pair without an opposite
request. These tests are valid even when other incoming arrows exist.

## Ruling out collisions

A single payer is kept for each compulsory leg unless the pair rule
already pays it twice. For a free target, use a payer at the target's
apex whenever one exists. At a primary A or O leg the hinge owner's
tip fixes the other base, hence the partner owner. At a B or I leg
it fixes the opposite apex, hence the other leg. Each incidence of
these kinds fixes its contact.

In rows 9 and 10 the owner $E=x:sb[v]$ and the first head owner both
point to $vx$. In row 9 the first owner has the preferred apex and
$E$ does not. In row 10 the pair already pays $vx$. Thus $E$ has a
spare slot at $xs$. The hinge owner's tip $d$ and the leg $sd$ fix the
other owner, so repeated uses always buy $sz$ in cover one. The slot
edge $xs$ is compulsory. It cannot be a primary head on a retained
contact. No free-owner slot is used in this secondary role.

The independent [slot test](slot_review.py) attaches complete contact
templates to $v:xa[d]$. At endpoint $y$ it uses the following words.

| Mode | Head owners | Red connector |
| --- | --- | --- |
| Direct | The root and $s:yt[d]$ | $vs$ |
| Forward | $v:zt[y],s:zd[y]$ | $vs$ |
| Reverse | $y:zt[v],d:zb[v]$ | $yd$ |

In each row the six letters of the contact are distinct. Extra letters
can coincide with previously used names, including the opposite
endpoint of the root, subject to feasibility. The reverse connector
already belongs to the root page. Direct and delegated use cannot mix
on a slot because a delegated slot is compulsory. Only one payer can
delegate to that slot. The test tries all nine pairs of modes. It
requires a repeated use at the first slot to have a distinct contact
and the same payer. Interchanging the root endpoints covers repetition
at the second slot. Only reverse with reverse permits repetition.

For each of the eight reverse placements the two partners at apex $d$
are distinct. Each shares just one vertex with the repeated payer.
They are free because their hinge is $dv$. The test tries every mode
at the other slot of the first partner and then of the second. It
allows even a contact already exposed elsewhere to witness activity.
There are four placements with the first extra slot active, including
one reusing an existing contact. None permits both extra slots active.
Consequently at least one partner has just its direct slot active and
can use both payments on that leg. The proposed checker also allows
this overlap in its two calls to `ask`.

Make all such double payments based on the original activity and erase
the contacts they cover twice. A free owner with one delegated slot has
at most two contacts from one payer, one per payer leg. If both slots
were active, the reverse check ensures every repeated charge has lost
at least one contact. This argument does not require an iterative choice
of erasure order. All remaining charges fit. A paired head already gives
one payment, and any missing payment uses the other head. Two unpaired
heads supply opposite covers. The secondary charge in rows 9 and 10
always takes its specified cover.

Each reciprocal pair costs four purchases across both covers. Each other
owner contributes at most two, either as retained hinge payments or as
spare slots. The total beyond the bases is at most $2k$ across the two
covers. Each cover meets every required triangle, so one uses at most
$k$ additional legs. Neither cover individually needs a one-leg quota
per owner.

## Reproduction

I used Python 3.13.5 with assertions enabled and no third-party packages.
The proposed `python3 -B check.py` reproduced `check.log` byte for byte.
I also reproduced both adjacent all-leg logs. With Python 3.10 or later
run the independent checks in this directory.

```sh
python3 -B atlas_review.py | diff -u atlas_review.log -
python3 -B slot_review.py | diff -u slot_review.log -
```

Expect no differences. The [atlas output](atlas_review.log) and
[slot output](slot_review.log) end in `PASS`. No graph-order cutoff or
data from the proposed checker is used in these checks.
