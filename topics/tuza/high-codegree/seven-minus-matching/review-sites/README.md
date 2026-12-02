# Independent three-coordinate site review

**Verdict: accepted, 2 December 2026.** The complete unpruned domain has
1,295 types. All 3,885 local-coordinate witnesses are checked. The three
costs sum to at most one except at four explicitly listed types, each of
which has a directly checked ordinary singleton reduction. **Lean/Rocq
verification: ⬜ None.** This is an agent-assisted, non-blind local review;
the global transfer and averaging are reviewed separately.

## Geometry and the caps actually used

The seven-vertex core is an induced $K_7$ with two independent edges
missing. The three vertices incident to neither missing edge are called
the distinguished centers. Only the following caps are needed:

* each distinguished center has degree at most eleven;
* every edge incident to a distinguished center has triangle-codegree
  at most five.

No degree or codegree cap elsewhere is used by this local proof. The
global parent argument handles cores with additional edges separately.

An edge joining two distinguished centers already has five internal
common neighbors, so it has no external common neighbor. Thus the three
centers have pairwise disjoint exterior neighborhoods. An edge from a
center to one of the other four core vertices, called rim vertices, has
four internal common neighbors and at most one exterior common neighbor.

Fix one distinguished center $c$. Its six core neighbors leave at most
five exterior neighbors. Write $P$ for the graph on five padded exterior
positions. Each of the four rim vertices has either one contact in those
positions or none. Its contact is recorded by $a_i\in\{0,\ldots,5\}$;
the value five is a sentinel for no contact, not a sixth exterior vertex.

If an incident edge lies in zero or one triangles, an immediate reduction
exists: delete a triangle-free edge, or pack the unique triangle and
select its other two edges. Therefore an irreducible graph can be assumed
to have codegree at least two on every incident edge. With
$n_v=|\{i:a_i=v\}|$, the complete local domain is

$$
d_P(v)+n_v=0\quad\text{or}\quad2\leq d_P(v)+n_v\leq5.
$$

The zero case represents an absent padded position. A position with no
exterior edge but two or more rim contacts is present. No connectedness
or further clique-free assumption is imposed. In particular the domain
is conservative even if an earlier parent theorem supplies more
exclusions.

The full link is a six-vertex $K_6$ minus the two rim nonedges, together
with every active exterior position, its contacts, and all edges of $P$.
It omits no triangle at $c$.

## Independent census and labelled order

The implementation starts with all $2^{10}\cdot6^4=1,327,104$ labelled
pairs $(P,a)$ and retains 593,219 admissible ones. It takes a one-stage
quotient under the full $S_5$ on exterior positions and the order-eight
rim group preserving the two missing rim pairs. Adjacent exterior
transpositions, the two swaps within the missing pairs, and a swap of
the pairs generate the action. The result is 1,295 orbits.

This differs from the producer's graph-first quotient followed by
$\mathrm{Aut}(P)$ and rim symmetries on the contacts. The canonical
representatives agree exactly in the original audit. Padding is included
in the exterior action, so absent isolated positions do not introduce
an arbitrary label. The smaller group on the rim preserves the missing
pairs rather than incorrectly identifying all rim permutations.

A type is recorded as `(exterior_mask,a0,a1,a2,a3)`. Exterior edge-mask
bits are in this order:

```text
01 02 03 04 12 13 14 23 24 34
```

Rim coordinates $0,1$ form one missing pair and $2,3$ the other. This
same order is used for all boundary masks.

## The local boundary recipes

The initial core packing lies wholly on the seven core vertices. At the
fixed center, `free` marks the center–rim edges not spent by that packing.
`required` marks those center–rim edges not selected by the core cover.
All center–rim edges are marked. Internal core triangles are assumed
covered by the global core cover. A required contact triangle therefore
needs a selected exterior edge, if its contact exists.

Choose a subset $T$ of the free rim coordinates having actual contacts
and distinct contact positions. Pack their contact triangles and select
their rim–exterior edges. Let $W$ be their exterior positions and let
$Q$ be the exterior positions contacted by the required rim coordinates
outside $T$. Each contact triangle supplies two packing credits and
costs one selected rim–exterior edge. Hence it initially contributes
$-|T|$ to the local deficit.

There are two choices for the remaining exterior star.

**Mark all exterior spokes.** Choose an exterior triangle packing $R$, a
matching $M$ in $P-E(R)$ avoiding $W$, and an exterior vertex cover $U$
containing $Q$ such that it covers $E(P)\setminus(E(R)\cup M)$. Pack
$R$ and the center triangles on $M$; select their exterior edges and the
spokes to $U$. The total additional cost is

$$
-|T|+|R|+|U|-|M|.
$$

**Leave all exterior spokes unmarked.** Select the spokes to $W\cup Q$,
pack a maximum matching of center triangles on $P[Q\setminus W]$, and
select its matching edges. All new triangles' unmarked edges are
selected; the contact-packed spokes in $W$ are selected too. The cost is

$$
-|T|+|W\cup Q|-\nu_m(P[Q\setminus W]).
$$

Take the minimum of these recipes over admissible $T$. The first recipe
covers every two-exterior-vertex triangle at the center. In either
recipe each required contact triangle is covered by its selected
rim–exterior edge when packed, or by a spoke to $Q$ otherwise. Contact
triangles on nonrequired rim edges are already covered by the core
cover. Every packed edge outside the chosen marked star is selected.

The checker reconstructs each recipe as actual triangles and edges. It
checks all relevant marked-edge triangles using a core cover selecting
all core edges except the required center–rim edges. This realizes the
abstract boundary without assuming the numerical global templates.
The paper argument above applies to any actual core cover that supplies
the stated internal coverage and boundary.

All unseen vertices and edges are harmless to this local extension:
the full neighborhood of $c$ is recorded, and every packed edge outside
its marked star is selected. Cross-center exterior neighborhoods are
disjoint. New exterior matchings, exterior triangles, contacts and spokes
from different centers cannot reuse an edge; initial core edges are
avoided through the free mask. Edges away from the distinguished centers
may lie in arbitrarily many triangles.

## The three-coordinate assertion

Let $p(f,q)$ be the minimum recipe cost above. The independently checked
assertion is

$$
p(0,0)+p(0,15)+p(15,15)\leq1
$$

for every admissible unpruned type except

```text
(0,  0,0,1,1)
(0,  0,1,0,1)
(19, 3,3,4,4)
(19, 3,4,3,4).
```

Each exceptional cost triple is $(0,2,0)$. The exterior mask nineteen
is a triangle on positions $0,1,2$; its two pages are isolated positions
$3,4$. The two contact patterns are the opposite-pair and crossing-pair
partitions of the four rim vertices. In all cases there are two isolated
pages seeing two rim vertices each, with either no other exterior edge
or a disjoint private triangle.

| Three-cost sum | Unpruned types |
|---|---:|
| $-4$ | 1 |
| $-3$ | 7 |
| $-2$ | 85 |
| $-1$ | 339 |
| $0$ | 450 |
| $1$ | 409 |
| $2$ | 4 |

The first-mode prices are independently reconstructed by enumerating
covers and completing forced matchings, while the producer enumerates
matchings and then covers. All matchings and triangle packings on five
positions are independently enumerated. Every one of the 3,885 selected
coordinate witnesses is checked as an actual packing and cover, not
accepted from a stored optimizer status.

## Four explicit ordinary singleton reductions

Use ambient labels: center $0$, the other distinguished centers $1,2$,
rim vertices $3,4,5,6$, missing edges $34,56$, and exterior position $i$
labelled $7+i$.

In the link choose $Q$ to contain all four rim vertices. Pair the two
other distinguished centers in a matching, pair one rim contact with
each page, and pair the two remaining adjacent rim vertices. For a
private-triangle variant, also match one private-triangle edge and add
the third private vertex to $Q$.

The literal choices are in
[exception-certificates.json](exception-certificates.json). In the first
two cases $|M|=|Q|=4$, and in the latter two $|M|=|Q|=5$. Every link
edge outside $Q$ belongs to $M$. Consequently the ambient packing
$\{0ab:ab\in M\}$ and selected edges $M\cup\{0q:q\in Q\}$ cover
every triangle at the center, select all packed edges outside the center,
and have exactly two selected edges per triangle. No augmented link
triangle packing is needed.

These are standard [Puleo reductions](https://doi.org/10.1016/j.ejc.2015.03.006)
toward [Tuza's inequality](https://doi.org/10.1007/BF01787705). Arbitrary
triangles on the selected matching edges do not affect extension from
the remaining graph.

## Offline read-only reproduction and scope

From this directory:

```sh
python3 check.py
```

Only the Python 3 standard library is needed. The checker independently
regenerates the entire unpruned domain, reconstructs the three prices,
checks all 3,885 local witnesses, verifies the exact four exceptions,
and directly checks the four literal ordinary singleton reductions.
The default is read-only and has no scratch, producer or compiler
dependency. [recorded-run.json](recorded-run.json) records the counts,
runtime, and hashes of the code and literal certificates.

Use `--output PATH` to save a result, or `--export-prices PATH` to save
the 1,295 three-cost rows. Producer comparisons are optional:
`--compare-scratch PATH` compares its `site-input` and the three
coordinates in its `prices` table. The original audit matched all 843
producer surviving rows. The proof here does not require that pruning:
the full 452 singleton removals, 1,654 oriented rows, and 204 Pareto
maxima were deliberately not audited after the simplification.

This review read the proposed method and is not blind. Its conclusion
is the local domain/three-coordinate assertion and four reductions
above. Global cyclic averaging, core-cover budgets, and a full
seven-vertex-core theorem are outside its scope. No Lean/Rocq statement,
full Tuza resolution, priority claim, git action or external action is
asserted.
