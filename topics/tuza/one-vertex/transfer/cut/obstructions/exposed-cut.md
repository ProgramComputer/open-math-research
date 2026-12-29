# A vertex cut and a matching of column legs

Partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Agent-assisted research note. [Independent review](../menger-review.md). No formal verification. This argument concerns the restricted matching transfer with independent active heads and a two-head packing. It does not resolve Tuza's conjecture.

## Theorem

Let $`F`$ be a finite simple graph, $`U`$ a set of its vertices called heads, and $`M`$ a matching of edges with endpoints outside $`U`$. A new vertex $`x`$ is joined exactly to $`U`$. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Fix $`q`$ edge-disjoint triangles of $`F-M`$, each with exactly two heads. Assume that $`F[U]`$ is triangle-free and that the heads occurring in one-head triangles of $`F-M`$ form an independent set $`A`$ in $`F[U]`$. Then

$$
\tau(F+xU)\le 2q.
$$

There is no bound on the number of active heads, the number of owners at a tip or the occurrence of directed cycles.

## Why two matchings help

Use the [incidence graph](../../potential.md) to pay for a cover. The obstacle is lifting a matching through a tip where one column leg is already in use. An incidence at that tip need not be paid for by a triangle at the same tip. Instead, a minimum vertex cut bounds the total number of difficult incidences. Each disjoint path certifying the cut offers two or more places to insert one triangle. A second matching chooses these triangles simultaneously. Its right vertices are actual column legs, so interference at a common tip is accounted for directly.

## Terminology and short exchanges

A packed triangle $`abR`$ with heads $`a,b`$ and exterior tip $`R`$ is an owner. Its head edge is its base. Its other two edges are legs. A leg outside the packing is free. A different triangle $`abT`$ with exterior $`T`$ is an alternate on the same base. Call the active heads in $`A`$ rows and the other heads columns. A row owner has exactly one row by independence, so its base is denoted $`ab`$ with row $`a`$ and column $`b`$.

A one-head triangle $`aRS`$ is a contact, with exterior label $`RS`$. It is ordinary if $`RS`$ is outside $`M`$. A row base $`ab`$ with owner $`abR`$ is required if an ordinary contact uses $`aR`$. It is forbidden if some alternate $`abT`$ has $`aT`$ free. The required and forbidden base sets are $`P`$ and $`N`$.

Every head edge is a packed base, since otherwise the new triangle through $`x`$ on it would augment the packing in $`K=(F-M)+xU`$. There is no wholly exterior triangle in $`F`$ since we could append it. Every ordinary contact has both legs packed. If neither is packed, append it. If just one is packed, replace its owner by the contact and the triangle through $`x`$ on the owner's base in $`K`$.

We will use the following two short exchanges. They also follow from the [separate-block argument](../../ordered.md#which-legs-will-be-paid-together). We include details because the displaced owners need not have active heads here.

1. No required base is forbidden. Suppose $`abR`$ has an ordinary contact $`aRS`$ and a free alternate $`abT`$ in the sense that $`aT`$ is free. Let $`ahS`$ be the partner owner. Replace $`abR,ahS`$ by $`aRS,xah,abT`$. If $`bT`$ was packed in $`bdT`$, replace that owner by $`xbd`$ too. The auxiliary head $`d`$ is different from $`a`$ by uniqueness of the base $`ab`$, and from $`h`$ by triangle-freeness on heads. This gains one in $`K`$.
2. There is no alternate $`abT`$ from a required base $`ab`$ to a row leg with forbidden owner $`acT`$. Suppose otherwise. As above use $`abR,aRS,ahS`$. Write $`acV`$ for an alternate with $`aV`$ free. The tips $`R,S,T,V`$ are distinct because the first two row legs are required, the third forbidden, and the fourth free. In $`K`$ replace $`abR,ahS,acT`$ by $`aRS,xah,abT,acV`$. If $`bT`$ belongs to $`bdT`$ or $`cV`$ belongs to $`ceV`$, remove each such owner as well. The auxiliary heads avoid $`a`$ by base uniqueness and avoid all three neighbors $`b,h,c`$ of $`a`$ by simplicity and triangle-freeness. Replace the removed auxiliary owners by $`xbd,xce`$ respectively, using just those that apply. If both occur with $`d=e`$, instead use $`xbd,cdT`$. In this last case the legs $`cT,dT`$ were freed by removing $`acT,bdT`$. All inserted bases are distinct, the spokes are disjoint, and the only inserted exterior edge is $`RS`$. Again the gain is one, impossible.

## Fixing the exposed tips and the switch cut

Call an exterior vertex exposed if it is an endpoint of a label in $`M`$ having a contact at a column head. Both endpoints are exposed in that case. On every such label designate one column contact in advance. When the label occurs in a matching we will use this contact, regardless of how the label was matched. This forces all contacts kept at exposed tips to avoid inactive row legs.

Build a digraph on all row bases. For each alternate $`abT`$ at an exposed tip with $`aT`$ packed in $`acT`$, draw the arc $`ab\to ac`$. There is no condition on the other leg $`bT`$. In particular it can be free. Arcs always stay in one row.

Let $`C`$ be a smallest vertex set meeting every directed path from $`P`$ to $`N`$, allowing deletion of endpoints. By the vertex form of Menger's theorem there are $`|C|`$ pairwise vertex-disjoint such paths, including disjoint endpoints. Equivalently split every vertex into an input and output joined by a capacity-one arc, give the original arcs and the super-source and super-sink connections capacity greater than the number of bases, and use integral max-flow min-cut.

Let $`S`$ consist of $`P`$ together with the vertices reachable from $`P\setminus C`$ after deleting $`C`$. This contains every required base and no forbidden base. Every arc from $`S`$ to its complement meets $`C`$. Otherwise its tail would be reachable after deletion, hence so would its head.

## Incidences

For each row owner $`acT`$ with base in $`S`$ call the leg $`aT`$ available. For an alternate $`abT`$ on a base in $`S`$, if $`aT`$ is unavailable it must be packed, since $`ab`$ is not forbidden. Its owner is retained, meaning its base is outside $`S`$. Call each such leg $`aT`$ a terminal. Its mate is the other leg of its owner, on a column. Neither leg of this owner belongs to an ordinary contact.

Make the bipartite graph as follows.

* Use a right vertex for each contact label, and a right vertex for each base in $`S`$.
* A contact containing a terminal joins its label to a left vertex for that terminal. Choose one terminal if there are two. Otherwise join its label to a left vertex for its head if it contains an available leg. In all other cases use a private left vertex of degree one for the contact.
* Every alternate $`abT`$ on a base in $`S`$ with terminal $`aT`$ joins that terminal on the left to $`ab`$ on the right.

Ordinary contacts join their own rows. A private incidence represents a contact on $`M`$ with no active or terminal leg.

## The first matching and its exceptions

Fix a matching in this graph. Set aside its terminal-to-base incidences at exposed tips. Their number is at most $`|C|`$. Each is an arc crossing the cut from $`S`$ to its complement. Their tails are distinct by the matched bases. Their heads are distinct because a terminal determines its native row base and conversely. No head is any tail because the two sides of the cut are disjoint. Every such arc meets $`C`$.

Lift all the remaining incidences as follows.

* For each matched label with a designated column contact, take that contact, even if the incidence was assigned to a terminal. Do not also insert that terminal's owner.
* For every other matched incidence at a head or a private vertex take the supplying contact.
* For each remaining matched terminal take its native owner. These owners all have unexposed tips. Indeed a matched terminal-to-base incidence at an exposed tip was set aside, and a terminal matched to a label at an exposed tip must use the unique edge of $`M`$ there. That label has a designated contact.

The kept contacts have distinct labels and are edge-disjoint. The ordinary contacts and those kept at head vertices have distinct heads. Contacts on $`M`$ at private vertices have no active leg, and designated contacts are on columns. Neither can interfere with ordinary contacts. Distinct labels from $`M`$ have disjoint exterior endpoints.

No kept contact uses the row leg of a selected native terminal owner. This follows from terminal priority for the supplying contacts and from the column choice for designated contacts. A terminal owner is inactive and its column leg is at an unexposed tip, so this leg is also safe from all kept contacts. Distinct matched terminals give distinct owners. We have therefore obtained one triangle per incidence outside the set-aside group.

## The second matching

Trim the disjoint paths given by Menger to have no internal vertex in $`P\cup N`$. By the two short exchanges each trimmed path has at least two arcs. Call each vertex after the first a slot. A slot is an owner $`acT`$ at an exposed tip, with inactive row leg $`aT`$. Its incoming arc on the path comes from a base $`ab`$. The two triangles

$$
acT,\qquad abT
$$

are possible choices for this slot. They use the same row leg and two different column legs. The row leg is unused by the first lift. Ordinary contacts avoid it by inactivity, the only kept contacts on $`M`$ at exposed tips are column contacts, and the terminal owners used in the first lift have unexposed tips.

At a fixed exposed tip at most one column leg is used by the first lift. Indeed no ordinary contact uses a column and at most one designated contact uses this tip. Drop that column leg, if present, from the choices. The bases of both choices at every slot are free for this purpose. They are path vertices. Each such vertex is either initially required or has its native owner at an exposed tip. None is a retained terminal base at an unexposed tip. Contacts use no bases.

Join each trimmed path to all the still available column legs at its slots. Retain a witnessing triangle for each adjacency. For any subfamily of $`p`$ paths there are at least $`2p`$ slots. If $`k`$ of these slots lie at one tip, their native column legs are distinct. For $`k\ge 2`$, at least $`k-1\ge k/2`$ of these legs are available. For $`k=1`$ at least one of the two column legs is available. Since column legs at different tips are different edges, summation gives at least $`p`$ neighbors. Hall's theorem gives distinct column legs, one for each path.

Use the witnessing triangles. Their column legs are distinct by the second matching. Their row legs are distinct because slots belong to distinct owners in the given packing. Their bases are distinct because only one triangle is taken per path and the paths are vertex-disjoint. Row legs cannot be column legs by independence of the active heads. These triangles are mutually edge-disjoint and disjoint from the first lift. They supply $`|C|`$ more triangles in $`F`$, enough for all the incidences set aside. The incidence matching therefore has size at most $`q`$.

## Cover

By König's theorem obtain a vertex cover of the incidence graph of size at most $`q`$. Replace any selected private vertex by its sole neighbor. Pay for the selected vertices as actual contact labels, switched bases, terminal legs and spokes from $`x`$ to selected row heads. In addition pay once per owner. Use its base unless it belongs to $`S`$ and its row head was selected, in which case use its available row leg.

All contacts are covered by their incidences. A base not purchased has its triangle through $`x`$ covered by the row spoke. Its native triangle and every alternate with an available row leg are covered by the corresponding leg purchase. Every other alternate has a terminal incidence, which pays for either its terminal leg or its base. No triangle lies wholly among heads or wholly among exterior vertices. This proves the stated bound.
