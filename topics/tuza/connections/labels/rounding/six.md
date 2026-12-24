# A forbidden system of six type 3 owners

Lemma for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 24 December 2026. ProgramComputer with OpenAI Codex. [Independent agent-assisted review](check.md) passed. No claim of priority or formal verification.

**Statement.** In any maximum triangle packing of a finite simple graph, the type 3 exceptional owners cannot contain the following six triangles on eight distinct vertices.

$$
A=015,\quad B=024,\quad C=036,\quad D=123,\quad E=147,\quad F=567.
$$

The claim concerns a subfamily. It places no restrictions on extra vertices, edges or packed triangles. No prescription on any owner is assumed.

The first two exchanges would augment unless two particular five-clique units exist. Knowing those units lets us force two separate obstructions to smaller exchanges. The obstructions must be different because they come from different vertices of $F$. That difference allows a final augmentation.

## Packing facts and notation

Use the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/units.md) and [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/path.md). Delete the edges of all exceptional packed triangles to form $R$. Every triangle of $R$ belongs to a unit. A four-clique unit contains one packed triangle, and a five-clique unit contains two. Different units share at most one edge and every such edge is unused. Repacking any unit with the same number of triangles therefore affects no unchanged packed triangle outside it. Simultaneous changes must avoid using the same shared edge twice.

Every type 3 owner $X$ has a tip $t_X$ outside it. For any two vertices of $X$, their unique common neighbor in $R$ is $t_X$. Write $X_u$ for the spoke $ut_X$ at a vertex $u$ of $X$. A page on $uv$ in $X$ is the triangle $uvt_X$. To insert it after removing $X$, we must free $X_u,X_v$ in $R$.

Let $H$ be the union of the owner edges under consideration. A demand is a triangle of $H$ other than the owners. Its three edges come from different owners, as two edges would determine one owner. For $uv$ in $H$, no unit contains both $u,v$, and units through $u$ and $v$ cannot share an edge. Indeed their intersection is contained in the singleton consisting of the unique common neighbor in $R$. Call this **separation** at $uv$.

We use two other unit facts.

1. If two units share $pq$, there is no edge of $R$ between their private parts. Suppose $b,d$ are private to the first and second units, respectively, and $bd$ lies in $R$. At least one of $bp,bq$ is packed, since $pq$ is unused and an unused triangle would augment. If $bp$ is packed, the triangle $bdp$ lies in a unit containing $bp$. This must be the first unit, contradicting the choice of $d$. The case of $bq$ is identical.
2. For a unit $U$ and a vertex $z$ outside $U$, at most one unit through $z$ shares an edge with $U$. If such a unit shares $pq$, then the neighbors of $z$ in $U$ in the graph $R$ are exactly $p,q$, by the first fact. A second unit would also contain $z,p,q$, impossible.

A four-clique can avoid two incident edges by omitting their common vertex. A five-clique can avoid any two edges. Choose a vertex outside their endpoints and pair the other four vertices by a perfect matching avoiding the two edges. At least one of the three matchings works. Add the chosen vertex to each matched pair.

### Freeing up to three edges at a vertex

For at most three specified edges of $R$ incident with $z$, we can free them simultaneously unless one five-clique contains all three. Change only units packing a specified edge. Each four-clique omits $z$. In each changed five-clique select two of the four edges at $z$ outside the specified set, selecting distinct edges across the changed five-cliques. Their two other endpoints together with $z$ give one triangle. The two remaining vertices together with one of those endpoints give the other triangle. Thus the only incident edges used at $z$ are the selected ones. Any shared edge of the changed units must be at $z$.

To justify these choices, each five-clique offers at least two edges when the exception is absent. The incident edge sets of two units intersect in at most one edge. For two or three units the union after removing specified edges therefore has size at least $8-1-3=4$ or $12-3-3=6$, respectively. There are at most three changed units. Hall's theorem applied to two copies of each list gives the selections. In particular any two incident edges can be freed, including when one is unused but lies in a unit being changed.

### Different tips in a demand

First, if owners $vab,vcd$ share a tip $t$, there is no edge $ac$ in $R$. Otherwise replace these owners by $vac,vbt,cdt$. In a unit through the triangle $act$ free $ac,ct$. That unit is separated from all units through $v,b,d$, using $a$ or $c$. Free $vt$ separately and $bt,dt$ together by the preceding rule. This augments.

Now consider three owners forming a demand. Their pairwise intersections are its three vertices, called terminals. Each owner has one further vertex, called private here. The six vertices are distinct by edge-disjointness. If two tips agree, that tip sees all three terminals in $R$ so the third tip agrees by uniqueness. Suppose all three equal $t$. No pair of the six vertices is adjacent in $R$. A pair within an owner already has its edge in $H$, and a pair on different owners is covered by the preceding same-tip argument at their intersection.

Insert the demand and three pages, each using its owner's private vertex and one terminal, taking the terminals in cyclic order so each is used once. This uses the six distinct spokes to $t$. No unit contains two of these spokes. In each unit packing a required spoke, repack as follows.

* A four-clique omits $t$.
* A five-clique in which both packed triangles contain $t$ has no unused edge at $t$ and so shares no edge with any other changed unit. It frees its spoke independently.
* In each remaining five-clique two edges at $t$ are unused. Reserve one for possible use and avoid the other together with the required spoke.

The reservations can be made distinct. A unit at a terminal is separated from all other terminal units and from the private units of the two owners containing that terminal. So it can reserve an edge outside the one remaining private unit, if present. For the at most three private units the two-element lists are pairwise different, since different units share at most one edge. Their unions satisfy Hall's condition. These changes give four triangles in place of three, impossible. This proves that each demand has three distinct tips.

## The six owners

In the stated system the permutation $(0\thinspace{}1)(3\thinspace{}4)(6\thinspace{}7)$ interchanges $B,D$ and $C,E$, fixing $A,F$ as sets. We use this symmetry to state two pairs of exchanges. It is a relabeling, so no automorphism of the ambient graph is required.

### Two forced five-cliques

Remove all six owners. Insert the three demands $056,124,157$ and pages on $01,02,03,13$ from $A,B,C,D$, respectively. All edges used in $H$ are distinct. The required spokes group by endpoint as follows.

| Endpoint | Owners of the spokes |
| --- | --- |
| $0$ | $A,B,C$ |
| $1$ | $A,D$ |
| $2$ | $B$ |
| $3$ | $C,D$ |

The endpoints form a clique in $H$, so the four groups are separated. Within a group the tips differ by the demands $012,013,023$. Thus the spokes are distinct. The rule for up to three incident edges would give seven triangles for six unless a five-clique $U_0$ contains $0,t_A,t_B,t_C$.

Symmetrically, the demands $023,056,157$ and pages on $01,04,12,14$ force a five-clique $U_1$ containing $1,t_A,t_D,t_E$. The two units are separated at $01$. These conclusions do not require the spokes in either five-clique to be packed.

### Two forced shared edges

Try replacing $A,C,F$ by $056$ and the pages on $01,36,67$ from those owners, respectively. Their edges in $H$ are distinct. The spokes are

$$
A_0,\quad A_1,\quad C_3,\quad C_6,\quad F_6,\quad F_7.
$$

The tips of $A,C,F$ differ by $056$, and lie outside the six vertices of these owners. Indeed each tip has a spoke to a shared vertex of its owner and each other owner, so cannot equal a vertex of either. The spokes are therefore distinct. Among their endpoints $0,1,3,6,7$, only $07,16,37$ are missing in $H$.

The unit $U_0$ excludes $7$. Otherwise $t_A$ would be a common neighbor of $1,7$ in $R$, contrary to $t_A\ne t_E$ from $157$. Likewise $U_1$ excludes $6$ by uniqueness on $06$ and $t_A\ne t_C$. If $A_0$ is packed its packing unit must be $U_0$, and similarly for $A_1$. If unused, each is already in a known unit. We may repack both known units, requiring them to avoid $A_0,A_1$, respectively.

At $6$ free $C_6,F_6$ together. At most one changed unit through $6$ shares an edge with $U_1$, by the outside-vertex fact. Have $U_1$ avoid that edge too. At $7$ only the unit packing $F_7$, if any, needs to change. Have $U_0$ avoid any edge shared with it. These instructions use at most two avoidances apiece. They also protect unused required spokes, since $U_0$ excludes $7$, $U_1$ excludes $6$, and any unit through $7$ containing $A_0$ or through $6$ containing $A_1$ would have to contain $t_A$, excluded by the same uniqueness arguments. All other interactions except $37$ are ruled out by separation.

No unit contains both $C_3,F_7$, since then $t_C$ sees $7$ in $R$, contradicting uniqueness on $67$ and $t_C\ne t_F$. If either spoke is unused they can be freed. If both are packed, their distinct units can free them unless they share an edge which neither can avoid in the change. That requires two four-cliques whose shared edge is opposite both spokes. Otherwise a five-clique could avoid the shared edge with its spoke, or a four-clique could omit the common endpoint of its spoke and the shared edge.

Since augmentation is impossible, $C_3,F_7$ are packed in four-cliques with the same opposite edge $p$. By symmetry the replacement of $A,E,F$ by $157$ and pages on $01,47,67$ forces $E_4,F_6$ to be packed in four-cliques with the same opposite edge $q$. The units packing $F_7,F_6$ are separated at $67$, so $p\ne q$.

### Final augmentation

Remove $A,C,E,F$. Insert $056,157$ and the pages on $01,03,14$ from $A,C,E$, respectively. The edges used in $H$ are distinct. At $0$ free $A_0,C_0$ together and at $1$ free $A_1,E_1$ together. These pairs are separated from each other and from the remaining two spokes $C_3,E_4$ by the edges $01,03,04,13,14$ of $H$. There is no reversal of $C_3,E_4$ since $t_C\ne4$ by $04$ and $t_E\ne3$ by $13$.

The remaining two spokes are packed in four-cliques with distinct opposite edges $p,q$. In a common four-clique they belong to the same packed triangle and can be freed by omitting their common endpoint. In distinct four-cliques any shared edge is incident with at least one required spoke because it cannot be opposite both. Have that unit avoid it as well. We have obtained five triangles in place of four, a contradiction.

## Incidence and exchange checks

The script [orbit.py](orbit.py) tries all $6!$ permutations of the displayed owner names. It represents a vertex by its set of incident owner indices and sorts the eight such sets, retaining multiplicities. Thus two codes agree exactly when their systems agree up to vertex renaming with owner names fixed. Each of the 360 distinct codes arises twice. For the displayed representative, one of the $3^6$ prescriptions leaves minimum extra cost four. For each residual family the script takes a surviving demand and minimizes over purchases of one of its three edges, removing all demands hit. It also checks the five exchanges for distinct owner edges, the listed endpoint groups and the missing endpoint pairs in $H$. The proof of feasibility in the units is the argument above.

Use Python 3.10 or later with assertions enabled. In this directory run

```sh
python3 -B orbit.py | diff -u orbit.log -
```

Expect no differences from [orbit.log](orbit.log). The orbit check alone does not classify other incidence systems.
