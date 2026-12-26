# The orientation forced by two neighboring preferred spokes

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](oriented-review.md). No Lean or Rocq verification.

This note completes the [uniform two-mark cover](#7-consequence-for-all-uniform-pairs-with-two-marks) for arbitrary four- and five-clique units. It permits repetitions at every slot.

Fix the family of chosen type 3 owners as in [the two-demand exchange](two-units.md). A preferred position belongs to an owner participating in at least one ordinary pair demand, always at the same position. We use [the partner switch](single.md). In a preferred slot $xt$ distinguish the owner vertex $x$ from its tip $t$, writing $x\to t$ for this orientation. We allow both orientations at a repeated slot.

**Theorem.** Suppose distinct preferred slots at a packed face have occurrences $x\to t$ and $y\to x$. Then the owner giving $x\to t$ has pair degree one.

**Consequence.** Whenever all three slots on a face are preferred, there is a slot at which **every** preferred occurrence has degree one. Indeed suppose each slot has some occurrence of degree at least two, and select one such orientation in each. The resulting oriented triangle contains a directed two-edge path on three distinct vertices. The theorem contradicts the degree of its second edge.

## 1. Simplification at $u=x$

Use the notation of Sections 1–2 of [the two-demand exchange](two-units.md#1-setup). Thus $X=sax$ has tip $t$, $T=rby$ has tip $u=x$, and $rbe$ is a fixed demand at $T$. The unit $E$ packs $be$, $B_r$ packs $rk$ and $N_\gamma$ packs $\gamma u$ when those edges are packed. For a demand $ijd$ at $X$ write $C,D$ for the units packing $jd,iv$ respectively. As in [the partner switch](single.md#1-choices-of-pages-and-possible-obstructions), the partner of $X$ is $Y=idf$ with tip $v$. The roots $i,j$ are the two ends of $sa$.

The crucial simplification is that $N_\gamma$ is separated from **both** request units by $X$ since $u=x$. No request can lie in $N_\gamma$ and no request unit contains $\gamma u$. We can also choose $\gamma$ later without changing the other sources. In particular assign any shared-edge duty at $N_\gamma$ with $E$ or $B_r$ to $N_\gamma$ itself.

Choose $\alpha$ so $A_\alpha$ packing $\alpha t$ has no shared edge with $E$. As before, $B_r$ avoids any contact with $A_\alpha$ at $k$. The unit $A_\alpha$ can avoid the single potential root conflict of the attempted demand by the one- or two-edge avoidance rules. The two remaining sources $E,B_r$ are outside both roots and disjoint from each other. Each gives at most one remote conflict for each of the [two specified changes](eight.md#1-the-same-exchange-with-flexible-units). A matching change of a five-clique uses an edge incident with $b$ or $r$, absent from all request units. For the other change the two new edges meet, whereas contacts at different roots must be disjoint. The only other changes in the exchange are in $V,W$, undertaken just as in [the two-demand exchange](two-units.md#1-setup).

## 2. Three contact patterns

Suppose at least two demands at $X$ are blocked. By the two-demand bound there are then exactly two. In the rest of the proof a contact is a shared edge, and a conflict is a contact consumed by a change. With fixed changes in $E,B_r$, if the two conflicts do not occur in the very same request unit, each must be opposite to a request in a four-clique. Indeed we need at least two failures, and a single conflict can block at most one request, only by opposition in a four-clique. If both conflicts occur in one request unit, then it must be a five-clique since the contacts are disjoint. Neither source can be absent, since its unused prescribed edge would miss all request units.

First hold $B_r$ fixed and vary the change in $E$. This is unrestricted since $\alpha$ was chosen to prevent a contact. For a four-clique $E$ all its unused edges meet at one vertex, so at most one contact edge is possible, and it must be unavoidable. For a five-clique the two changes consume disjoint sets of unused edges, so their contacts must be at distinct request units. The latter cannot both be the unit contacted by $B_r$. Therefore at least one choice has the two contacts in different units, and then $B_r$ must be contacting a four-clique. This excludes the common five-clique case for the other choice as well. Both choices in $E$ must therefore give opposition at four-cliques, and the two opposed requests must belong to the same demand, different from the one blocked by $B_r$. This follows since all demands must fail for each choice, and only one particular request can be opposed by $B_r$.

In either case neither possible $A_\alpha$ can share an edge with $E$. For a single mandatory contact in a four-clique this is the outside vertex argument in [the partner switch](single.md#3-consequences-of-the-extra-contact-at-e). The contact unit through the relevant root is unique. A contact through the other root would force the fourth vertex of $E$ to equal $t$, but $E$ misses $t$. In the five-clique case $E$ already meets a request unit through each root. The outside vertex observation at each root excludes $A_\alpha$ since it contains $t$ and the request unit does not.

We may now rechoose $\alpha$ so that $A_\alpha$ shares no edge with $B_r$, by the outside vertex observation at $t$. The two sources can now be changed independently. Repeating the preceding argument with $B_r$ in the role of $E$ gives the following possibilities.

1. At least one of $E,B_r$ is a five-clique with two contacts opposite the two requests of one demand. The other source blocks the other demand by one or two opposite contacts in four-cliques.
2. Both sources are four-cliques. Their mandatory edges give conflicts in the same five-clique.
3. Both sources are four-cliques and oppose requests of the two different demands, each in a four-clique.

## 3. The alternative page

We will use the page $dfv$ instead of $ifv$ at $Y$. This replaces the request $iv$ at $D$ by $dv$ at its packing unit $P$, if packed. We record the relevant properties in the presence of five-cliques.

* A unit through $dv$ misses $i,j$ since $id$ is an owner edge and $jv$ is absent. Also $dt,du$ are absent. The units $A_\alpha,P$ cannot share an edge. Each misses the requested endpoints of the other, but $\alpha$ is adjacent to one of $d,v$, excluding a shared edge by private-parts separation. For $N_\gamma$ use the outside vertex observation at $u$ to choose $\gamma$ avoiding a shared edge with $P$. The edges $\alpha t,\gamma u$ cannot lie in $P$, nor can $dv$ occur in their units.
* As in [the partner switch](single.md#1-choices-of-pages-and-possible-obstructions), the unit $P$ is separated from $V$ by $Y$ and misses $p,n$, so shares no edge with $W$. A unit $C$ can avoid $jd$ and any overlap with $P$ at $d$. Neither contains the other's prescribed edge by $jv$ absent. The unit $A_\alpha$ handles any interaction with $C$ at $\alpha$.
* A source with a mandatory four-clique contact $F$ with another demand's request unit $K_0$ cannot force that contact at $P$ if both $d,v$ are outside $F$. Indeed $P$ differs from $K_0$, since it misses both roots. The root of $K_0$ is adjacent to at least one of $d,v$, contradicting private-parts separation if $P$ shared $F$ with $K_0$. This argument concerns a changed $P$ distinct from the source as well.

## 4. A source with two contacts

Take the demand whose two four-clique request units $C,D$ each have an opposite edge shared with a five-clique source $J$ from Case 1. The vertices $d,v$ are private to $C,D$ respectively across their shared edges with $J$. In particular $P$ cannot share an edge with $J$, by the outside vertex observation through $d$, since $C$ is already that unit and $P$ misses $j$. Nor does $J$ contain $dv$. Use the change in $J$ avoiding the edge shared with $C$.

Write $J'$ for the other source. Neither $C$ nor $D$ shares an edge with $J'$, since two unused edges of a four-clique intersect and the sources are disjoint. Also neither $d$ nor $v$ lies on a contact edge of $J'$ for the other demand. Otherwise its contact unit would contain $d$ or $v$. Its root would have to be $j$ in the first case and $i$ in the second, by $id$ an owner edge and $jv$ absent. The packed edge $jd$ or $iv$ would force that contact unit to be $C$ or $D$, impossible.

The unit $J'$ misses $v$. In the four-clique case the two remaining vertices are prescribed terminals, neither equal to $v$. In the five-clique case its two contact edges are disjoint because they contact units through opposite roots. They miss $b$ or $r$, respectively, so only that one vertex remains. Thus $J'$ cannot consume $dv$. For a four-clique $J'$, its mandatory contact cannot occur in $P$ by Section 3. Any other overlap can be avoided at $J'$ by omitting the relevant endpoint of its request, including the case $d=e$. For a five-clique $J'$ avoid its one possible shared edge with $P$ using the complementary options. Neither $A_\alpha$ nor $C$ has a common edge with $J'$, and $N_\gamma$ handles its own possible overlap. Thus the freedom to make this change in $J'$ is available. The page change of Section 3 now gives the larger packing, excluding Case 1.

## 5. Two contacts in one five-clique

Let $K$ be the common request unit in Case 2. It is centered at its root $w$. By [the switching argument](two-units.md#5-switching-the-partner-page), at most one blocked demand can use a connector request $jd$ here. Thus to block at least two demands there must be one with $iv$ in $K$. Use that demand and switch to $P$ as in Section 3. Its other request $jd$ is at the opposite root. Neither $E$ nor $B_r$ can share an edge with $C$ since each has a mandatory contact at $K$.

The vertex $v$ is one of the four noncenter vertices of $K$, hence lies on one of the two disjoint mandatory edges of $E,B_r$. It cannot lie in $B_r$ by the [residual triangle argument](single.md#the-residual-triangle-at-the-two-partner-tips). So the mandatory edge of $E$ is $vh$ for some $h$ in $K$. The unit $B_r$ cannot share an edge with $P$, since $K$ already shares an edge with $B_r$ through the outside vertex $v$. It cannot consume $dv$ either.

The vertex $d$ is outside $K$ since $id$ is an owner edge and $i=w$. If $d=e$, omit $e$ in $E$ to free both $be,ev$ and no separate change at $P$ is needed. Otherwise $E$ does not contain $d$. A distinct $P$ cannot share $vh$ with $K$ since then the owner edge $id$ would have two common residual neighbors $v,h$. Thus $E$ can avoid any shared edge with $P$ by choosing which of $b,e$ to omit. All requirements of Section 3 can now be met. We again obtain the larger packing.

## 6. Opposite edges in separate four-cliques

Take the demand whose request is opposed to $B_r$. Write $F$ for the mandatory edge of $E$ and $K_0$ for the other demand's four-clique there. Any interaction of either $C$ or $D$ with $E$ forces it to equal $K_0$, by uniqueness of the contact at a root as in Section 2. In particular the request unit opposed to $B_r$ has no such contact, since two unused edges in it would intersect whereas $E,B_r$ are disjoint.

If $D$ is opposed to $B_r$, then $v$ lies outside $E$. Otherwise it belongs to $F$ and $K_0$ must have root $i$ since $jv$ is absent. The packed edge $iv$ then gives $K_0=D$, impossible. Switch to $P$. It misses $i$ so cannot be the unique unit $D$ through $v$ sharing an edge with $B_r$. Thus there is no interference with $B_r$. A shared edge with $E$ can be avoided in $E$ unless it is $F$. By Section 3 the latter requires $d\in F$ and can be avoided at $P$ together with $dv$. If $C$ needs to avoid $F$, it is $K_0$ and can omit $d$, also avoiding any overlap with $P$. Otherwise the standard choices from Section 3 suffice. In particular $C$ never shares an edge with $B_r$ since that source already contacts $D$ at the other root.

Now suppose $C$ is opposed to $B_r$. Switch to $\beta=e$, initially with $\gamma=r$. The edge $jk$ is absent by the private parts of $C,B_r$. No $B_e$ can share an edge with $C$, since only $B_r$ through $k$ does. Also $B_e$ misses $t$ by absence of $et$ (here $t=n$, and use uniqueness on $eg$). Choose $\alpha$ to avoid a contact of $A_\alpha$ with $B_e$. Omit $e$ at $E$.

Try the initial page at $D$. The unit $B_e$ misses $v$ and $D$ misses $k$, by [the same residual triangle argument](single.md#the-residual-triangle-at-the-two-partner-tips). Thus an unused $ek$ cannot interfere and neither can an unused $iv$. If $D$ has a contact with $E$, then $D=K_0$ and $F=vh$, where $h$ is the fourth vertex of $D$ since $F$ is not opposite $iv$. No $B_e$ shares an edge with $D$. Otherwise this edge includes $h$ as an unused edge of $D$, so $B_e,E$ share $eh$. The other endpoint of the edge and $v$ would now be adjacent private vertices across that shared edge. Thus $D$ can simply omit $v$.

Without a contact at $E$, the only remaining obstruction must be opposition between two four-cliques $D,B_e$, since either five-clique could avoid the one interaction. In this case $v$ is outside $E$ and $d$ is outside $F$, since otherwise $K_0=D$ or $K_0=C$ as above, both impossible. Also $B_e$ contains neither root, missing $j$ by absence of $jk$. Consequently it shares no edge with either $A_\alpha$ by its contact with $D$ and the same outside vertex argument as in Section 2.

Switch to $P$ and choose $\gamma$ as in Section 3. Neither $N_r$ nor $N_b$ shares an edge with $B_e$ by [the two-demand exchange](two-units.md#1-setup). The unit $B_e$ can omit $e$, and $P$ misses $i$ so cannot be the unique unit $D$ through $v$ sharing an edge with $B_e$. Hence it remains free to arrange any required avoidance in $E$ as in Section 3. We have again increased the packing. This contradiction completes the proof.

## 7. Consequence for all uniform pairs with two marks

**Corollary.** Use [the setup for uniform pairs](uniform.md#1-result-and-strategy). If every chosen owner has at least two marks and all participants in ordinary pair demands are uniform, then $\tau(G)\le2k+m$. There is no further restriction on unit types, numbers of demands, label sizes or repeated spokes.

Apply [the two-demand bound](two-units.md) to every preferred face with $h=2,3$. At $h=3$ the orientation theorem ensures at least one slot carrying only degree-one preferred owners. We adapt [the uniform proof](uniform.md) in two places.

### Extra savings when a prepaid slot stays active

First, in [the cancellation account](uniform.md#5-savings-from-cancellations) for a nonempty set $J$ of prepaid slots, a slot can be guaranteed to remain active if it has an ordinary request or a preferred request at a split with $H$ the sole uncut edge. Each request position has such an event with probability $1/4$ independently across the face. No fixed position occurs on the faces in this calculation. Give the isolated cancellation in slot $i\in J$ a further half credit whenever some other slot of $J$ is guaranteed to remain active by this test. In that event at least one prepaid slot does remain active, so all canceled slots earn full savings. With

$$
n_i=\sum_{b\in J\setminus\lbrace i \rbrace}(g_b+o_b)
$$

the improved credit per preferred position in slot $i$ is

$$
K_d\left(F_i-P_J+F_i(1-(3/4)^{n_i})\right).
$$

The extra event has the stated conditional probability by Lemma 1 of [the uniform proof](uniform.md#2-geometry-at-a-preferred-position).

### Using the slot of degree-one owners

Second, in [the local account](uniform.md#7-the-local-arithmetic), use the degree-two calculation at $h=3$ as well as $h=2$, including $\phi$ when $J$ is empty. Write $L_i$ for the coefficient of $K_d$ in each cancellation credit, using the new formula when $i\in J$. Add the following extra credit at $h=3$.

$$
\min_i g_i\left(M_1-M_2-t_0^2/4+L_i(K_1-K_2)\right).
$$

Indeed at least one slot has all its owners of degree one. The possible cost of replacing $\phi$ by $\phi/2$ is at most $t_0^2/4$ per occurrence, and the other differences are actual improvements. For slots having no duplicate credit this deduction remains safe. The same finite cutoff as in the uniform proof applies, since the extra credit is nonnegative.

### Reproduction

Run the [revised checker](oriented-check.py) under Python 3.10 or later with assertions enabled.

~~~sh
python3 -B oriented-check.py
~~~

The [expected output](oriented-check.log) includes all four single-slot margins and the nine face classes. All inequalities pass, with smallest margin $562463/491520000$ among the tested arrays with preferred positions. This proves the corollary by the same expectation argument. The proof still assumes two marks and uniformity. The general conjecture remains open.
