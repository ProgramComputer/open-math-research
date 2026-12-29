# Assigning ordinary labels pays for every remaining mixed path

Reviewed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Agent-assisted research. Independent agent-assisted review passed. No Lean or Rocq proof.

## 1. Result and idea

Let $F$ be finite and simple. Write $U$ for a set of vertices called heads, $M$ for a matching in $F-U$, and $x$ for a new vertex adjacent precisely to $U$. The numbers $\nu$ and $\tau$ refer to an edge-disjoint triangle packing of maximum size and an edge set of minimum size meeting every triangle, respectively. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Fix a packing of $q$ triangles in $F-M$ with two heads per triangle. A triangle $abT$ of this native packing owns its base $ab$ and its legs $aT,bT$. Uppercase tip letters denote vertices outside $U$. A contact $aRS$ has one head and label $RS$. A label is ordinary if it lies outside $M$. A triangle $abV$ on a base owned by $abT$ with $V\ne T$ is an alternate.

Choose a set of heads called rows containing the head of every ordinary contact. All other heads are columns. An owner with two rows is joint. An owner with one row and one column is mixed. An ordinary contact is pure if both its legs are on mixed owners.

**Theorem 1.** Suppose $F[U]$ is triangle-free and each label in $M$ with a contact using a joint leg has a contact at a column. Then

$$
\tau(F+xU)\le 2q.
$$

These are the structural assumptions of [row redirection](exchanges.md#row-redirection). No vertex-cover test on the rows, path condition, or bound on the number of joint owners remains. We give the [joint exchanges](exchanges.md#joint-exchanges) separately and prove the cut comparison below.

The problem with a path through isolates is that one of two covers may have to buy an extra edge. Move just one incoming triangle onto a selected isolate in a packing comparison. This displaces an owner whose extra payment can be saved in the **other** cover, the one retaining all bases. We must then account for ordinary contacts on the displaced owner's row leg. The old isolate leg at the same tip is also unpaid. Assigning each relevant pure label to one row in advance makes the old leg harmless. This works even when the path ends at a joint request. With this assignment, we can stop propagation after the first step and use a bipartite matching in place of a directed path family.

## 2. Two kinds of labels

Every head edge has a native owner, since otherwise a spoke triangle would augment the packing in $(F-M)+xU$. There is no exterior triangle in $F$. Every contact has a packed leg, and every ordinary contact has two. Indeed an exterior triangle or a contact with no packed leg gives a gain in $F$. For an ordinary contact with one packed leg, move that owner to its spoke triangle and add the contact in $(F-M)+xU$.

On each label of $M$ with a column contact designate one such contact. Write $w$ for the number designated. Block the owners meeting the designated contacts in a leg, and let $h$ be their number. Write $D=h-w$. Each designation blocks one or two owners. At each tip at most one owner is blocked, because $M$ is a matching and the designated contact uses just one leg there. No blocked owner is joint.

As in row redirection, $H_a$ has one vertex per blocked mixed owner in row $a$, represented by its tip. Its edges are the ordinary contacts in that row between those tips. Refer to a non-isolated vertex as a root and any other vertex as an isolate. Let $k$ count the rows with an edge of $H_a$. Call these rows active.

We now make a separate assignment on ordinary labels. For **each** ordinary label $RS$ admitting a pure contact with at least one blocked mixed owner, choose **one** such contact. Call all blocked owners on the chosen contact supported. In particular if both legs belong to blocked owners, both are supported. The remaining blocked mixed owners are unsupported. A supported owner fixes one chosen contact witnessing its support.

**Lemma 2.** Every root is supported. If $T,V$ are tips of two unsupported owners, there is no pure contact on $TV$ using the native row leg of either of these two owners.

*Proof.* At a root edge both tips already have a blocked owner in the same row. A pure contact on that label meeting any blocked owner must be in that same row, so the selection supports both. For the second assertion, the alleged contact would cause a selection on $TV$. Its selected contact has to meet a blocked owner at $T$ or $V$. At each tip the unique such owner is unsupported, a contradiction. $\square$

## 3. Meeting the joint requests

Every supported owner in an active row requests the joint leg $aT$ of every alternate $abT$ of its base with that leg joint. This includes supported isolates. The following facts follow from the cited joint exchanges. We detail why they apply to the new assignment.

* Every alternate of a supported owner $abR$ has its row leg packed by Lemma 2 of the joint exchanges, using its chosen ordinary contact $aRS$. At a joint request the tip $T$ differs from both $R,S$, since the two supporting row legs are mixed.
* Opposite requests at one joint owner would have different supporting labels. A single label was assigned to just one row. Lemma 3 of the joint exchanges rules this out.
* At each requested owner pay the requested leg. At each unrequested joint owner use one edge meeting all its ordinary contacts if it has any, by Lemma 2 of row redirection. Consider coverage of the ordinary contacts involving joint owners by these purchases alone. If $cTV$ is missed at $acT$ with a request $abT$ on the other leg, Lemma 4 of the joint exchanges forces the partner $cdV$ to be joint. It also forces the owner $dbT$ and ordinary contact $dTV$. The requesting base at $aT$ is unique. The missed partner similarly has an opposite request and forces $aTV$. Hence both joint owners have ordinary contacts on both legs. All such contacts on either of those owners have the same label $TV$, by the opposite-contact exchange of row redirection.

Let $r$ count the missed contacts. Each of the two owners of a missed contact can miss only that one, as the other leg is paid and the label is unique. Replace their two payments by the common label, and mark both requesting mixed owners. This saves at least $r$ payments even when labels repeat, and marks at most $2r$ owners. All ordinary contacts involving joint legs are covered. All unmarked requests are still paid.

The initial purchases in both constructions are all $q$ bases, all $w$ designated labels, the joint payments just described, and every unblocked mixed owner's row leg. This costs at most

$$
q+w+(q-h-r)=2q-D-r.
$$

The count allows one extra payment per unblocked owner before the $r$ savings, including an unused allowance for each owner on two columns. All matching contacts are hit. At a label without a column contact a packed leg must be unblocked and mixed by hypothesis. The two covers below always keep such payments.

## 4. The cover that buys the spokes

Make a bipartite graph with left side the unmarked supported owners in active rows and right side the unsupported owners in those rows. Join $abR$ on the left to $afP$ on the right if $abP$ is an alternate. Let $p$ be the size of a maximum matching and fix one such matching. By König's theorem take a vertex cover of size $p$, with left and right parts $L$ and $N$.

Buy $xa$ in every active row. Buy the row leg of every supported mixed owner in those rows and drop its base unless marked or in $L$. Also buy the row leg of every member of $N$, retaining its base. Every ordinary contact between blocked mixed owners has both ends supported in an active row by Lemma 2. All other contacts retain coverage.

For a dropped base, its native and spoke triangles are hit. The row leg of any alternate is packed by Section 3. A joint leg was requested and paid. An unblocked mixed leg is paid by the initial purchases. A supported blocked leg is now paid, and an unsupported blocked successor lies in $N$ since the source is outside $L$. These cases exhaust the alternates. There are no head triangles. This gives a cover with cost

$$
C_{\mathrm{spoke}}\le 2q-D-r+k+2r+p.
$$

## 5. The displaced owners and the second cover

Use the fixed matching of size $p$ from Section 4. For each matched pair $abR,afP$, call $P$ a selected tip. Its blocked owner is the unsupported isolate $afP$. The column leg $bP$ is distinct from $fP$ and is not used by a designation. If $bP$ is packed, its owner is unblocked. Call it displaced. Let $g$ count the pairs with $bP$ unpacked. There are $p-g$ different displaced owners, since selected tips are distinct.

Form new graphs $H'_a$. Begin with the row legs of the vertices of the $H_a$. At each selected tip $P$ remove $aP$. If the displaced owner is mixed, say $dbP$, add $dP$ in row $d$. Use all ordinary contacts between the resulting row legs in each row to define the edges. There is still at most one listed leg at a tip. Write $m'$ for the sum of the matching numbers of these graphs. Removing only isolates preserves every original edge, so at least $k$ graphs still have an edge.

**Lemma 3.** We have $g+m'\le D$.

*Proof.* Pack the $w$ designated contacts and all $q-h$ unblocked native owners in $F$. For each matched pair discard the displaced owner if present and insert $abP$. The bases of the insertions are distinct and belonged to blocked owners. The row legs come from blocked isolates. The column legs were free or just released, at different tips. This gives $w+q-h+g$ triangles. The listed row legs are still available. A maximum matching of ordinary contacts in each $H'_a$ supplies another $m'$ triangles. Their exterior labels are distinct across rows since each tip has at most one listed leg. They avoid the designated labels since they are ordinary. Now apply $\nu(F)=q$. $\square$

For the second cover retain every base and omit the additional payment of each displaced owner. At a displaced owner with two columns, simply omit its unused allowance from the count. The remaining cost before new row purchases is at most $2q-D-r-(p-g)$. All matching contacts remain covered because every selected tip lies on a designated matching label, and the joint payments still meet all their ordinary contacts.

The unpaid mixed row legs are now precisely those on the lists for $H'_a$, together with the old blocked row leg at each selected tip, up to any incidental coverage. An ordinary contact using an old blocked leg cannot have its other leg on a blocked mixed owner, since that old vertex was an isolate in $H_a$. It cannot have its other leg on a displaced mixed owner either. Both tips would then be selected tips of unsupported owners, in violation of Lemma 2. This is the reason for assigning supports also to isolates in Section 2. Thus the only ordinary contacts left to pay are in the $H'_a$.

A nonempty triangle-free graph with matching number $m$ has a vertex cover of size at most $2m-1$. In any edge of a maximum matching at least one endpoint has no unmatched neighbor. Otherwise the two neighbors coincide, giving a triangle, or differ, giving an augmenting path. Omit this endpoint from the set of matched vertices. Each $H'_a$ is triangle-free since $F$ has no exterior triangle. Buy the listed legs of such vertex covers. The second cover has cost

$$
C_{\mathrm{base}}\le 2q-D-r-p+g+2m'-k.
$$

Consequently

$$
C_{\mathrm{spoke}}+C_{\mathrm{base}}
\le 4q-2D+g+2m'\le 4q-g
$$

by Lemma 3. At least one cover has size at most $2q$. $\square$

## 6. Why make an assignment on repeated labels?

The [example](overlap.py) has four five-cycle row graphs, in rows $a,b,d,e$. Its only alternates are $asU$ and $dfV$. The two isolates $akU,dlV$ have ordinary contacts $aUV,dUV$, respectively. Their partners are the unblocked owners $afV,dsU$. These are precisely the two owners displaced by the two alternates.

If one took only roots as supported and used both alternates in the comparison, both old legs $aU,dV$ would disappear from the row graphs. Omitting both displaced payments and using only the four five-cycle vertex covers then misses both contacts on $UV$. Instead select $aUV$. This supports $akU$, leaving only the matched pair for $dfV$. The old leg $aU$ stays listed. The newly listed $aV$ forms an edge with it, so the contact $aUV$ is now represented. The retained payment $dU$ covers $dUV$. The other assignment works with the roles exchanged.

Use Python 3.10 or later with assertions enabled. Keep [audit.py](audit.py) beside [overlap.py](overlap.py). From this directory run

~~~sh
python3 -B overlap.py | diff -u overlap.txt -
~~~

Expect an empty difference. The [recorded output](overlap.txt) gives all three ranks as 26, and the two covers have sizes 45 and 52 for either assignment. The checker also verifies both choices of the one-vertex bipartite cover. It checks the two missing contacts of the naive construction directly.

## Remaining scope

The method uses the three equal ranks, a maximum packing consisting of two-head triangles, triangle-freeness on the heads, and a column contact on any matching label touching a joint leg. In the last condition it actually suffices that every contact on a matching label lacking a column contact have **some packed mixed leg**. That leg is unblocked and its tip is not selected, so the same coverage argument works even when the other leg is joint. The general matching transfer and Tuza's conjecture remain open.
