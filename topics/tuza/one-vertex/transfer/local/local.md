# Letting a head serve on either side of a matching contact

Reviewed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Agent-assisted research. Independent agent-assisted review passed. No Lean or Rocq coverage.

## Statement and motivation

In the [ordinary-label support theorem](support.md), a column can be used to designate a matching contact because no ordinary contact anywhere uses that head. We let a head have ordinary contacts elsewhere. Only its two legs in a designation need to avoid ordinary contacts. The new difficulty is that a designated leg may now be needed to cover an alternate. We therefore designate a contact only when neither leg is needed now and any idle owner there already has an obligation on its opposite leg. That obligation persists and forbids a future request on the designated leg. An uncommitted idle owner can instead buy the whole label.

Let $F$ be finite and simple, $U$ a set of heads, $M$ a matching in $F-U$, and $x$ a new vertex joined precisely to $U$. Write $\nu$ and $\tau$ for the maximum number of edge-disjoint triangles and the minimum size of an edge set meeting all triangles. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Fix $q$ edge-disjoint triangles in $F-M$ with two heads each. Each such owner $abR$ owns its base $ab$ and legs $aR,bR$, where $R$ is an exterior tip. A contact $aRS$ has one head and label $RS$. It is ordinary when $RS\notin M$. Call a leg used by an ordinary contact **active**. An owner with no active leg is **idle**.

**Theorem 1.** If $F[U]$ is triangle-free and each owner has at most one active leg, then

$$
\tau(F+xU)\le 2q.
$$

This places no condition on the matching labels. In particular a contact on $M$ may use just a single packed leg, on an owner whose two heads both occur in ordinary contacts. A head can occur in ordinary contacts at many owners and be a designation head at many others. The theorem also allows adjacent heads to occur in ordinary contacts on the same label.

The theorem is a different sufficient condition from the support theorem, which permits owners with two active legs under its hypotheses. Section 4 restricts the one-leg hypothesis to owners at tips of $M$. All supporting exchanges take place in the graph without $M$ and with spokes. The final packing comparison takes place in $F$.

## 1. Local consequences of equal ranks

Every head edge is a base, since an unused one would give another triangle with $x$. There is no exterior triangle and every contact uses at least one packed leg by $\nu(F)=q$. Each ordinary contact has both legs packed. If it had just one, moving that owner to its spoke and adding the contact would increase the rank in $(F-M)+xU$.

Suppose $abR$ has active leg $aR$ witnessed by $aRS$ and $abT$ is an alternate on its base, with $T\ne R$. Call this a potential request at $aT$ supported by $aRS$. In particular $T\ne S$, since $bS$ would give $bRS$ and activate both legs of $abR$.

**Lemma 2.** The leg $aT$ is packed. The owner at $aT$ either has $aT$ active or is idle. Two potential requests on opposite legs of the same owner must use the same supporting label.

*Proof.* For packedness, write $ahS$ for the support partner. If $aT$ is free, replace those two owners by $aRS,xah,abT$. Any owner of $bT$ can go to its spoke because its other head is neither $a$ by base uniqueness nor $h$ by triangle-freeness. This gains one.

If $acT$ owns $aT$ and $cTV$ is ordinary, write $cdV$ for the partner. Replace the four owners $abR,ahS,acT,cdV$ by

$$
aRS,\quad xah,\quad abT,\quad cTV,\quad xcd .
$$

The labels differ because one avoids $T$. The outside endpoints of the spokes are distinct by triangle-freeness. An owner of $bT$ can move to its spoke unless it is $dbT$. Indeed its other head avoids $a,c$ because $acT$ is packed and avoids $h$ by triangle-freeness. But $dbT$ would give the ordinary contact $dTV$, activating both legs of $cdV$. Both cases are impossible.

For the last assertion apply [Lemma 3 of the joint exchanges](exchanges.md#joint-exchanges). That lemma uses arbitrary heads. The support labels avoid $T$ as shown above. For completeness, if the owner is $acT$ and the other request is $cdT$ with support $cPQ$ and partner $ckQ$, assume $RS\ne PQ$. Replace the five owners by both contacts, both alternates and $xah,xck$. Move further owners at $bT,dT$ to their spokes, a common owner only once. The four outside heads $b,h,d,k$ are distinct. The possible collisions are $bkT$ and $dhT$. With $bkT$, instead take both contacts, $abT,ckT,xah,xcd,xbk$ for six owners. This does not use $dT$ even if $dhT$ occurs. Interchange the sides for the remaining case. Each exchange increases the rank. $\square$

## 2. How to choose designations

Call a matching contact **hard** when neither leg is active. All other matching contacts have an active packed leg. Designations will be hard contacts on distinct labels of $M$. Each designation blocks the owners using its legs. It blocks one or two owners and at most one owner at each tip. At each blocked owner call the leg outside its designation the **remaining leg**. Every active leg of a blocked owner is a remaining leg.

Start with no designations and no requests. Repeat these two steps while possible.

1. Choose a hard contact on a label still without a designation. Require that neither leg is requested and that every idle owner touching this contact already has a request on its opposite leg. Designate the contact.
2. For each ordinary label with a contact touching a blocked owner, assign that label to one such contact if it is still unassigned. Keep all earlier choices. Every blocked owner touching an assigned contact is supported. Give each newly supported owner one such contact as its witness. For every alternate of that owner's base add the request in Lemma 2, supported by this witness. Add requests even at heads where we may never buy a spoke.

The process stops in at most $|M|$ rounds. It may add a support to a newly blocked owner through a contact that was already assigned. Old supports never disappear.

**Lemma 3.** No owner receives requests on both legs and no designated leg is requested at termination. Among unblocked owners, one allowance per owner suffices to buy all active legs, meet all requests there, and cover all contacts on undesignated matching labels. A second choice can meet just the active-leg and matching-contact obligations, spending no idle allowances except at tips of undesignated matching labels.

*Proof.* Opposite requests would need the same supporting label by Lemma 2, but each ordinary label was assigned to just one contact and thus one head. A designated leg is inactive. If it is free or belongs to a nonidle owner, Lemma 2 excludes a request. Otherwise its owner had a persistent opposite request when it was designated. This also excludes a request on the designated leg.

First pay all unblocked active legs and all requested legs of unblocked idle owners. These choices meet every request at an unblocked owner by Lemma 2. Every packed leg on an undesignated matching label has an unblocked owner since the matching labels have disjoint tips. If a contact on such a label is missed, it is hard and neither leg is requested. At least one incident idle owner has no request. Otherwise this contact was eligible at termination. Use that owner's allowance to buy the entire label. Different labels use distinct owners.

For the second choice pay the unblocked active legs. Each undesignated matching label having a hard contact has at least one incident idle owner. Indeed, a hard contact without an idle owner can never receive any request by Lemma 2 and would remain eligible. Buy each such label with one idle allowance at its own tips. This choice does not need to meet requests. $\square$

## 3. Two covers from the same one-step matching

Write $w,h$ for the numbers of designations and blocked owners, and put $D=h-w$. For each head $a$ form $H_a$ on the remaining legs $aP$ of blocked owners. Its edges are ordinary contacts joining two such legs. Use $a$ also as the name of this row. Call a head live if $H_a$ has an edge, and let $k$ count the live heads.

Every endpoint of an edge of $H_a$ is supported. On its ordinary label both tips have their unique blocked owner in the same row, with only the remaining leg active. Hence an assigned contact touching a blocked owner on this label has to be that very contact. Also, on a label between tips of two unsupported blocked owners there can be no ordinary contact touching either blocked owner. Such a contact would force an assignment and support at one of these tips.

Use a bipartite graph with the supported blocked owners in live rows on the left and unsupported blocked owners on the right. For source $abR$ supported at $a$, add an edge to target $afP$ with remaining leg $aP$ when $abP$ is an alternate and $bP$ is inactive. An active $bP$ would be paid anyway since the unique blocked owner at $P$ is $afP$ and $b\ne f$. Choose a maximum matching of size $p$ and a vertex cover of size $p$ by König's theorem. Write $L,N$ for its left and right parts.

**Spoke cover.** Start with the $q$ bases, $w$ designated labels and an allowance per unblocked owner. Use the first choice of Lemma 3.

Buy the $k$ live spokes. Buy the active leg of each left owner and remove its base unless in $L$. Also buy the remaining leg of every right owner in $N$. The ordinary contacts with two blocked owners are covered by the left purchases. All others have an unblocked active leg. Lemma 3 covers all contacts on undesignated matching labels.

The native and spoke triangles on each removed base are covered. For its alternate $abP$, Lemma 2 gives a packed $aP$. If unblocked it is paid. It cannot be a designated leg since it is requested. A remaining leg of a supported owner in row $a$ is paid since this row is live. For an unsupported target, an active $bP$ is paid by its unblocked owner, and otherwise the bipartite edge forces the target into $N$. There are no triangles among heads. Thus

$$
C_{\mathrm{spoke}}\le 2q-D+k+p.
$$

**Comparison packing.** For each matched pair as above select $P$. The tips are distinct and the bases $ab$ distinct. The incoming $bP$ differs from $fP$ by base uniqueness. Thus it is free or belongs to an unblocked owner. Call the latter displaced, and count free cases by $g$. The $p-g$ displaced owners are distinct. Their tips all lie on designated labels.

Take the designated contacts and every unblocked owner except the displaced ones. Add each selected $abP$. Its base was blocked, its leg $aP$ is the remaining leg of its blocked target, and $bP$ was free or just released. This gives $q-D+g$ triangles in $F$. At the selected tips replace the target leg in the row lists by the other leg of the displaced owner, deleting the entry if $bP$ was free. All listed legs are available. There is at most one per tip. The revised graphs $H'_a$ retain all old edges since every target was unsupported. Ordinary matchings in these graphs therefore use distinct ordinary labels and avoid the designations. If $m'$ is the sum of the matching numbers, the rank of $F$ gives

$$
g+m'\le D.
$$

**Base cover.** Keep every base and each designated label. Make the second choice of Lemma 3, omitting the $p-g$ displaced allowances. These omissions occur at tips of designated labels, so the undesignated matching contacts remain covered. The cost so far is at most $2q-D-(p-g)$.

A displaced owner can have an active leg only on its newly listed side because the construction requires $bP$ inactive. The deleted target leg cannot be in a missed ordinary contact with a blocked partner, since the target was isolated. A displaced partner would have a selected tip too, contrary to the assertion about the two unsupported tips. The remaining unpaid ordinary contacts thus lie in the revised graphs. Each is triangle-free because $F$ has no exterior triangle. Each nonempty graph with matching number $m$ has a vertex cover with at most $2m-1$ vertices. From the matched vertices of a maximum matching omit one endpoint with no unmatched neighbor. Such an endpoint exists on each matched edge since two unmatched neighbors would produce a triangle or an augmentation. At least $k$ graphs retain an edge. Buying these vertex covers gives

$$
C_{\mathrm{base}}\le 2q-D-(p-g)+2m'-k.
$$

Adding and applying the packing bound gives $C_{\mathrm{spoke}}+C_{\mathrm{base}}\le4q-g$. This proves Theorem 1. $\square$

## 4. Restricting the hypothesis to tips on the matching

**Theorem 4.** In Theorem 1 require at most one leg used by ordinary contacts only for owners at tips incident to $M$. At every other tip ordinary contacts on both legs are unrestricted. The same conclusion holds.

*Proof.* Call tips incident to $M$ exposed. Call an ordinary contact internal if both tips are exposed. Apply the definitions of active, idle, support, ordinary-label assignment and row graphs in Sections 1–3 to exposed owners and internal contacts alone. The assumption at an exposed owner concerns **all** its ordinary contacts, including those with an unexposed partner. Every designation, blocked owner, selected tip and displaced owner is exposed. The costs at unexposed owners will be counted separately.

Every supported request is made from an exposed owner with an internal witness. Its supporting label avoids the requested tip, by the same argument as in Lemma 2. The packedness and opposite-request exchanges still hold at any receiving owner. For a request at an exposed owner, if the other leg had an internal contact, its partner would be exposed and the second exchange of Lemma 2 would activate both legs of that partner. This is impossible. Thus all parts of Lemma 2 needed at exposed owners remain valid. Lemma 3 applies with its allowances restricted to unblocked exposed owners.

For unexposed owners use the following argument from [the joint payments](support.md#3-meeting-the-joint-requests). If $acT$ has contacts $aTR,cTS$ with partners $abR,cdS$ and distinct labels, those three owners could be replaced by the two contacts and $xab,xcd$. The outside heads $b,d$ differ by triangle-freeness. Hence ordinary contacts on both legs of any owner have just one label. This permits an unrequested unexposed owner to cover all its ordinary contacts with a single edge. At each requested unexposed owner buy the requested leg.

Count an ordinary contact touching an unexposed owner as missed if these unexposed payments alone miss it. Let $cTV$ be missed at $acT$ with a request $abT$ at $aT$. Its partner $cdV$ is packed. The second exchange of Lemma 2 forces $dbT$ and the ordinary contact $dTV$. Now $cdV$ has ordinary contacts on both legs. The stated assumption forces $V$ unexposed. Since $cdV$ also missed the contact, it has an opposite request at $dV$. The same argument in reverse forces $aTV$. On both owners all ordinary contacts therefore have just the shared label. Also the requesting source at $aT$ is unique. The owner at $cV$ determines $d$, then the owner at $dT$ determines $b$, and the base $ab$ has a unique owner. The same holds at $dV$.

Each owner can miss just this one contact, since its paid leg meets all contacts there and its other leg has just one label. For every missed contact replace the two payments on these owners by its label. Mark both requesting sources. With $r$ misses this saves at least $r$ purchases in each cover and marks at most $2r$ sources. All ordinary contacts involving an unexposed tip are now covered, as are all unmarked requests there.

Keep the marks even if a source is outside a live row. In Section 3 omit the marked sources from the left side of the bipartite graph. In the spoke cover still buy the active leg of every supported owner in a live row, keeping the base if marked. Treat unmarked owners as before. Each removed base therefore still has all its alternates covered. There are at most $2r$ additional purchases from marks. The packing comparison concerns only exposed tips and is unchanged. In the base cover the omitted displaced allowances are disjoint from the saved unexposed payments. All remaining uncovered ordinary contacts are internal, so the same revised row graphs suffice. The bounds become

$$
C_{\mathrm{spoke}}\le 2q-D-r+k+p+2r,\qquad
C_{\mathrm{base}}\le 2q-D-r-(p-g)+2m'-k.
$$

Their sum is still at most $4q-g$. $\square$

## Examples and reproduction

The [checker](test_local.py) uses the [rank routine](rebuild.py) of the independent review. It needs Python 3.10 or later with assertions enabled. I used Python 3.13.5. From this directory run

~~~sh
python3 -B test_local.py | diff -u test_local.txt -
~~~

Expect an empty difference on the specified Python version. The script reconstructs all triangles from the listed edges, checks each of the three ranks by branching in the triangle conflict graph, and tests 20 seeded choice orders per graph. It computes the matchings and minimum vertex covers independently, verifies the comparison packing in $F$, and checks both covers on every triangle of $F+xU$. The [output](test_local.txt) lists distinct outcomes only. The examples illustrate the proof. They do not establish any universal claim.

In the first example pair the five owners $asA,atB,auC,avD,awE$ with $bsF,btG,buH,bvI,bwJ$. Use the two ordinary five-cycles on $ABCDE$ and $FGHIJ$, with corresponding tips paired by the matching. Add owners $akU,dsU,kyW,ytZ,srK,sjL$, matching label $UW$ and ordinary labels $WZ,KL$. Here $U$ in a triangle denotes a named exterior vertex. The heads $a,b,s$ all have ordinary contacts. Thus $sAF$ has no column witness on its label, and both of its legs are joint for every permissible old row choice on this packing. The one-leg theorem applies. After designating $sAF$ the supported owner $asA$ requests $aU$ through the alternate $asU$. This permits the designation $kUW$ at the idle owner $akU$. The one-step matching displaces $dsU$. All ranks are 16, and the two cover sizes are 28 and 31.

The second example adds an unexposed owner with ordinary contacts on both legs and illustrates Theorem 4. The third leaves a matching label for an idle owner to buy. The fourth exhibits the cancellation of unexposed payments with two marked requesting sources. The fifth uses a repeated ordinary label as in the [overlap example](support.md#6-why-make-an-assignment-on-repeated-labels).

## Remaining scope

An exposed owner with ordinary contacts on both legs need not have a single leg available for its other obligations. In particular the opposite-contact exchange in Section 4 no longer makes the partner unexposed. Both results retain triangle-freeness on heads, a packing with exactly two heads per member and both rank upper bounds. Neither proves unrestricted matching transfer or Tuza's conjecture.
