# Independent review of local designations

Agent-assisted review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. I did not develop the [local argument](local.md) or its examples. I checked both theorem statements, the supporting exchanges and the payment and packing constructions. This review concerns the written partial theorem. No Lean or Rocq verification is claimed.

**Verdict.** Theorems 1 and 4 pass. I found no substantive mathematical gap. The argument does allow a matching contact with only one packed leg, ordinary contacts sharing a label across heads, and arbitrary ordinary contacts at tips outside the matching. The one-leg condition of Theorem 4 applies to *all* ordinary contacts of an owner at a matched tip. The proof does not establish the unrestricted transfer or Tuza's full conjecture.

The prefixes below identify the original local files reviewed before packaging, link updates and notation cleanup.

~~~text
f9d00be74678a923  tuza-support-review/local.md
b48b0b66f9d5fab0  tuza-support-review/test_local.py
a7db7bcd05c97e11  tuza-support-review/rebuild.py
730c4ac86cce68e0  tuza-support-review/test_local.txt
c323cf1e7c7f23f7  tuza-path-review/support.md
455768df425cb35d  tuza-odd-repair/joint.md
be836f192afb5e09  tuza-redirection/redirection.md
~~~

## Hypotheses and exchanges

Take a finite simple graph $F$, a triangle-free induced graph on heads $U$, a matching $M$ in $F-U$, and a new vertex $x$ adjacent precisely to $U$. Fix $q$ edge-disjoint native triangles in $F-M$, each with two heads. Assume no packing larger than $q$ exists in $F$ or in $(F-M)+xU$. This already forces the third rank $\nu(F-M)=q$. The target is a transversal of size at most $2q$ for all triangles of $F+xU$.

The first rank excludes an exterior triangle and any contact with no packed leg. The second forces each head edge to be a native base by its spoke triangle. It forces both legs packed at each ordinary contact by replacing a sole incident owner by its spoke and then packing that contact.

The proof uses the [joint exchanges](exchanges.md#joint-exchanges) with locally chosen witnesses. I checked each exchange in the graph without matching labels and with spokes.

1. If $abR$ has witness $aRS$ and alternate $abT$, then $T$ avoids $R,S$. Otherwise $bS$ would create the second active leg at the source. With witness partner $ahS$, a free $aT$ permits $aRS,xah,abT$ for two owners. An owner of $bT$ can move to a spoke since its other head avoids $a$ by base uniqueness and $h$ by triangle-freeness.
2. At recipient $acT$, an opposite contact $cTV$ with partner $cdV$ permits $aRS,xah,abT,cTV,xcd$ for four owners. The two ordinary labels differ even if $V$ is $R$ or $S$. Base uniqueness excludes $h=c,d=a$. Triangle-freeness gives $h\ne d$ and $b\ne d$. An owner of $bT$ avoids $a,c$ because $acT$ is packed and avoids $h$ by triangle-freeness. Its only possible obstruction to a spoke move is $dbT$. Thus $dbT$ is forced and $dTV$ is ordinary. The partner $cdV$ has both legs active. This is impossible under Theorem 1 and impossible for an internal contact in Theorem 4.
3. At $acT$, opposite requests $abT,cdT$ with different supports $aRS,cPQ$ have four distinct outside heads $b,h,d,k$ on their source and partner bases. The two supports, two alternates and two partner spokes give six triangles for five owners. Any further owners at $bT,dT$ moved to spokes have disjoint bases if distinct. A shared owner need only move once. The only forbidden collisions are $bkT,dhT$ since $bh$ and $dk$ would give triangles among heads. In the first case replace $cdT,xck$ by $ckT,xcd$, and move just $bkT$ to $xbk$. The seven triangles for six owners do not need $dT$, so the other collision does not interfere. Exchange the sides in the second case. Hence the supports must have the same label.
4. The [opposite-contact exchange](exchanges.md#row-redirection) remains valid with unrestricted unexposed tips. Ordinary contacts on both legs of $acT$ with different labels would pack together with both partner spokes for three owners. The partners' outer heads differ by triangle-freeness. Thus a single purchase meets every ordinary contact at any unrequested unexposed owner.

## Stability of the designation rule

Every ordinary label that needs assignment gets just one head. Opposite requests would have that same head by item 3, which is impossible. A designated leg is inactive in the contact system under consideration. A free leg can never be requested. At a nonidle exposed owner item 2 excludes a request on an inactive leg. An idle owner's designation is permitted only with a persistent opposite request, so its designated leg also stays free of requests. An assignment made before a later designation is retained. If that designation adds a blocked owner to an assigned contact, the new owner becomes supported too.

For the first cover pay the active and requested legs of unblocked owners in the designation system. Each such owner costs at most one. A missed matching contact on an undesignated label has no active or requested leg. It must meet an idle owner with no request or it would remain eligible. That owner can pay the label. For the second cover only active legs are needed. An undesignated label with a hard contact has an idle owner since a hard contact lacking one could never be requested. The matching condition separates the allowances of different labels.

## Checking the one-step comparison

At each tip at most one owner is blocked. At both ends of a row-graph edge the unique blocked owner's only possible active leg is in that row. Any assigned contact meeting a blocked owner on this label must therefore be the edge itself. Both ends become supported. At two unsupported tips no ordinary contact in the designation system can touch either blocked owner. Otherwise its label must have a selected contact meeting one of them.

The [earlier support argument](support.md) now uses a bipartite matching of owners. At alternate $abP$ with unsupported target $afP$, base uniqueness gives $b\ne f$. The leg $bP$ is outside the designation and, if packed, belongs to an unblocked owner. An active $bP$ is already paid in the first cover, justifying the restriction to inactive incoming legs. The matching's minimum vertex cover guarantees payment on every alternate of a removed source base whose requested leg is an unsupported remaining leg and whose other leg is inactive. All other requested legs of removed sources are paid at unblocked owners or in the same live row. Native triangles use the purchased source legs and spoke triangles use the purchased row spokes. Head triangles are absent.

For a matching of size $p$ every selected target tip and every source base is distinct. With $h$ blocked owners, $w$ designations, $D=h-w$, and $g$ free incoming legs, the comparison in $F$ keeps $q-h-(p-g)$ native triangles, uses $w$ designations and inserts $p$ alternates. The revised lists have at most one unused leg at each tip. Every old row edge survives because the deleted target was unsupported. Thus matchings totaling $m'$ in the revised rows give distinct ordinary labels and $g+m'\le D$.

Omitting the $p-g$ displaced allowances in the second cover cannot affect undesignated matching labels. A displaced owner's only possibly active leg is newly listed. A deleted target leg has no blocked partner in its row and cannot meet an active leg of another displaced owner because both tips would have unsupported blocked owners. Thus only revised row edges remain. A nonempty row is triangle-free by absence of exterior triangles. At least one endpoint of a matched edge has no unmatched neighbor, since equal neighbors give a triangle and distinct ones an augmentation. Omitting this endpoint from all matched vertices gives cost at most $2m-1$ for a row of matching number $m$. At least the $k$ originally live rows save one each.

## Unexposed payments in Theorem 4

All assignments, activations and row edges use internal contacts only. The one-leg condition at matched tips also counts contacts with external partners. This extra strength matters when an ordinary contact $cTV$ at an unexposed owner $acT$ is missed by the unexposed payments alone. That owner had to pay for a request on $aT$. Item 2 forces $cdV$ to have two active legs in the full graph, making $V$ unexposed. It too had a request away from the contact. Applying the exchange in reverse forces $aTV$. Item 4 puts all contacts of these two owners on the common label.

At $aT$, the owner of $cV$ determines $d$, then the owner of $dT$ determines $b$, then $ab$ determines a unique requesting source. The other endpoint gives the same uniqueness. Each owner misses at most one contact, since its paid leg meets all contacts there and its unpaid leg is on only one ordinary label. Replacing the two payments of each missed pair by the label therefore saves at least $r$ payments in each cover and costs at most $2r$ retained source bases in the spoke cover. Marked sources still have their active legs bought in live rows. These savings cannot double-count displaced allowances because all displacements occur at matched tips.

The two costs add to at most $4q-2D+g+2m'\le4q-g$. Empty rows and zero-size matchings give the same conclusion with their corresponding terms zero.

## Independent finite checks

Use Python 3.10 or later with assertions enabled. I used Python 3.13.5. From this directory run

~~~sh
python3 -B test_local.py | diff -u test_local.txt -
python3 -B check.py | diff -u check.txt -
~~~

Both differences were empty. The [standalone reconstruction](check.py) creates the five graphs without importing the developer's code. For each rank it visits non-native triangles in sequence. It gains one for each triangle taken and loses one the first time each native owner is excluded. This is exact because all untouched native owners can be restored together. A state retains unavailable future choices and the lost owners still incident to some future triangle. Equal states have identical continuations, so it suffices to retain the largest gain. The [output](check.txt) confirms the rank triples at sizes 16, 19, 18, 24 and 28.

In the first example I checked the size-14 comparison packing, both ways of meeting the one bipartite edge at size 28, and all 25 choices of the two cycle covers at size 31. In the fourth example I checked the unique missed contact $cUV$ under the indicated requests, the size-22 comparison packing, the size-43 spoke cover with two marked bases and all 625 choices of cycle covers at size 49. Coverage was tested against every triangle in $F+xU$. These are illustrations of the proof and make no universal verification claim.
