# Review of the equal-tip exchange

26 December 2026 UTC. Agent-assisted mathematical review for Tuza #343. I reviewed the original draft independently, found a gap and contributed to the replacement proof in Section 3. My check of the repaired version is a contributor check. A [separate reviewer](combination-audit.md) subsequently checked the revision. The file called `equal-repaired.md` in the table below is integrated as [the common-tip argument](equal-geometry.md). No Lean or Rocq verification or priority claim.

**Finding.** The original argument did not justify avoiding an edge opposite $rt$ in a four-clique. The revision fixes the change at that unit, uses the other page when needed, and counts a possible conflict at the new unit. I found no remaining gap in the revised argument. The tests below check local claims. They do not search all maximum packings of arbitrary graphs.

## Claim and inputs

Use one fixed **maximum** packing of a finite simple graph and one family of chosen type 3 exceptional owners. Use all enlarged demands between core owners, defined in [the direct proof](direct.md), including the two unmarked positions of each one-mark owner as virtual connectors. A participating core owner $X$ is uniform when exactly one of its positions occurs in these demands. The comparison owner $T$ must have a demand at the indicated position but need not be uniform. Their opposite spokes must be **different edges of the same packed face**, with a common tip. The conclusion is degree at most three for $X$ in the enlarged demand system. The claim allows both orientations of demands at $X$, repeated uses of a spoke and five-clique units away from the labels. No assertion here settles the general conjecture.

I used the local files at commit `377ea8ed922d0cae588c5256b6d6672111f3a78c`, in particular the [unit lemma](../packing-units/units.md), [transport proof](../frontiers/transport/proof.md), [localization lemma](../labels/localization/localization.md), [roles and geometry](donor-geometry.md), [initial exchange](three.md), [local packing options](eight.md), [two-demand proof](two-units.md) and [its repair](two-units-review.md). The following SHA-256 prefixes identify the drafts I compared.

| File at review | Prefix |
| --- | --- |
| Original `equal-geometry.md` | `2e7d8c888b62` |
| Revised `equal-repaired.md` | `599761e0cf66` |
| `eqgeom-local.py` | `b2315cfc1ba9` |
| `virtual-structure.md` | `13e3bad654cc` |
| `unequal-virtual.md` | `ccd425231911` |

## The gap and its repair

The original Section 3 allowed $N_r$ to avoid an arbitrary individual conflict at $J$ when $Jr$ is residual. Let a four-clique on $J,r,t,q$ pack $Jrt$. Then $Jq$ was unused, and each replacement triangle avoiding $rt$ contains $Jq$. The same issue occurs when the old triangle is $qrt$. Thus an unused spoke $Jz$ with $z=q$ may be forced by the stated local rules. The draft dealt with this problem only in an exceptional configuration involving $bl$. This is a counterexample to an avoidance step. I do not claim the diagram extends to a graph violating the proposition.

The revised proof fixes $\alpha=J$ whenever $J$ sees $r$. The residual triangle $Jrt$ places either packed prescription in a single unit $P$. If neither is packed there is no duty at $P$. Otherwise omit $t$ in a four-clique, or choose a new center $q$ outside $J,r,t$ in a five-clique, matching $J$ with $r$. The replacement uses exactly $Jr,Jq$ at $J$. The same choice is used for every initial attempt. In particular the list of tips to consider does not grow with the number of demands. Since $E$ is disjoint from every unit through $r$, its genuine conflict is disjoint from a root conflict at $P$. The source $B$ avoids every contact at $J$. The reason is that each such contact contains $r$, by $Jr$ and private-parts separation for ordinary contacts or uniqueness of the neighbor of $J$ for protections. The bare $rk$ cannot contact $J$ since $k$ misses $J$ and sees $x,p$.

For a forced unused $Jz$, use $dwz$ and free $dz$ in $H$. The owner edges $Jd,Id$ separate $H$ from changes through both roots. The owner edge $df$ separates it from $V$, and $d$ misses $x,p$ in $W$. The only remaining duty at the one-mark owner is the already counted protection $wz$.

* When $z=r$, $E$ misses $H$. Two different units $B,H$ can share only an edge incident with $r$. If they coincide, free the two incident requests there for this attempt. The new choice cannot affect the partner unit by separation at $Y$. That unit $H$ also misses $w$ and meets $P$ only at $r$.
* When $z=q$, $r$ misses $d$ by uniqueness on $Jd$. Any edge shared by $B,H$ contains $z$ by $rz$, so $H$ can avoid it and $dz$. Charge the attempt if $E$ consumes any edge of $H$. The exterior vertex $z$ and the distinctness of $H$ for distinct terminals with that same tip give at most one charge at a genuine unit $E$. For virtual $E$, only $hl$ can occur, because $b,e$ miss $z$ by the owner edges $br,er$ and $z\ne t,k$. The edge $hl$ together with $z$ identifies at most one unit. A bare $be$ is excluded.
* Neither endpoint of a charged edge sees either root. The only possible such neighbors in $H$ are $z,v$, both outside $E$. A protection incident to the charged edge at a nontip endpoint $a$ would require an owner edge $Ja$ or $Ia$. In the first case its tip is $z$ by $az$. In the second case $a=d$ is excluded by the core position $Id$ in $Y$. Otherwise $Iad$ is an ordinary pair, forcing the position $Ia$ to be marked. Its opposite spoke must then run from the third terminal of the protected demand to its tip and be packed opposite $yp$, forcing that terminal to see $p$. This contradicts uniqueness on its edge to the private vertex of its partner. Thus the charged edge is disjoint from ordinary contacts and protections. An incident change cannot spend both. A matching change at $E$ cannot spend a charged edge because each new edge touches $b$ or $e$.

When neither root sees $r$, a separate $A_\alpha$ can avoid the one conflict or unused spoke at its own root because that edge meets $\alpha t$. The unit $N_r$ has no root. Avoidances at the common tip and at $r$ are assigned to $N_r$ and $B$ respectively. These instructions never ask a four-clique to avoid opposite edges.

## Other sections

1. **Labels and aliases.** In $U$ the opposite pairs are $xt,yp$ and $yt,xp$. Thus $V$ packs $fv$ opposite $yp$ and $W$ packs $gk$ opposite $xp$. In particular $x$ sees $g,k$, preventing either root of $X$ from seeing them by uniqueness on its edge to $x$. The argument at $y$ excludes $bv,rv$. A residual $hy$ would give the ordinary pair $hby$, with $el,rt$ opposite a common label. Its endpoints would be two common neighbors of $e,r$. The revised proof uses this contradiction directly, avoiding a possible misuse of the enlarged-demand rule when $D'$ itself is the one-mark partner. When $ey$ is residual the ordinary pair $rye$ has two core owners, so the different-connector test does apply. For each chosen orientation, $i$ is the terminal shared with $Y$, and the virtual position if present is $jd$. The actual inserted pages use different owner edges from the two demands. Identifying $d=e$ causes no repeated owner edge. The four core owners and the packed face are replaced by six triangles, with one replacement per one-mark owner used and unchanged packing sizes elsewhere.
2. **Distinct requests.** The partner-slot property in the contact proof and the uniqueness of a demand on a particular terminal triangle give distinct $v$ and distinct $d$ across the two orientations. The private parts at the common label forbid adjacency of two $v$. The terminals $d$ lie outside all these private parts. Thus a charged genuine request represents just one demand. An unused physical protection can be charged twice only at one owner with the two unmarked positions $jd_1,jd_2$. Then $jz$ is packed. A repeated initially unused $jz$ therefore needs the separate switch argument.
3. **Rooted $E$.** The source uses $Jb$ and just one further edge at $J$. Only the latter can directly consume a genuine request. With virtual $E$, $Jb$ can be packed and its clearance is consolidated with $bt$. A third unit through $J$ cannot receive two different root conflicts from genuine $E,N$ since these already share $Jb$. With virtual $E$, a further edge $Jq$ in the presence of $Jh$ would put $q$ as an additional common neighbor on $bh$. At $B$, a switch obstruction opposes $dz$ in a four-clique, and each of at most two tips other than $b$ can contribute at most one failed switch. A switch at $b$ is protected by separation on $br$. The endpoint argument above separates these obstructions from ordinary contacts and protections. In a matching change the edge through $r$ cannot obstruct a switch or meet a contact at $J$. Avoiding its sole possible contact at $I$ is compatible with avoiding an overlap with $A_I$, since that overlap already exhausts contacts at $I$. Thus $B$ costs at most two in addition to one direct loss.
4. **Double protections.** The choices at $B,E$ are counted against all units through the roots, including reserve units. If each consumes one double protection, neither can consume an edge in any such unit. For $B$ consuming $d_1z$, insert $jd_2z$ and free $jz$ in $K$. The edge $d_2z$ cannot be consumed at $E,B,K$ or a unit through $t$. When $r$ sees $j$, uniqueness on $jd_1$ forces $r=z$, so the packed $jr$ puts $t$ in $K$ and $jr,rt$ can be freed together. In the other case an overlap of $K,N_r$ first requires $t$ in $K$ by $jt$, and then $z$ in $N_r$ by $rz$. The only shared edge is $tz$, avoidable with $jz$. Changing to $\alpha=i$ leaves at most one root conflict at the partner unit and no remote conflict. The rechoice is valid even though the initial attempts held $P$ fixed.
5. **Two remote conflicts at one unit.** Disjoint unused edges at a unit avoiding its root force a five-clique centered at that root. At most one partner request lies there. For every other failed demand the connector is ordinary at the center. Switching to $egk$ removes the contact from $B$ because only one unit through $k$ can meet $K$ in an edge. A possible remaining contact at $E$ cannot prevent any single prescribed edge from being freed in this five-clique. At the other root, $E$ and the new source $B_e$ each reach at most one of the distinct partner units. Consolidating the duties through $t$ leaves at most one root conflict at every other such unit. Thus the switch loses at most two ordinary connectors in addition to the one possible partner.

## Reproduction

Use standard Python 3.10 or later with assertions enabled. I used Python 3.13.5. Keep the three independent programs together and run the commands from their directory.

~~~sh
python3 -B eqgeom-local.py
python3 -B eaudit-local.py
python3 -B eaudit-glue.py
python3 -B eaudit-alias.py
~~~

The supplied checker reproduced the counts in the draft. The independent [local test](eaudit-local.py) builds all edge-disjoint triangle families, retaining those of maximum size. It found 4 and 15 packings. The relevant counts are below. The source tests include ordered assignments to contact roles, so their counts are not counts of nonisomorphic graphs.

| Test | Four vertices | Five vertices |
| --- | ---: | ---: |
| Mandatory $Jq$ when freeing $rt$ | 48 | 0 |
| Consolidated $P$ or $N$ | 72 | 780 |
| Rooted $E$ | 24 | 240 |
| Source $B$ with rooted $E$ | 336 | 6,420 |
| Outside sources, neither root sees $r$ | 120 | 1,200 |
| Source $B$ when $J$ sees $r$ | 120 | 1,380 |
| Source $E$ with a possible switch charge | 24 | 720 |
| Disjoint root and remote conflicts | 0 | 120 |
| Disjoint remote conflicts at a centered root | 0 | 30 |

The [overlap test](eaudit-glue.py) glues $P,B,H,E$ along selected shared edges or vertices, including a bare $rk$ and the case $B=H$. It allows $B,H$ to share an edge at $z$ and $E,H$ to share a disjoint edge. It found 144 diagrams admitting 30,296 local initial packing tuples. For these diagrams it checked 1,600 choices of replacements at $P,B,E$, counted once per diagram independently of the old tuple. Of these, 1,492 extend to $H$. All 108 failures occur among the 468 choices charged to $E$.

The [alias test](eaudit-alias.py) tries equalities of $d,e$ and assignments of the virtual owner vertices and tips to existing or fresh vertices. It applies ownership, prescribed residual edges, tip uniqueness and the stated auxiliary separations. It retained 46 diagrams and tested 300 page layouts. These included one direct loss, two required changes of an unused spoke and 54 possible collisions at protected edges. The script tests edge coincidences before requiring a compatible packing in every outside unit. Those counts therefore include possibilities that the full graph hypotheses might rule out.
