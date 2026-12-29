# Independent review of retirement and the paired-dependency tests

29 December 2026 UTC. Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [retirement](../../retirement.md) and [removing the paired tests](../../resolve.md), including the two constructors and their examples. The [previous packed-leg review](../packed-review/review.md) covers the underlying waiting procedure and its dependencies. The [input digests](inputs.sha256) identify the installed versions. The coordinator also checked the six original review digests before adjusting relative paths, headings and Markdown notation.

**Verdict.** Both conditional theorems pass. In particular the seven-for-eight exchange works even when the only additional witness has the same label as the opposing witness. A restored leaf can lose its source place after supplying a permanent or waiting step. Its protected status still supplies the required free base. Section 5 tests this interaction independently. The three local tests of the second theorem remain, as do the rank, native and one-leg hypotheses. This is partial progress on the transfer problem. Tuza's conjecture remains open. No Lean or Rocq proof was supplied or checked.

## 1. Exact scope

Take a finite simple graph $F$, heads $U$, a matching $M$ outside $U$ and a new vertex $x$ with neighborhood $U$. Triangle covers and packings use edges. Require

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and a packing of $q$ triangles in $F-M$, each with two heads and one exterior tip. Each native triangle owns its head edge, called the base, and its two other edges, called legs. At an owner with tip incident to $M$ (exposed), at most one leg occurs in any ordinary contact. Such a contact has one head and exterior edge outside $M$. An internal contact has both tips exposed. Only internal contacts determine activity, witnesses and assignments. The conclusion in both cases is the existence of $J\subseteq F[U]$ such that

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J).
$$

Both use the following tests, in both orders at a native $acT$. A potential request comes from a clean internal witness, before any assignment. At $abR$ the contact $aRS$ with partner $ahS$ is clean for $abT$ if $bhT$ is not native.

1. All ordinary contacts at an unexposed receiver admit one common covering edge when nonempty.
2. Against a potential request from $abT$, test the opposite contact $cTV$ with partner $cdV$ if $T$ is unexposed or $V$ exposed. Require $d\ne b$ and a clean witness with partner head different from $d$.
3. For opposite potential requests $abT,cdT$ on distinct labels, if $b\ne d$ require some pair of clean witnesses on distinct labels with both partner heads and both incoming heads pairwise distinct. If $b=d$, require that $acT$ have no ordinary contact.

A prescribed leaf is an exposed native with one internal contact, to a center outside the prescribed set. If this contact $aRS$ has a collision ($bhT$ native and $aT$ present), the center needs a different internal contact on a label carrying just one internal contact. Omit only requests **from** prescribed leaves in these tests. Receivers and partners remain. Retirement retains the [extra cancellation safeguard](../../witnesses.md#1-what-must-be-controlled) and [common-leg pairing test](../../packed.md#1-statement) for pairs without prescribed leaves. The second theorem removes both safeguards. It allows the prescribed set to be empty, in which case no private-label starter is required. Its optional leaves still count as potential requesters.

## 2. Guarding a center and paying for its leaves

**Starters and assignments.** A starter label has a unique internal contact, so repeated choices are consistent. For a collision at $aRS$ with center $abR$, a different partner has a different outside head by base uniqueness. The native $bhT$ already owns $bT$. Thus the starter is clean at $T$, even if it has its own collision at another tip. The leaf keeps its base. A mark on cancellation therefore suffices at the center, and a joint payment need protect only the center's alternate through this pair.

The first assignment rule settles every incident internal label at a blocked nonleaf. Its support status cannot change. At an unprotected blocked leaf, its unique internal label is either pending with a reserved center, assigned to its own contact with the center already reserved, or taken by another contact. In the last case the competing blocking rule must give a guard at the opposite tip. Only one owner is blocked at the leaf's tip, and the leaf's unique contact was bypassed. The opposite guard differs from the center. On a fixed label the center's one active head determines the contact uniquely. Hence the center is unblocked at a tip barred from displacement. A private starter cannot bypass another contact.

**Promotion.** A blocked unsupported nonleaf has no retained edge. At another blocked nonleaf the one active leg on each side would force the actual contact to be assigned. A protected leaf already has its assignment. At a displaced tip no guard is possible, so the blocked nonleaf's assignment rule again forces the actual contact. An unprotected blocked leaf has no retained edge by definition. Replacing eligible entries therefore loses no retained edge.

Between two displaced entries, the label cannot have a competing earlier assignment. A blocking rule would guard an endpoint, a private starter would be this very contact, and a previous assignment by promotion would fix both entries already. A blocked leaf bypassed by a new such assignment must already have a reserved center, because neither tip is guarded. No subsequent blocking can occur at those two tips. This closes the induction for the bypass argument.

The simultaneous test must include waiting and provisional entries **before** deciding which to promote. Protect one displaced leaf at each listed unreserved center where possible. This retains their contact and promotes every temporary endpoint incident to it. In consequence a permanent leaf displacement is protected and has a listed center. A final temporary leaf displacement either has a reserved center or has its center outside the temporary lists. In the second case its center cannot be a removed blocked target. The first assignment rule would force the actual contact, since the leaf displacement tip cannot be guarded. This would support the blocked center and bar it as a target. Thus this center is unblocked and undisturbed. Any unlisted reserved center is likewise undisturbed. Its protected contact would force promotion if it were temporarily displaced.

**Exchanges.** In a live row an unlisted reserved center can exchange its native for its protected contact. Its protected leaf must be blocked. Neither endpoint participates in the retained matching. A nonleaf pair with just one assignment each and one listed endpoint has a blocked listed endpoint. A permanent displacement would have an incident retained edge, hence either both endpoints listed or another assignment. The blocked partner's assignments are final. This permits the previous sponsoring exchange. If the sponsor later becomes a reserved center, the protected contact supplies another assignment and resolves the old collision. Replacing its exchange preserves its source place and any outgoing step. With neither endpoint listed and only this assignment, neither can be a source through it. Distinct final exchanges have distinct assigned labels. Their active legs cannot be inactive incoming legs, designation legs or unsupported targets.

## 3. Why the two extra tests can be removed

I checked Lemma 2 in [the second theorem](../../resolve.md#2-all-dangerous-partners-are-leaves) independently. Suppose $abR,ahS$ collide at $bhT$ and $abR$ has a clean request at $acT$. Assume both endpoints are outside the prescribed set. Any further internal witness of $ahS$ is clean for $ahT$, because $bhT$ determines the unique dirty partner. If cancellation at an unexposed receiver is possible, the ordinary exchange forces the opposite partner to have outside head $h$. The additional clean request then violates test 2 with incoming head $h$.

For a common incoming head $b$, fix a clean witness of $cbD$. Any further witness of $ahS$ must share its label, since different labels give the impossible unequal-head exchange by test 3. If $S=D$, $bRS$ activates $bR$ in addition to $aR$. Thus the label is $DS$ and the contacts are $aDS,cDS$ with partners $ajD,ckS$.

Remove $abR,ahS,ajD,cbD,ckS,bhT,acT$. Insert

$$
aRS,\quad cDS,\quad abD,\quad ahT,\quad cbT,\quad xaj,\quad xbh,\quad xck.
$$

The ordinary labels give $R\ne S$ and $D\ne S$. The three natives using $b$ give distinct $R,D,T$, and $h$ separates $S,T$. The two natives at $T$ give four distinct heads. Base uniqueness excludes $j$ from $a,b,c,h$ and $k$ from $a,b,c$. Uniqueness of $hS$ excludes $k=h$. Equality $j=k$ would activate both legs of $ajD$ via $jDS$ and $aDS$. Thus the six spokes are distinct. The only nonspoke edges used outside the removed triangles are $RS,DS$, distinct and outside $M$. The eight triangles have 24 distinct edges, contradicting the rank with spokes. The dependent partner must be a leaf in either case.

This argument uses **all possible** internal contacts, even those that never get assigned. In particular it rules out the coincident-label alternative in [the obstruction note, Section 3](../../obstructions.md#3-shape-of-a-paired-dependency-at-a-common-incoming-head). The motivation in Section 1 there also checks out. Against an internally active opposite leg, equality of the incoming and opposite partner heads would activate both legs of that partner. Distinctness of the partner from both outside heads contradicts the ordinary exchange. The forced common partner is unique. Any second, dirty witness on the requesting side has a leaf partner, since a further witness there would force that same common partner and hence an exterior triangle. This observation alone does not remove test 2.

**Optional sources.** A collision with two nonleaf endpoints therefore cannot cause either dangerous dependence. For an optional leaf, its one contact has only one dirty tip. A clean request from the leaf at any other tip protects only its own alternate. If the center acquires a second assignment, it issues a clean request at the collision tip and the leaf keeps its base. If the contact stays unassigned, the leaf has no place and every source use by the center has a clean witness there. With only that assignment, a direct payment protects both alternates when either can drop.

A listed unresolved leaf is protected. A displacement requires protection, and for a blocked leaf a different reservation would already give a second assignment at the center. Restoration adds one source place and one direct charge. If only the center is listed it must be blocked with final assignments, so that the unlisted leaf can be sponsored. A final temporary displacement of this sponsored leaf is impossible because it would gain protection and be promoted. Listing it converts sponsorship to restoration. With neither listed and just the one assignment, neither can supply a step.

A restored leaf that loses its place remains permanently protected. Its native was omitted through blocking or permanent displacement. Its base therefore remains free for its old permanent step or for the enlarged graph of a waiting step. In the latter case the source still keeps its base in the cover. If the wait is released, source eligibility must be recomputed. An issued clean request at the collision tip through another contact already prevents any future restoration through this pair.

## 4. Counts and simultaneous compatibility

Use the notation of [retirement, Section 4](../../retirement.md#4-two-covers). In a live row $i$, the number of protected leaves is $B_i+R_i=c_i+u_i$ by the one-to-one reservation rule. Let $t_i$ count outgoing permanent or waiting steps whose restored source no longer has a place. The exact available count, with $e_i$ restorations and $s_i$ final sponsors, is

$$
A_i=N_i+P_i-R_i+u_i+s_i+e_i-o_i+t_i.
$$

All other outgoing steps use distinct current places. In retirement alone $e_i=t_i=0$. The spoke contribution before marks and provisional charges is bounded by

$$
1+N_i+B_i+s_i+z_i+e_i-A_i=1+c_i+z_i-P_i+o_i-t_i.
$$

In the base cover buy every listed reserved center, then one endpoint of each isolated unresolved nonleaf edge. These isolated pairs cannot touch a reserved center, since protection would give a different assignment. On the remaining triangle-free row, endpoints of a maximum matching cover all edges. If nonempty, a matched pair cannot have distinct unmatched neighbors by maximal size or a common one by triangle-freeness. Thus one endpoint can be omitted. The comparison can use $m_i=c_i+z_i+m_i^0$ disjoint contacts.

Skipped leaf contacts are covered by a paid center, an undisturbed unblocked leaf, or an undisturbed unblocked center as in Section 2. In the spoke cover a protected leaf with listed center gives a live row. Outside live rows such a center is unlisted and paid. At a blocked unprotected leaf the ordinary incoming request rule applies. A leaf is active and hence cannot itself be a flexible receiver. In the special switch $m_i^0=0$, keeping all bases and buying centers and isolated pairs costs $c_i+z_i-P_i$ against the upper estimate with $t_i$ discarded. This saves at least one. Permanent target purchases persist. A joint substitution at a promoted waiting target protects the actual incoming leg. No second dropped dirty alternate can depend on this substitution by Section 3. A different request there has an independent payment or the original target purchase. Other rows therefore keep their required coverage.

Summing the two estimates cancels the center, direct-pair, waiting, provisional, special-row and cancellation terms. The comparison still has $q-D+g+m+\nu(J)$ triangles. Each exchanged native supplies its base, and the protected contacts and sponsors use distinct assigned labels away from the retained matching. Permanent sources are distinct, including stale sources. Waiting corrections use an idle blocked receiver base and an active reserved source base, disjoint across waiting obligations and free of permanent use. The sum of the covers is at most $4q-2D+2g+2m+\tau(J)$. Applying the rank of $F$ to the comparison gives the stated inequality.

## 5. Independent example with a stale waiting source

Take the following graph, with lowercase heads, uppercase exterior vertices and no prescribed leaves. Each native contributes its three edges. Add exactly the displayed ordinary and matching labels and extra legs.

~~~text
natives   anA apB unC upD aeR asS esT azP arT dsK dlO vsE vlF adU sfU dyW yrX
ordinary  AB CD RS RP KO EF WX
matching  AC BD RL SM PQ KE OF UW XI
extra     sM zQ
~~~

All three ranks are 17. The optional leaf $asS$ at $aeR$ has a dirty alternate at $T$ and can request $aU$. The other possible requests are $aT$ from $aeR$ and $dU$ from $dsK$. Thus $adU$ is the sole common candidate, with incoming leg $sU$ packed by $sfU$.

The six hard contacts $nAC,pBD,sSM,zPQ,sKE,lOF$ are always eligible and all are eventually taken. The additional $dUW$ can enter precisely after $nAC,pBD,sSM$ and before $zPQ$. The first two make row $a$ live, the third assigns $aRS$ and restores its leaf, and the fourth would assign $aRP$ and end the restoration. The other endpoint $dyW$ has active $yW$. At entry the flexible receiver requires the waiting step $asU$. The displacement $sfU$ is isolated. The later $zPQ$ leaves that waiting step with a stale source.

Of 972 designation orders, 720 finish without $dUW$, 36 take it with one request at the receiver, and 216 take it with two. In the waiting ending, the dropped base $ds$ leaves $dsU$ uncovered. Adjoining $ad,as$ gives the sole triangle $ads$ of $J$. Each of its three minimum covers converts correctly by retaining $ds$ or buying $sU$. The comparison uses $ads$ simultaneously with the exchanged contact $aRS$, the four row matches $aAB,uCD,dKO,vEF$, the designations and the remaining undisturbed natives. Its size is 17 in both endings. The spoke cover has size 32, and the base cover has size 31 with the wait or 32 without. The [independent reconstruction](waiting.py) checks the [two endings](waiting.txt) directly without either supplied constructor.

## 6. Reproduction

Use Python 3.13.5 with assertions enabled. Keep the surrounding directories, including the original rank routine, [independent triangle and rank code](../audit.py), [joint enumerator](../joint-review/enumerate_orders.py) and [packed fixtures](../packed-review/fixtures.py). No third-party Python modules are needed. Run here and expect matching digests and empty differences.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../retire.py | diff -u ../../retire.txt -
python3 -B ../../resolve.py | diff -u ../../resolve.txt -
python3 -B hypotheses.py | diff -u hypotheses.txt -
python3 -B waiting.py | diff -u waiting.txt -
python3 -B validate.py | diff -u validation.txt -
~~~

The [retirement](../../retire.txt) and [resolution](../../resolve.txt) runs reproduced byte for byte. The [hypothesis checker](hypotheses.py) rebuilds the [seven retirement, eight resolution and seven additional inputs](cases.py) and checks actual native and contact incidence, three exact packing ranks and the tests above. It also verifies the seven-for-eight exchange by edges. The [output](hypotheses.txt) gives the name, rank, retirement criterion with the specified prescribed set, number prescribed, number optional, number of common candidates and number of dangerous pairings. The rank-nine boundary from the earlier review succeeds with a prescribed leaf under retirement, and with no prescribed leaf under the second theorem. Its two covers have size 16. The rank-eleven example also succeeds with no private second witness.

The [stress driver](validate.py) inspects the two supplied constructors' final states. It considers each of 19 distinct graphs, every admissible prescribed set of size at most two for each procedure, and the first displayed set if larger. For the first displayed and empty sets it tries 24 seeded orders when eligible, and two for each other admissible set. It separately checks all cover and packing incidences, head packing and cover numbers, assignments, guards, protection, surviving row edges, exchanges, source places and stale steps. The [record](validation.txt) contains 1,902 retirement and 2,030 resolution runs. The last line counts runs with any stale source (37), stale waiting source (3), final wait (553), temporary leaf displacement (24), leaf target (94), permanent leaf displacement (584), unlisted center exchange (952), sponsor (318), restoration (246) or enlarged head graph (481). The seeded checks sample the procedures. Only the separate rank-17 analysis enumerates all designation orders for its graph.
