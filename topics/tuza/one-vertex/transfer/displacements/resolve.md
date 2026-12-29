# Removing the paired-dependency tests

Partial result for Tuza #343, 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/retirement-review/review.md). No Lean or Rocq coverage.

## 1. Statement

Use the three rank equalities, native packing and one-leg assumption in [the path reduction](paths.md). Use the [local tests](witnesses.md) in both orders at each receiver, reduced to the following conditions.

1. At an unexposed owner all incident ordinary contacts together admit a one-edge cover when nonempty.
2. Suppose $abT$ can request $aT$ at the owner $acT$, and $cTV$ is an ordinary contact with partner $cdV$. Test this when $T$ is unexposed or $V$ is exposed. Require $d\ne b$ and a clean witness for $abT$ with partner head different from $d$.
3. Suppose $abT,cdT$ can request opposite legs of $acT$ via clean witnesses on distinct labels. For $b\ne d$ require clean witnesses on distinct labels with the four outside heads pairwise distinct, as before. For $b=d$ require that $acT$ have no ordinary contact.

**Theorem 1.** With these conditions there is a subgraph $J\subseteq F[U]$ such that

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J).
$$

There is no extra restriction in test 2 to protect paired sources from cancellation, and there is no paired-dependency test in test 3. The common incoming leg in test 3 may be packed or free, with arbitrary matching contacts as in [the waiting-step construction](packed.md).

Optionally, one can first prescribe the set of retired leaves from [the retirement theorem](retirement.md), retaining its starter rule for prescribed leaves with a collision. In that case exclude only requests from the prescribed leaves when checking the three tests above. Taking the prescribed set empty requires no starters or private labels anywhere.

The idea is to show by a local packing exchange that every dangerous dependency has a single-contact endpoint. Keeping that endpoint's base can cure the dependency. We let it act as a source only while its partner lacks the clean request creating the danger.

## 2. All dangerous partners are leaves

Recall that a pairing with a collision consists of an internal ordinary contact $aRS$ at native $abR,ahS$, native $bhT$, and the extra edge $aT$. Its two alternates at $T$ cannot use that contact as a clean witness. Suppose the center $abR$ has a clean witness for $abT$ elsewhere. Thus it has at least two internal contacts. Suppose neither owner is a prescribed leaf.

**Lemma 2.** The owner $ahS$ has exactly one internal ordinary contact in each of the following situations.

* At the unexposed receiver $acT$ there is an ordinary $cTV$ with partner $chV$.
* At $acT$ there are potential opposite clean requests from $abT,cbT$ via different labels.

*Proof.* Any additional internal witness of $ahS$ is clean for $ahT$, because the owner $bhT$ of $hT$ permits only the original partner $abR$ to be dirty. In the first situation the resulting potential request from $ahT$ contradicts $d\ne b$ in test 2 with incoming head $h$.

For the second situation fix a clean witness from $cbD$ at the $c$ side. An additional witness of $ahS$ must have that same label. Otherwise the unequal-head part of test 3 supplies the witnesses for [exchange 4](../heads/REVIEW.md#2-rank-exchanges), contradicting the rank with spokes. As $bD$ exists and $bR$ cannot have an ordinary contact in addition to the active leg $aR$ of $abR$, we have $S\ne D$. The shared label must therefore be $DS$. Write its two contacts as $aDS,cDS$, with partners $ajD$ of $ahS$ and $ckS$ of $cbD$.

Now remove the seven native triangles

$$
abR,\quad ahS,\quad ajD,\quad cbD,\quad ckS,\quad bhT,\quad acT.
$$

In $(F-M)+xU$ insert the eight triangles

$$
aRS,\quad cDS,\quad abD,\quad ahT,\quad cbT,\quad xaj,\quad xbh,\quad xck.
$$

To verify this exchange, $R,S,D,T$ are distinct, using $RS,DS$ ordinary and uniqueness of the packed $b$ and $h$ legs. The six heads $a,b,c,h,j,k$ are distinct. The first four are distinct by the two natives at $T$. Base uniqueness gives $j$ outside the first four and $k$ outside $a,b,c$. Also $k\ne h$ by uniqueness of $hS$. If $j=k$, the ordinary contact $jDS$ would activate both legs of $ajD$, impossible at an exposed owner. Thus the spokes are disjoint. The ordinary labels are distinct and outside $M$. The five other triangles use different legs among the removed owners and different removed bases. This augments the packing, which is impossible. $\square$

In particular the zero-allowance case of [the obstruction analysis](obstructions.md#3-shape-of-a-paired-dependency-at-a-common-incoming-head) where the second label coincides with the opposite witness is ruled out by an explicit exchange. The lemma concerns actual contact degree before assignments.

## 3. Which leaves can still act as sources

Call an owner an **optional leaf** if it has one internal contact, that contact has a paired collision, and the partner has at least two internal contacts. Exclude the prescribed leaves themselves. Centers of optional leaves are neither prescribed nor optional leaves. An optional leaf also cannot be the center of a prescribed leaf, since its only partner has at least two contacts.

Apply the retirement construction to both types of leaf, with the following changes.

* Require starters only for prescribed leaves as in the statement. An optional leaf never requires a starter.
* Optional leaves issue all clean requests through their assigned contact, even if they cannot currently act as sources. Such a leaf's only dirty alternate is at the tip of its paired collision. Its clean requests at other tips can protect only its own alternates. A prescribed leaf still issues no requests.
* Use exactly the assignment, guard, protection, promotion and reservation rules of [Sections 2 and 3 of the retirement proof](retirement.md#2-assignments-payments-and-protections). An assigned optional leaf receives no nonleaf support and has the same target status as a prescribed leaf. We add some optional leaves to the source set under the rules below.

Call an optional leaf *unresolved* if its own contact is assigned and this is its center's only assignment. In a live row use the following rules.

1. If the unresolved leaf is listed, grant it an extra source place. We call this a restoration. Count one extra direct purchase for its paired collision.
2. If it is unlisted and its center is listed, use [ordinary sponsorship](paired.md#3-extra-available-sources) for this leaf. Its unlisted native can be exchanged for its contact. Count the usual one direct purchase for a sponsored owner.
3. In all other cases it gets no source place. This includes every optional leaf after its center acquires a second assignment.

A place allows an outgoing step or a dropped base under the usual conditions. A place occupied by an earlier permanent or waiting step is unavailable. Keep all earlier steps when a restoration ends. Keep the leaf's base then, and continue to use its step in the comparison if permanent. If a waiting step is canceled, the usual eligibility rules decide whether its source is available thereafter.

**Lemma 3.** All the extra sources and exchanges are valid. When a restored leaf loses its place while supplying a step, its base remains available to that step in the comparison.

*Proof.* A listed unresolved leaf is protected. A displacement on a leaf was promoted only by protection. A blocked leaf whose assigned contact is the only assignment of its center was protected by the blocking rules, since any different reserved leaf would give a second assignment. Thus the extra source is not a target. In the comparison its native was already omitted as blocked or permanently displaced. It remains protected, regardless of later assignments to the center. In particular a stale outgoing step, meaning one whose source lost its place, still has a free base. A stale waiting source likewise provides a free extra edge in the enlarged head comparison.

If only the center is listed, it must be blocked. As a permanent displacement it would have a retained row edge and hence a different assignment. A blocked nonleaf already has its final assignments, so the unresolved center will keep just this one assignment. The unlisted leaf is unblocked, since otherwise it would have been protected and listed. Its sponsorship can therefore use its own contact. A subsequent blocking or promotion lists it as a protected leaf, converting the sponsorship to a restoration at once. A final temporary displacement there would cause promotion, since its listed center has no other protected contact. These are all the conditions needed for the sponsoring exchange.

If neither endpoint is listed and the assignment is alone, neither is a source. The center cannot be an unlisted reserved source from this leaf, since that would list the leaf, nor from any other contact. A second assignment would also be necessary to sponsor the center through a different collision. Thus no direct payment is needed in this case. $\square$

## 4. Why coverage survives both omissions

For a collision with two nonleaf endpoints, an additional assignment at either owner produces a clean request at the collision tip. If the receiving owner is unexposed, a cancellation of this request requires an opposite ordinary contact. By the exchange in [the local tests](witnesses.md#2-the-exchanges-and-common-leg-payment) the partner on that contact must have outside head $h$ when the clean source is $abR$ and the colliding native is $bhT$. This is the first case of Lemma 2, so the other endpoint would be an optional leaf. The same reasoning applies when the opposite source issues instead. Thus the old extra safeguard is automatic for two nonleaf endpoints. For a request from $abR$ at an equal-head candidate with incoming head $b$ in its set of common possibilities, the second case of Lemma 2 gives the same conclusion. There is no dependent nonleaf alternate through this pairing. Unresolved collisions between nonleaves retain the ordinary direct-payment rule.

With a prescribed leaf, the retirement proof applies since the starter supplies a clean request and the prescribed leaf keeps its base. With an optional leaf there are three possibilities.

* If the center has a second assignment in addition to this contact, it issues a clean request at the collision tip. The leaf can no longer drop its base. Thus no distinct dropped alternate relies on that request through this pairing. The center is marked if the request is canceled, or has its own ordinary common-leg treatment as appropriate.
* If this contact is the only assignment of its center, no clean request through the pair is needed at its dirty tip. The direct purchase from Section 3 covers both alternates whenever either base is dropped.
* If the contact has no assignment, the leaf cannot drop its base. Any source use of the center has a different witness and hence a clean request at this tip.

A clean request from the optional leaf itself is used only away from the paired collision. It cannot create a new dependency because the leaf has only its one contact. This verifies the pairing conditions wherever the packed and unexposed payment rules used them. The arguments also apply during a designation. An issued clean request from a center at its paired tip requires a different assignment, so this leaf can never subsequently be restored while that request is present. A protected leaf cannot become a target. No later assignment invalidates a designation, an irrevocable promotion or a waiting reservation.

## 5. Count

Use the counts in [Section 4 of the retirement proof](retirement.md#4-two-covers). Include the newly sponsored unlisted leaves in $s_i$. Include the new outgoing steps in $o_i$. Let $e_i$ count final restored leaves in the row. Include them as leaves in $B_i$ or $R_i$ exactly as before. Then

$$
A_i\ge N_i+P_i-R_i+u_i+s_i+e_i-o_i.
$$

Every restored leaf has a separate source place and already has the active payment required for its native. Each stale step debits $o_i$ but no longer needs to be subtracted from an actual source place, explaining the inequality. The source count pays for all $e_i$ extra direct purchases. The spoke contribution is therefore at most

$$
1+N_i+B_i+s_i+z_i+e_i-A_i\le1+c_i+z_i-P_i+o_i.
$$

The special-row switch keeps the same estimate using this upper bound, since it keeps all bases in that row and omits all direct charges. A sponsored unlisted leaf is at an unblocked tip and its active allowance is still paid. In the base cover a sponsored leaf likewise pays its own contact. A restored leaf is protected, and its listed or unlisted center pays their contact in the base cover. The matching numbers and the selected comparisons are unchanged except for the new exchanges and steps justified in Lemma 3. Thus both cover estimates and the comparison inequality of the retirement proof apply. This proves Theorem 1. $\square$

## 6. Reproduction and limits

Run in this directory using Python 3.10 or later with assertions enabled and the [same rank routine](../local/rebuild.py) in place.

~~~sh
python3 -B resolve.py | diff -u resolve.txt -
~~~

An empty difference reproduces [the results](resolve.txt). The [checker](resolve.py) performs the earlier checks, now asserting that every dangerous pairing from Section 2 has a leaf as proved there. It constructs both covers and their packing comparison, with the extra source roles and stale steps. It tests the following features in addition to the previous regressions.

* The rank-nine failure of the earlier procedure succeeds without prescribing any leaf. A rank-eleven variant gives the center a competing contact on its second witness label, so that no extra private witness is available.
* The rank-15 and rank-19 examples check an unresolved leaf with only that leaf listed, with both listed and with only its center listed. Competing label choices in the last two cases allow both restoration or sponsorship and final resolution.
* At rank 22 the exposed source $asS$ takes a permanent step to $asU$ while restored. Simultaneous promotion gives a new witness to $dsU$. With the extra leg $sQ$ this issues a request at $dQ$ and permits another designation. The center $aeR$ gains the second assignment $aRP$. Its leaf $asS$ is then retired while retaining its previous step.
* At rank 25 the unexposed cancellation at $acU$ can occur even though $adW$ has the dirty witness $aAW$ with $asA$. The base $ad$ stays in the cover. The last check directly verifies the seven-for-eight exchange.

The three local tests stated in Section 1 remain. The theorem does not give unrestricted matching transfer or settle Tuza's conjecture.
