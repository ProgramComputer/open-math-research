# Freezing a common-leg request at the moment of designation

Partial strengthening for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/joint-review/review.md). No Lean or Rocq coverage.

## 1. Statement and motivation

Use [the local witness tests](witnesses.md). In test 3 with $b=d$ retain only the requirement that $bT$ be free and that $acT$ have no ordinary contact on either leg. **Remove all restrictions on matching contacts** at that owner. In particular there may be hard matching contacts on either or both legs, with no idle partner. All other hypotheses of that result stay in force.

**Theorem 1.** Under these assumptions one can construct $H\subseteq F[U]$ such that

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

The [rank-nine boundary example](paired-review/review.md#5-wording-and-boundary-checks) explains why the earlier procedure needs a change. A first request on $cT$ can lead to a designation using $aT$. A later request on $aT$ then needs a solution. If the two requests come from $cbT$ and $abT$ with free $bT$, buying $bT$ would handle both. The difficulty is paying for it when the designation has already blocked the owner's allowance.

The remedy is to delay such a designation until a source of the opposite request is available to supply an alternate in the comparison. Make that alternate permanent immediately. The step is free, so its target payment can buy $bT$ if the two requests eventually occur. If a source never becomes available it never drops its base. The corresponding request may then be unnecessary.

## 2. Classify the idle owners that may change

Run the [paired procedure](paired.md), with the local tests and exchanges from [the witness argument](witnesses.md#2-the-exchanges-and-common-leg-payment). Define a *joint candidate* to be a native owner $acT$ for which the two sets of possible clean requests in test 3 admit witnesses on different labels. For each such pair on different labels the tests and packing exchanges force a common incoming head $b$, the leg $bT$ free and the owner completely inactive for ordinary contacts. This assertion need not apply to potential requests witnessed on the same label. Indeed two different incoming heads would permit [exchange 4](../heads/REVIEW.md#2-rank-exchanges) using the alternative witnesses in test 3. Candidates can be recognized before the algorithm starts. For the new designation rule only exposed candidates matter.

A request is **issued** only via an assigned clean witness. The source is the corresponding native owner. A source may have several such witnesses but is counted only once. At a candidate the following statements hold at every stage.

1. If there are issued requests on both legs, then all of them have the same incoming head $b$ with $bT$ free. Thus the only two requesting bases are $ab$ and $cb$. Every later request also has this form. The reason is that issued witnesses at opposite heads always use different assigned labels.
2. If requests have been issued at just one leg but from two or more different sources, there can never be an issued request on the other leg. The same is true if one of the issued requests uses an incoming leg that is packed. These are direct consequences of item 1 and persistence of issued requests.
3. For an issued request with free incoming leg $bT$, only its own alternate can depend on that request at this tip. A second alternate relying on a partner's clean request instead of having its own would require the native owner $bhT$ for some $h$. This cannot happen at a free $bT$. Thus the request may be ignored for spoke coverage when its source is guaranteed to keep its base.

Call a candidate *fixed* as soon as item 2 applies. Its ordinary one-sided payment and designation rules are valid from then on. A candidate not yet fixed is *flexible*. There is at most one issued source per leg at a flexible owner and every such source has a free incoming leg. A flexible owner with both requests stays flexible. All noncandidates retain the old rules. At unexposed candidates use the original payment rules, including the common-leg payment when appropriate.

## 3. Time the designations

A source is available when it belongs to one of the three categories in [the paired procedure](paired.md#3-extra-available-sources), its row is live and it has not supplied a permanent step. In particular this includes current sponsors while they are unlisted. As in that proof we do not exclude marks at this stage. Refresh the row lists, assignments, requests and sponsorships before making a designation or taking a provisional matching. If an ordinary assignment becomes possible from a new blocking, process it before the next designation.

At a hard contact on an undesignated matching label apply the original eligibility test separately at every leg outside flexible candidates. At a leg $aT$ of a flexible candidate $acT$ use the following replacement test.

* Require an issued request on $cT$ whose source is available now. Ignore any request on $aT$ for this eligibility test.

If the full contact is eligible, designate it. At each flexible candidate endpoint immediately make a permanent step from the indicated available source $cbR$ to $acT$, using $cbT$. Do this before testing a new matching label or computing the provisional graph. The target's original remaining leg is $cT$. The step is free because $bT$ is free. Count it in both $p$ and $g$. Record that this target has a reserved payment in the spoke cover.

**Lemma 2.** All these immediate steps are compatible with the permanent construction, including when both ends of the designated contact are flexible.

*Proof.* The new targets are at previously undesignated tips. Each is idle and hence unsupported. Each has no ordinary contact, so removing the new list entry cannot lose an ordinary edge. The step has an issued source with an active witness at the correct head. None of its incoming edges is packed. The only other leg it uses is the target's own remaining leg. The sources of earlier permanent steps were unavailable, and all other permanent-source conditions are unchanged.

It remains to prove that when two steps are required their sources differ. Write the matching contact as $aTY$ with flexible owners $acT,adY$. Here $c\ne d$ by base uniqueness. The two requested sources have bases $cb$ and $de$, where $b,e$ are their respective incoming heads. Equality would force $d=b$ and $e=c$. The two requests would then be on the same native base $cd$, one from its active leg at $c$ and the other from its active leg at $d$. The source is exposed and the one-leg assumption excludes this. Thus both steps can be taken simultaneously. $\square$

Every old assignment persists. In particular, the one exception to the rule against requesting a designated leg is now confined to a flexible candidate with a reserved payment. Such a target is already used in a free step and cannot enter a later provisional graph. Its reserved opposite request never disappears. Each existing source retains its category, possibly changing from sponsored to listed as in the earlier proof. Once it supplies an immediate permanent step it is no longer available.

Continue designations until no eligible hard contact remains, then perform the ordinary provisional matching and promotions. Repeat through closure as usual. The additional source and sponsorship checks use finite sets and never remove a designation, assigned witness or permanent step. A matching round that does not terminate promotes at least one new target. Thus the construction terminates.

## 4. Payments after termination

For a target at which an immediate step was taken at $cT$, first determine the final issued requests.

* If the designated leg $aT$ has never received a request, spend its one permanent-target payment on $cT$ as usual, even if later requests made the owner fixed.
* Otherwise both legs receive requests. By Section 2 the same free $bT$ covers all of them. Buy $bT$ instead of $cT$. No contact uses the lost $cT$ payment, since the owner has no ordinary contact and the matching label was designated.

For the remaining **unblocked** exposed flexible candidates, consider requests only from sources available in the final provisional graph, before any vertex-cover payments, cancellations or switches. If both legs have such requests pay the common $bT$. If only one does pay that leg. If neither does, leave this owner's allowance available for its matching label. Every ignored request here is harmless by Section 2, since only available sources can drop their bases. In particular a source that supplied a permanent step keeps its base.

**Lemma 3.** Every contact on a still-undesignated matching label can be covered within the unblocked allowances in the spoke cover.

*Proof.* Buy all unblocked active legs and the original unblocked request payments outside the exceptional cases just described. Any missed matching contact must be hard. Each ordinary endpoint either meets its original eligibility condition or has the unused allowance of an idle owner with no request. At an unblocked flexible endpoint $aT$ with a missed contact, if there is a request from an available source on $cT$ the replacement eligibility condition holds. Otherwise a request at $aT$ from an available source would have paid $aT$ itself. Thus neither leg has such a request, and the allowance is unused. If every endpoint met its eligibility condition this label would not have remained undesignated. Buy the label from any available idle allowance there. Different matching labels have disjoint tips. $\square$

The base payments require no requests. Every remaining undesignated label with a hard contact still has an idle owner. A hard contact without an idle endpoint cannot receive a request on either leg, by the opposite-active-leg exclusion or by freeness. It would remain eligible. The omitted displacement allowances occur only at designated tips. No flexible candidate is permanently displaced because a permanent displacement needs an ordinary contact. A provisional displacement never needs the omitted allowance in the base cover.

## 5. Count

The earlier coverage of alternates is unchanged away from flexible owners and the immediate targets. At those owners the preceding purchases cover every needed request. In particular the reserve at an immediate target survives every row switch. No other row needs a removed ordinary payment at a flexible owner since there is no ordinary contact there. The unexposed cancellation and mark bounds are unchanged.

All immediate steps counted in $p$ and $g$ have distinct source bases and distinct targets, so the count $\sum_i A_i=\sum_i (N_i+s_i)-g$ of [the paired proof](paired.md#4-the-count-and-the-rows-that-need-one-more-saving) still holds. They consume no additional allowances. Each uses its reserved target payment and adds one triangle in the comparison. The same packing and cover estimates now give

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

This proves Theorem 1. $\square$
