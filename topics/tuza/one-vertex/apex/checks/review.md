# Independent review of the common head set theorem

**Verdict, 26 December 2026.** I find the proposed Theorem 7 valid under its stated hypotheses. This is an independent agent-assisted mathematical review of a partial result on [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343). There is no Lean or Rocq verification. The review concerns correctness and scope, with two editorial recommendations below. It makes no claim of priority.

I read all ten sections of `all-tips.md` and the local proof in `theorem.md`. The SHA-256 digests of the reviewed versions are respectively `687914913e6a1e40b1a63995170ceac9ab572aeb445971e940aba4e72e12d140` and `d0f959f86b275cf9833513bced24c9a3b538b0ea0845fd8c9389a25c8be1bc59`.

## Exact claim and first reductions

For a finite simple graph, a packing is a family of triangles with disjoint **edge** sets. A cover is a set of edges meeting every triangle. Their maximum and minimum cardinalities are $\nu$ and $\tau$, respectively. Fix a maximum packing with a vertex set $U$. Each packed triangle must either lie in $U$ and have a page on all three edges, or meet $U$ exactly in its base and have pages on the base alone. A page has precisely one packed edge. The conclusion is $\tau\le 2\nu$. The proof needs maximum size, since a gain can require removing multiple members. No single vertex needs to serve as the tip throughout the graph.

Distinct tips for two different sides of an internal member would allow both pages in place of the member. Each page uses one packed edge and its unused edges to the tip. Neither tip can be a vertex of the member. Thus all the internal pages have one unique tip. One internal edge and the unused spoke opposite it meet all of them and the member itself. Each external base meets its member and all its pages. With $p$ internal and $q$ external members this leaves $q$ further purchases per cover.

I checked the split by the number of heads in the triangle. Zero heads gives three unused edges, impossible by maximality. One head requires two packed legs by the ban on leg pages. On three heads, two or three distinct internal owners permit the displayed gain. In the two-edge case the tip of either owner cannot be the other endpoint of the unpaid connector, since its spoke at the shared head would be packed. On two heads, a unique packed leg and an internal connector similarly permit a gain. Thus all remaining triangles are of the stated E, P and D kinds.

On distinct external bases at a fixed exterior vertex, a collision between pages requires each tip to be an endpoint of the other's base. In D, a page using the connector already supplies an arrow. Otherwise the collision requires the reciprocal pair with both fringes in this contact. In P the connector is packed, so the only possible collision of these pages is again the exceptional case. The two alternative internal pages force both external tips to equal the internal tip. In E the shared head excludes either other base endpoint as a tip, and unequal tips would give a gain. These arguments use a fixed chosen tip per external member, even if other pages are available.

## Local obstructions and accounting

In Lemma 9, if the fourth edge is internal, the extra page uses a packed edge of that internal member and two unused edges avoiding both central heads. It cannot reuse the exterior connector. I allowed its third head and tip to coincide with auxiliary vertices whenever the packed and unused edges permit this. No collision survives. The exceptional pair can therefore spend both payments on a single side.

In Lemma 10 the only possible collision is with the target page. A collision lists the possible tips of that target. If such a tip has a packed leg at the same exterior vertex, its owner is active and points back. For the extra E head there is an E contact across the same connector. For the extra P head the internal edge to the starting head supplies the P contact. This latter contact cannot be exceptional because Lemma 9 precludes an exceptional pair containing the active starting owner. This also excludes active arrows into an exceptional pair and active arrows aimed at a reciprocal fringe.

The sink groups in §5 are disjoint by outdegree at most one. In the mixed-origin exchange a page from either auxiliary list cannot share an unused edge with a page from the other list. The two tips differ, and at least one list omits the other's tip from all its page heads. The only collision left is the common exterior connector. With several origins the sink pays this connector. With a single incoming origin the sink can reimburse its one targeted-leg purchase. If only the sink has remaining demands it keeps its own payment. With no origin no further payment is needed. These statements hold even when a contact has already been met elsewhere.

For Lemma 12 I checked the case in which the other endpoint of the E partner equals the extra internal head in a P contact. That case uses the separate row with $z=h$. The exclusion of a packed $zR$ follows from Lemma 10's collision list, since neither the owner of $zR$ nor its E partner can contain the required head $a$. A second E partner with the same head $z$ on the opposite side would either pack an unused edge or give the unused triangle $acz$. An outside active source aimed at a center must involve the other center in its auxiliary members. A P contact would produce a forbidden P on the pair. The E alternative forces the same connector as every fringe contact. One outside payment therefore suffices in this case.

For the last case of §7, an omitted central contact forces the corresponding leg at the other end of the exterior connector to be targeted by an outside active source. The source cannot be reciprocal there, since the opposite tip is neither of its base endpoints. The receiving leg is bought unconditionally, at a sink or at a pair receiving an outside active arrow. The same observation excludes a reciprocal owner of any requested leg. A residual request can only point to a member with a full payment remaining, because all ordinary contacts at the other nonpair members were already met.

## Transfer of the earlier proof and final cost

The original global unused-vertex hypothesis need not hold. I checked the local inputs to the earlier Lemmas 3–5. Join all owners of each ordinary contact, including its internal owner for P. Every connected group then has a common tip by Lemma 8. This tip lies outside every participating member and has an unused edge to each participating head. The only further edges needed by the local tests are unused exterior connectors. Thus a replacement remains disjoint from all packed members outside the test, even if the tip belongs to some such member. This is the essential distinction between applying the local lemmas and assuming the global hypothesis.

For Lemma 14 the two E case forces the extra internal triangle and one of two P partners at the mate. In the mixed case an E at the mate would force the excluded $zR$. The P alternative gives exactly the third row. All three gains check. Therefore a flagged leg whose mate has any ordinary contact has only the requesting contact. That contact determines the omitted fringe and the cover in which payment is needed. Duplicate requests in opposite covers cannot occur at a surviving flag.

In each pruning step the discarded zero-degree leg has no flag, so one purchase at the other leg in each cover suffices. Every leg remaining has a full ordinary contact, even when its only obligation is a flag. The cycle argument uses this full-graph property of mates, never the stronger condition of positive residual degree for a mate. Any additional P used there touches an active owner and therefore cannot be exceptional by Lemma 9. Inferred E contacts are ordinary automatically. Hence the shared tip extends through the exchanges. A pure P cycle would require all three edges of one internal member to remain unpaid. Two consecutive E are excluded by the earlier Lemma 5. Following E with two P produces the extra full P at a mixed leg, excluded by Lemma 4. The remaining cycles are even.

Isolated flags can be assigned individually. Taking complementary sides of the bipartition in the two covers pays for every remaining contact in both. If $r$ full-budget members survive pruning, this costs $2r$ in total. Previous purchases cost at most $2(2p+q)+2(q-r)$. The two covers together therefore cost at most $4(p+q)$, so at least one costs at most $2\nu$.

## Independent checks

I ran both supplied checks under Python 3.13.5 with assertions enabled. They reported 278 profiles, 16 survivors and three further exchanges in `check.py`, and 28 templates in `all_tips_check.py`.

I also wrote two separate checks using only the Python standard library. From this review folder run

```sh
python3 -B alias.py
python3 -B apex.py
```

[The identification check](alias.py) treats every named head or exterior vertex as eligible to coincide with earlier vertices of its type. Free tips may coincide with either type or one another. A new value represents every fresh name up to relabeling. Each instance enforces the specified packed and unused edges, tip choices and case distinctions. For each gain the check reconstructs every edge of the replacement, tests disjointness and compares its size with the number of distinct removed triangles. [The output](alias.txt) counts 664 tests across the chosen rows, including 610 in Lemma 11. These counts include locally consistent hypotheses that may be globally impossible. The same graph may account for multiple row instances.

| Lemma | 8 | 9 | 10 | 11 | 12 | 14 |
|---|---:|---:|---:|---:|---:|---:|
| Instances | 20 | 21 | 3 | 610 | 7 | 3 |

[The shared-tip check](apex.py) generates the three-contact templates with initially separate roles, partitions them by admissible vertex equalities, then reconstructs the local graph. It branches on an edge, trying every incident triangle or leaving the edge unused. This independently tests for a gain of one. All survivors satisfy the required alternatives. [The output](apex.txt) reproduces the following counts.

| Pattern | EEE | EEP | EPE | EPP | PPE | PPP |
|---|---:|---:|---:|---:|---:|---:|
| Profiles | 7 | 13 | 16 | 42 | 34 | 166 |
| Survivors | 0 | 2 | 3 | 1 | 2 | 8 |

These local computations supplement the arguments above. The unbounded reduction and global cover construction were reviewed on paper.

## Editorial recommendations

1. In §4 say explicitly that each **inactive source outside reciprocal pairs** buys its targeted leg, if any. Reserve each reciprocal pair's two payments for §§6–7. This makes the accounting unambiguous when a pair member itself is inactive.
2. In §9 refer to §6 for the purchase covering exceptional triangles. Section 3 proves their isolation from ordinary contacts.

## Integration note from the coordinator

Both recommendations are incorporated in [Theorem 7](../all-tips.md). The hashes above identify the pre-edit review packet. The [shared-apex source](../theorem.md) on the research branch has Markdown changes and an explicit explanation that the two members at the other heads of an internal triangle differ. Its local alternatives and exchanges agree with the reviewed version.
