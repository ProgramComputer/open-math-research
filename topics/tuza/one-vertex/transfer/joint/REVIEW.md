# Independent review of one terminal for two requested legs

**Scope of this record.** The following independent agent-assisted review is reproduced with local links and commands for this package. The editors removed references to other draft arguments and omitted tests for a separate, unreviewed proposal. The verdict and mathematical assessment are unchanged. [Packaging notes and final file digests](#packaging-notes) follow the review.

Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. I did not develop the [common-terminal proof](joint.md) or its test programs.

**Verdict.** The proposed common-terminal theorem passes for its stated assumptions. They give a sufficient condition for the [stronger transfer question in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17). The unrestricted transfer and Tuza's conjecture remain open. There is no Lean or Rocq proof. This verdict covers the common-terminal proof only.

I checked the cited question at commit `c00eec628dfc4a61e1da1c8dee3baffce73221ba` and the [independent-head argument](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/cut/global-cut.md) at `e32324954f4ad8a4d155adacbd01f5a76eaf7108`. The original review inputs have the following SHA-256 digests.

~~~text
af6320c5a50a2910d30fdca733838873797655b365d3519e39cec833777681dc  joint.md
48ca1dc04921b42236f40bf7b898afdcc1c4a1c58358fd27be1ad9cfa4fcc635  joint.py
fe692a113bacf1c4870b589e1cc4c5f477c175641ed8dbf8256357c625fbfde9  review.py
7c1f8e24ac4228ef7faa465c1d0a22ef59f32c78da55aba4e7f7b61b4b54a4f3  joint.txt
~~~

## Scope and exchanges

The rank condition with the new vertex forces every head edge in every maximum packing of the graph without the matching. Otherwise a new spoke triangle can use that edge. The paper also requires a chosen maximum packing with exactly two heads in each member, and the three local tests after a partition, designations and assignments are chosen. These are additional conditions. The argument needs no rank comparison between the graph with the new vertex and the graph obtained by restoring the matching there.

An exterior triangle is disjoint from every chosen owner. A contact with two free legs is disjoint as well. Both would increase the rank in the original graph. At an ordinary contact with just one packed leg, replacing the affected owner by its spoke triangle frees that leg without using either of the other two contact edges. This gives the required contradiction in the graph without the matching.

The two exchanges remain valid after restricting attention to pure contacts.

1. The first exchange with a free witness fails only when the shifted auxiliary owner's other head equals the partner column. The witness then also forbids the partner base. Reversing the comparison is valid at that same free leg. If two distinct pairs charged one column edge, both would use its unique owner's tip. Equal labels force opposite assignments at the columns and hence an ordinary contact at a column. With unequal labels the two contact triangles are disjoint even when the labels share a tip. The four spokes use two rows and two columns. Neither contact uses a free witness leg. The two shifts at the common tip use distinct row and column legs. This verifies the simultaneous exchange of five owners for six triangles.
2. The partner of a good base is good, since the first exchange would otherwise forbid both. Therefore neither good column reaches the free witness tip. This rules out the second auxiliary owner's far head coinciding with either good column. The first auxiliary owner's far head cannot be the forbidden column because that leg is already packed at the target tip. If the two far heads agree, the replacement using the second auxiliary base with the two released legs at the target tip is valid. Its legs are distinct from the incoming alternate's two legs. The remaining spoke uses neither endpoint of the partner spoke unless the first far head is the partner column. This last obstruction gives precisely the claimed column-to-column owner.

These comparisons establish necessary properties individually. Their auxiliary triangles do not have to be inserted together later. Only the exceptional head triangles and their reserved contacts enter the final packing.

## Cut and simultaneous packing

A direct label arc with an unpaid label forces its destination into the cut. An active joint owner receives its extra purchase because a reached live vertex points to its sink. An inactive one retains its base. In the latter case the one spare purchase must meet all assigned contacts and all requested dormant legs when the sink is cut. The intersection condition is exactly what the proof uses. A mixed base omitted from the purchases must be reached, including the case where it is good, because cutting a good source buys its base. The chosen row spoke is paid in every omitted-base case. Following requests on that same row requires no induction on a possibly cyclic network. Each request already has a paid successor, a reached successor or a cut successor with the specified payment. The retained bases in test 1 meet the head triangles.

A row witness uses only good packed legs and possibly one free leg. A private witness uses column legs. The designated labels form a matching, so at each exposed tip at most one column leg is lost. A path terminating at a common sink takes the corresponding native triangle exactly once. Every later path through either live vertex discards its prefix through its last such vertex. Consequently it never uses that joint base or either native leg. This argument is simultaneous even when two paths traverse opposite live legs of an owner and a third reaches its terminal.

The unexposed mixed owners taken directly are safe since a selected row witness has no non-good packed leg. An exceptional label path with exposed endpoint has both tips exposed by the tie rule. Its head triangle uses two mixed sinks and one exclusive column base. If the other sink is used, its path is discharged with the reserved contact. No row arc can use its label again or touch either exceptional leg. Assigned joint contacts are absent from the packing. All remaining paths avoid the mixed bases used by those head triangles.

Every remaining path retains at least one mixed arc. If the retained segment starts immediately after a live vertex, test 2 excludes an exposed forbidden successor and supplies a spare column for a one-arc segment. Without a live vertex the second exchange supplies it. At each later position the row leg belongs to that unique mixed vertex. It cannot meet an earlier choice. Both candidate bases belong to the path itself, and different paths have disjoint vertex sets. At an exposed tip the native columns are distinct. A column with a column-to-column owner is outside their entire list. The paper's half-weight count thus verifies Hall's inequality for every subfamily. Giving each path one matched column yields genuinely disjoint triangles, without using any of the discarded prefixes.

One editorial clarification would help. For the sentence about a mixed sink at an unexposed tip, “the column leg is free for this comparison” means that no previous choice used it. It belongs to the native packing, so it is not a free leg under the earlier definition.

## Reproduction

Use Python 3.10 or later with assertions enabled. I ran Python 3.13.5. From this directory run

~~~sh
python3 -B joint.py | diff -u joint.txt -
python3 -B check.py | diff -u check.txt -
~~~

Expect empty differences. The original checker passed. The [independent checker](check.py) builds all triangles from the edge lists and bounds each of the three packing ranks by searching for cliques in the graph of edge-disjoint triangle pairs, using greedy coloring as an upper bound. The owners witness the matching lower bounds. It reconstructs the network, enumerates every disjoint path family, checks Hall's inequalities for all subfamilies of residual demands and verifies disjointness of the actual selected triangles. Every minimum cut chooses one vertex on each path of any fixed largest disjoint family. The checker enumerates that product, retains the sets meeting all paths and verifies the resulting covers against every triangle.

For the seven original cases the independent counts in [check.txt](check.txt) agree with the supplied values. All 372 path families and 145 minimum cuts pass. The additional exceptional-pair example exercises both exchanges, with 72 path families and eight minimum cuts. The counts concern these finite inputs only.

## Packaging notes

These notes record the separate agent-assisted preparation and checks on 29 December 2026 UTC. The independent verdict above applies to the common-terminal argument under the three tests. It does not certify a general transfer, formal verification, or the [later comparison example](comparison.md).

* The proof now specifies that the packed column leg at an unexposed tip was unused by all earlier choices. This resolves the reviewer's wording concern. Other edits clarify the definitions, the two exchanges, the single sink per joint owner, the capacity-one formulation of the directed cut and the count in Hall's theorem. The hypotheses and conclusion are unchanged.
* A second reading checked that every contact ignored at a designated matching label is covered by that label, that a request at a dormant leg forces its own payment when its sink is cut and its owner is inactive, and that the suffix after the last live leg cannot consist of an exposed forbidden endpoint alone. No additional hypothesis was needed.
* The original programs passed before extraction. The extracted [producer module](review.py) retains the common-terminal case with the original tie choice. The column test now checks the head directly. Every contact has a packed leg, so in this case a contact avoids all packed row legs exactly when it is at a column. This gives the same designation. The module computes ranks by branching on an edge, searches for disjoint triangle choices for each path family, and recursively enumerates minimum sets meeting all paths. The [driver](joint.py) has an updated description. Its output is byte-for-byte unchanged.
* The extracted [independent checker](check.py) omits the other proposal, its examples and its extra output column. It explicitly asserts both safeguards in test 2 and requires at least two mixed vertices in each remaining suffix. Counts agree with the original report on all eight retained cases. Both extracted programs also passed the new [worked example](comparison.py). These reruns used Python 3.13.5 with the [commands in the README](README.md#reproduction).

The original review and its accompanying files had the following SHA-256 digests before extraction.

~~~text
94279c7da2819e622816ba66907367c9f641b8edf78b43bef2f5795b57908ac3  REVIEW.md
b650ed31084ee97a0b5fb34b7fdb3386a22b7a5fbbc07cc7d5613c138285f2f1  check.py
86cfcdd35bb9ef399b5a6ccc2387df0faa4e25d04121c3fe73c47a6bd86d4952  check.txt
~~~

The packaged files, excluding this self-referential record, have the following SHA-256 digests.

~~~text
1d64415cb02a160199ee76f1976b5cb80b3823ccc586e58920303788f0ab6f1f  README.md
31ca6bb90a2994516cb45c0a529aab98ba697ea6df16fee93bb54e9b9ba82037  check.py
7f124a46863874a4e0c16213b1a79de26803c1b9b6413a489b1623898c212e8a  check.txt
1ce56e5e48b2916fe635496b5cfbb32a83f3d5442082ab844511cde6c50a6ecb  comparison.md
5ca951a3046cae8c45a029250be678f94095528b5128e653d7e0db72325921a4  comparison.py
49ea9ac09a0de9646ec8006f72f6ce4485e490ed40dedc1034b22592a72602cc  comparison.txt
d526bc6e9de8f7a48b58bc8bd424f92decfe187caa7195582d6ec310926f6a0f  joint.md
6a2bb77d5ec5e6110720070c96893a6e96a70a17338bb69b360c1a19a4ab2ca7  joint.py
7c1f8e24ac4228ef7faa465c1d0a22ef59f32c78da55aba4e7f7b61b4b54a4f3  joint.txt
e46da617e3742a0d613c5a6b62202efcbff999e732f71145b16b30cc3c8d99b8  review.py
~~~
