# Review of the type-one argument for isolated reciprocal pairs

Independent agent-assisted mathematical review, 24 December 2026, Tuza #343. I checked the version of `isolated.md` with SHA-256 `027e66c1b806b283e9cc0fd7c66941b7f8d5a2143c9fa9e22cc7e9f22fa181b7` against the [TUZA-18 type-one question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md).

**Verdict.** The proposed partial theorem passes. I found no invalid exchange or missing case. No Lean or Rocq verification is claimed.

For a maximum edge-disjoint triangle packing $P$ with pages on exactly one edge per member, assume a simultaneous choice of pages with leg hinges and no outside arrow into any reciprocal pair. The construction buys every base and at most $|P|$ distinct legs. This proves the required residual cover bound for these packings. The proof needs maximum cardinality when it replaces several triangles at once. It leaves the unrestricted type-one question and Tuza's conjecture open.

This is a strict extension of the permitted choices. In $K_5$ take two triangles meeting in one vertex. They give a maximum packing because three edge-disjoint triangles would leave exactly one edge, contradicting even degrees in the complement of their union. Only the two bases opposite the shared vertex have pages. Every choice is reciprocal. At the other extreme, two triangles sharing an edge with no further edges give a one-member maximum packing whose page has no leg hinge.

## Review of the argument

1. **Payments and contacts.** The arrows have outdegree one, so reciprocal pairs are disjoint. Buying the two hinges covers three of the four possible triangles using one leg from each member. The fourth needs the edge $tw$, which in this branch is absent or already covered. Buying both legs of one owner in the other branch covers all four. For two owners meeting at one vertex, the red tip edges exclude any shared page edge except at equal tips on a common base endpoint or at mutually exchanged tips for a common apex. Replacing the owners by their pages and the uncovered triangle would increase the packing size unless two legs point to a common head with equal tips. For clarity, in the sentence about a page using a red edge of the escaping triangle, restrict “an owner” to “an owner supplying a leg of this triangle.” Its apex cannot be on that red edge because the page omits the apex. The other leg is then exactly its hinge. The argument only uses this restricted statement.

2. **First switch.** The three fixed triangles use removed blue edges and the red edges $xz,xt,xd$, with $vs$ added when red. The page of $F$ omits $x$. If $B$ has apex $v$, its page omits $v$ and cannot conflict with the page of $F$ by the contact rule and the arrow from $A$. If $B$ has apex $x$, its page omits $x$, forcing either tip $s$ or the stated common tip at $v$ with $F$. With both first forms, distinct tips would allow the exchange inserting $vsx$ because the two pages omit $v$ and $s$ respectively and neither can interfere with the page of $F$. The second forms together force incompatible orientations or a forbidden reciprocal pair.

3. **Second switch.** The possible conflicts with $tap$ at $xt$ and $qt$ would make $H,E$ reciprocal with $C$ outside. For $H=t:sa[p]$ and a red connector, the page $sap$ can conflict only when $p=v$. In that case $atv$ uses two unused legs and the red edge $av$. With $H$ still of apex $t$ and $F$ of apex $s$, only one of the bases of $H,F$ contains $s$. For the same $H$ and $F$ of apex $v$, agreement of first-form tips gives $B=v:xw[t]$. The six-triangle exchange leaves $F$ intact. Its red edges outside $sap$ are $tw,xt,qt,xd,xz$. Here $w\ne q$ since $B,E$ already share $x$, and $sap$ avoids both $x,t$. Each used blue edge is available once.

4. **Fourth edge.** I checked both orders of $b,c$. The pages of $J,F$ avoid the fixed insertions by the stated exclusions, including the outside-arrow restriction on $vy$ for apex $v$. Any mutual clash uses $ap$ because $c$ is absent from the page of $F$. When $F$ has apex $s$, a red $cy$ would create a page on $vc$, so $a=y,p=k$. The exchange uses $vy$ and the page $cky$ while leaving $F$ packed. With apex $v$ and $ap=ky$, either assignment of $a,p$ supplies $kc$ as a base or red edge. The remaining case $ap=sy$ requires $a=s$, since either possible red $cs$ would put a page on a leg. The resulting exchange uses $bs$ from $J$ and $sz$ from $C$, and leaves $F$ packed. All three exchanges gain one triangle.

5. **Mixed case.** The common-head argument applies to $xvs$ independently of payment. The outside arrow from $A$ rules out reciprocation between $B$ and $J$. Thus $J$ has tip $d$ and $H$ reciprocates $F$. The fourth-edge result applies with $F$ first when $p=v$. When $p=k$, the six deleted owners are distinct. In particular $H$ cannot be $C$ because their reciprocal partners differ, and $J$ contains $x$ while $A,C$ omit it. The final seven triangles use the distinct red edges listed in the proof. Their blue edges, grouped by deleted owner, are $zt,vz$ from $A$, $sd,sz$ from $C$, $sq,sx$ from $E$, $sk,vk,vs$ from $F$, $sb,sy$ from $H$, and $xa,xy$ from $J$. No edge of $B$ is used.

## Independent checks and limits

I independently enumerated possible identifications of the auxiliary letters with the six distinct initial vertices and with one another. I checked edge colors, ownership, known arrows, and exclusions of red triangles and pages on legs before testing the insertions. My counts agreed with the supplied checks.

| Exchange | Groups | Cases |
|---|---:|---:|
| First switch at one end | 6 | 8 |
| Two first forms with distinct tips | 3 | 55 |
| Second switch and replacements | 7 | 10 |
| Fourth edge with no page collision | 9 | 34 |
| Fourth edge with a page collision | 8 | 8 |
| Final mixed exchange | 1 | 2 |
| Total | 34 | 117 |

I also ran `python3 -B verify_switches.py` and `python3 -B outside.py` from the proof directory. Both outputs matched their logs. These local checks test the listed insertions. The case analysis above is needed to justify that they suffice.

For the outside-arrow example I reconstructed the graph from the four owners and pages. It has 18 edges, 16 triangles and precisely the four indicated pages. Independently counting packings by their sets of used edges gave $1,16,70,100,38,0$ at sizes zero through five. The bases and the two distinct hinges miss exactly $svz$. Adding $vz$ gives a seven-edge cover within the budget of eight. Thus this example disproves the unchanged payment rule with outside arrows and leaves the residual-cover inequality intact.
