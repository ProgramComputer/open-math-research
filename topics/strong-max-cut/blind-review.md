# Blind mathematical review of the three-color counterexample

**Verdict on 2026-12-29.** Pass. The proposed proof gives a finite connected simple unweighted graph whose Max-3-Cut game has no strong equilibrium. This settles the universal existence question negatively. I found no mathematical gap. I checked exclusion of every coloring by argument and independently reconstructed the graph and verified the finite calculations. The argument suffices without computational assumptions.

This was an agent-assisted blind review. I had no part in developing or previously reviewing the proposed argument. I used the anonymous question, proof and Python checker, and the two primary sources linked in the question. I did not receive authorship, prior assessments, or a confidence estimate for the proposed proof. I did not assess priority. The packet made no Lean or Rocq claim and contained no proof assistant files.

## Source and scope

Carosi, Fioravanti, Gualà and Monaco, *Coalition Resilient Outcomes in Max k-Cut Games*, arXiv:1810.09278v1, give the [game and equilibrium definitions in §2, p. 5](https://arxiv.org/pdf/1810.09278v1#page=5) and [the general existence question in §7, p. 12](https://arxiv.org/pdf/1810.09278v1#page=12). Specialize all edge weights to one and the coalition size bound to the number of players.

Gogoi, *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-k-Cut Games*, arXiv:2610.04948v1, gives [the simple graph formulation in §1, pp. 2–3](https://arxiv.org/pdf/2610.04948v1#page=2) and [the two remaining questions in §4, p. 15](https://arxiv.org/pdf/2610.04948v1#page=15). Gogoi's Theorem 2 exhibits an unstable optimum. The present argument excludes even suboptimal strong equilibria on one graph. Consequently both the existence question and its variant requiring an optimal strong equilibrium have negative answers in general. The counterexample treats three colors. No conclusion for each fixed larger number of colors follows from this proof.

Each player may choose any common color and earns one per incident edge to a differently colored neighbor. Therefore replacing utility by degree minus the number of same-colored neighbors is exact. Profitable coalitions require strict gains for all members and leave all outsiders' strategies fixed. Gogoi also requires each member to change color. This is equivalent to the packet's convention since one can discard all unchanged members without changing either profile. At least one mover remains whenever a player gains strictly. In fact all coalitions used here consist entirely of movers. No minimality, locality or improvement in aggregate welfare is required.

## Reconstruction and proof audit

I used a symmetric adjacency predicate on pairs of numbered players. All parts are independent, the anchor subgraph is complete tripartite, and each core vertex is adjacent to the first vertex of the third anchor part. This proves simplicity and connectivity. The following rows give the neighbor counts of a single vertex. Columns for the other two anchor groups vanish.

| Part | A | B | C | D | E | Z | Core degree |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 0 | 6 | 20 | 4 | 5 | 50 | 35 |
| B | 20 | 0 | 20 | 2 | 5 | 19 | 47 |
| C | 20 | 6 | 0 | 0 | 1 | 50 | 27 |
| D | 20 | 3 | 0 | 0 | 5 | 1 | 28 |
| E | 20 | 6 | 4 | 4 | 0 | 50 | 34 |

The two incomplete joins have degrees one and four on the C and E sides, and two and three on the B and D sides. The core has 902 edges by summing core degrees with multiplicity and halving. There are 2,368 edges to Z and 480,000 between anchor parts, hence 483,270 edges on 1,255 vertices.

**Forcing the anchors.** In any strong equilibrium all unilateral strict gains are forbidden. Call a color committed in a part when some player using it there has at most as many same-colored anchor neighbors as the maximum possible number of core neighbors for that part. The thresholds are zero for X and Y and 55 for Z. A committed color in X or Y occurs nowhere in the other two anchor parts. This excludes a shared committed color between any two parts, since at least one would be X or Y. If X has two committed colors, Y and Z both use only the third. Each Y vertex then pays 400 and could pay at most 200. The same holds with X and Y reversed. If Z has two committed colors, each occurs at most 55 times across X and Y combined. Hence at least 290 vertices of each of X and Y use the third. Such a vertex of X sees at least 290 neighbors of its color. One of the other colors occurs at most 255 times among its neighbors, since those colors together occur at most 110 times in Y and 400 times in Z. This again contradicts unilateral stability.

The committed colors therefore form a partial injection from the three parts into the three colors. Complete it to a bijection. Assigning the corresponding color to each part changes only uncommitted players. Changed X or Y players go from positive cost to zero. Changed Z players lose more than 55 anchor conflicts while paying at most 55 core conflicts in total. If any player changes, the movers themselves form a profitable coalition. Thus the anchors must already have the required uniform distinct colors. This argument allows every anchor to strategize freely.

**Forcing A and C.** Taking blue to be Z's color, a blue player of A, C or E pays at least 50, versus at most 35, 27 or 34 respectively for either other choice. Once these parts avoid blue, a monochromatic A or C forces the opposite color on the other part. Matching the monochromatic part would cost at least 20, and switching costs at most 7 for C or 15 for A.

For the remaining case, choose red to occur at least ten times in A. Write $r(p)$ and $g(p)$ for the initial red and green neighbor counts. If both parts are split, all players of A have $r(p)=g(p)$ because their neighborhoods coincide and each color is a best reply for someone in A. For a red player $w$ of C, unilateral stability gives $r(w)-g(w)\le 0$. For a green player $v$ of C, the common A, B and Z neighbors contribute the same difference as for $w$. Replacing the one E neighbor can increase the difference by at most two, so $r(v)-g(v)\le 2$. Move three red players of A to green and $v$ to red. Each chosen A player pays $g(p)-1=r(p)-1$ because the A players are mutually nonadjacent and all see $v$. The new cost at $v$ is $r(v)-3\le g(v)-1$. These four strict gains exclude every split case.

**Forcing E, D and B, then deviating.** Relabel the distinct A and C colors red and green, respectively. Green costs E at most 14 and red at least 20. Once E is green, blue costs D at most four, red at least 20 and green at least five. Once D is blue, B sees exactly 20 red, 25 green and 21 blue neighbors. Each successive choice is forced without assuming any later choice.

Keep E and all anchors fixed. Moving A to green, B to blue, C to red and D to red changes costs per player from 6 to 5, 20 to 19, 1 to 0, and 1 to 0 respectively. In particular C and D share no edges. The 50 movers all strictly gain. As a separate check, the number of monochromatic edges increases from 144 to 214. The 120 old A–B conflicts counted once per edge used to hurt both endpoints, while the new A–E and B–Z conflicts are borne in part by outsiders. The fall in total welfare is compatible with the equilibrium definition. Every possible strong equilibrium has now led to a contradiction.

## Independent reproduction

Use Python 3.10 or later with assertions enabled. I ran Python 3.13.5 with the standard library. From the directory containing the independent checker, run

```sh
python3 -B reconstruct.py
```

The independent checker builds every ordered adjacency from the graph description, checks connectivity and neighbor counts, checks anchor inequalities for 80,601 color count triples, and verifies both gains in the split argument for 1,455 local configurations. These allow arbitrary B and D color counts and relax the placement of the two relevant E neighbors. They enforce the necessary tie in A and the two relevant red versus green comparisons in C. The checker also tests forced choices, unilateral stability and the final deviation directly in utilities for all 12 color assignments after the reductions. All checks passed. The case exhaustion and coalition selection for arbitrary initial colorings are proved above.

I separately ran the supplied checker from the anonymous packet directory.

```sh
python3 -B verify.py
```

It reported 1,255 vertices, 483,270 edges, passing bounds, and strict gains of one for all 50 movers under every renaming. This agrees with the independent reconstruction. The checked anonymous inputs have the following SHA-256 digests.

```text
2b36271d6c0b704d41503f050c6a6ffcc6aaaa01c0dfa6d0e3cb46fd85b95a7e  question.md
3b56aee75289be17c7d1425d2fc56f823aee1c1a35d3ef7787cc0388b3d525db  proof.md
996059b0bc5af105c8205113c272f3d6ffae229a7c7b9f911875942acaa53317  verify.py
```

## Readability and exposition

The roadmap, named lemmas, staged forcing argument and final conflict table make the proof accessible to a graduate reader. The relabeling after Lemma 2 is explicit. I found no hidden mathematical dependency, ambiguity affecting the conclusion, or unnecessary technical machinery. The final deviation is an effective worked example. No formal proof is needed to understand the mathematical argument.

For the standalone manuscript I recommend three clarifications.

1. Explain the quantifier change from exhibiting one unstable optimum to ruling out all strong equilibria. State explicitly that unchanged coalition members may be dropped. Mention the precedent of the complete multipartite anchor construction in Gogoi §2.1 and explain why incentives of the anchors themselves matter here.
2. Give a short design rationale for the constants. The anchor size $m$ only needs $m-110>(m+110)/2$ for the displayed split bound, so $m=400$ leaves slack. The 50 blue neighbors exceed the relevant core degrees. The 19 blue neighbors of B put 20 strictly between 19 and $19+2$, permitting the final switch when D leaves blue. The three A movers overcome a possible difference of two in C.
3. Include the neighbor table or an equivalent diagram and show the two cost formulas for the four-player move. A sentence on why the total cut can fall while every mover benefits would make the game's central distinction concrete.

These are exposition recommendations. None changes the verdict.

## Response to the blind review of the three-color construction

The manuscript of 29 December 2026 incorporates all three recommendations.

1. Section 1 separates the existence of a strong equilibrium from its possible optimality. It explains why one may discard unchanged coalition members and credits Gogoi's complete multipartite anchors. Section 3 forces the anchor colors using deviations even from profiles with low cut value.
2. Sections 2 and 3 motivate the 50 and 19 links to the blue anchors and the choice of 400 players per anchor part. Lemma 3 derives the loss bound of two for a single switch, explaining the choice of three cooperating neighbors.
3. Table 1 gives the neighbor counts. Lemma 3 shows both conflict formulas for the four-player move. The final conflict table and the count of 144 versus 214 monochromatic edges explain the decrease of 70 in the cut.

The blind review concerns the 1,255-player construction in Theorem 1. Lemma 4 and Corollary 5 are a subsequent written extension to larger palettes.

The three Springer proceedings DOIs were checked against Crossref for authors, titles and page ranges. Their publisher redirects returned HTTP 503 during automated checks, so the bibliography prints the DOI identifiers and also links the full version of Carosi et al. The two original formulations by Gourvès and Monnot were checked in the indexed proceedings text for WINE 2009, §6 p. 614, and the authors' version for TAMC 2010, end of §1.

# Independent review of the revised manuscript and all-color extension

**Verdict on 2026-12-29.** Pass. The revised proof establishes the three-color theorem and the extension to each fixed integer $k\ge3$. I found no mathematical gap. I reviewed the anonymized TeX manuscript before inspecting the formal sources. This agent-assisted review continues the blind review of the three-color argument. The earlier scope limitation concerned the earlier proof alone.

I reviewed the text whose SHA-256 digest was `d11d1bc4088475ff66cfbcb41856d1ad0648853211ae9a8c14f17ecb3b47be9b`. This report concerns the mathematical argument and its exposition. It does not certify the bibliography, typeset output, priority or formal verification. The three-color assessment and primary-source comparison are in [the initial review](#blind-mathematical-review-of-the-three-color-counterexample).

## Quantifiers and original definitions

The manuscript addresses the [unweighted existence question in Carosi et al., §7, p. 12](https://arxiv.org/pdf/1810.09278v1#page=12) and [both questions in Gogoi, §4, p. 15](https://arxiv.org/pdf/2610.04948v1#page=15). The [payoff and strong deviations in Gogoi, pp. 2–3](https://arxiv.org/pdf/2610.04948v1#page=2) agree with the manuscript. A nonempty set of changed players strictly improving each of their own payoffs suffices. The manuscript now explains why unchanged players can be dropped. The original question is answered by one game without any strong equilibrium. Corollary 5 proves the stronger result that for each $k\ge3$ there is such a game, with the graph allowed to depend on $k$.

The three-color construction, forcing comparisons and 50-player move agree with the first review. The four-player deviation in Lemma 3 is valid. Each of three independent, initially indifferent A players gains one by the simultaneous departure of a green C neighbor. That C vertex has a unilateral cost increase of at most two, offset by the departure of three red A neighbors. The calculation of the loss of 70 cut edges in the final move counts each edge once. For two colors the introductory argument is correct since every changed vertex flips and edges between changed vertices retain their status.

## Lemma 4

In a strong equilibrium each anchor must be a unilateral best responder. If a color is shared within any chosen collection of parts, a smallest occupied part contains at most half of its $n$ occurrences in the collection. A player of this color there has at least $n/2$ conflicts, entirely within the collection. Thus a common upper bound $U$ on the costs in that collection bounds each shared color by $2U$ occurrences there.

Suppose distinct parts commit to the same color. Each of the two complements among anchors contains at most $M$ occurrences, and those complements together cover all anchors. The color occurs at most $2M$ times. Choosing it would cost any anchor at most $3M$ after allowing all outside neighbors, so every anchor currently pays at most $3M$. The preceding bound gives at most $6M$ occurrences of each shared color. Since $4k-6\ge6$, the strict hypothesis gives $6M<T$. Each other color occupies at most one part and has at most $T$ occurrences. At least the doubly committed color is shared. Summing over all $k$ colors gives fewer than $kT$ positions, a contradiction.

If one part $P$ commits to two colors, at most $2M$ occurrences of these colors lie outside $P$ among the anchors. Counting at most $T$ occurrences in $P$ bounds their combined internal cost for any outside anchor by $T+2M$. One choice costs at most $T/2+M$ internally and $T/2+2M$ in total. Apply the shared-color bound just to the other $k-1$ parts. Each remaining color occurs there at most $T+4M$ times, including the case of confinement to one part. The available positions must satisfy

$$
(k-1)T \le 2M+(k-2)(T+4M) = (k-2)T+(4k-6)M.
$$

This contradicts the same strict hypothesis. The bounds include the case $M=0$ and require no rounding assumption on $T$.

Thus the commitments form a partial injection and extend to a bijection. All anchors changing color under that assignment had more than $M$ internal conflicts. Each has zero internal conflicts afterward and at most $M$ other conflicts. If any change, those movers alone constitute a profitable coalition. This proves the stated conclusion without assumptions on the strategies or edges of the players outside the anchor parts.

## Corollary 5

The proposed part size satisfies $T=400+220(k-3)=55(4k-6)+70$. The extra edges touch at most 55 core players per anchor. Lemma 4 therefore applies. The graph has exactly $55+kT$ vertices. All edges join distinct parts, each core player reaches $Z_0$, and the anchor subgraph is connected.

After the anchors take distinct colors, each additional color costs at least 50 to any core player. Either color of X or Y costs at most 47 because the core has no edges to those parts. This unilateral comparison excludes all extra colors at once. During any subsequent core move confined to the original three colors, all added neighbors contribute zero conflicts both before and after the move. Enlarging Z leaves its core connections unchanged. Consequently every cost comparison in the three-color argument remains valid, including the four-player deviation and the final 50-player deviation. No stability of the anchors after those deviations is needed.

## Readability

The substantive points from the initial review are addressed. The opening motivates the gap between social value and individual gain. The discussion distinguishes the two existence questions and credits [Gogoi's multipartite construction and conflict bound](https://arxiv.org/pdf/2610.04948v1#page=8). The plan explains why strategic anchors pose an additional problem. The neighbor table, rationale for 19 and 50, anchor size inequality, split cost equations and cut comparison make the construction reproducible. The labels and temporary color names are unambiguous. The verification section separates the written extension from finite computations.

The new section explains why extra colors are an obstacle and identifies exactly which part of the three-color proof must change. The shared-color count and the two possible failures of injectivity are short enough to follow without another diagram. A reader can reproduce the threshold directly from the displayed inequality. The specialized three-color anchor lemma and the general lemma overlap, but the first gives a simpler introduction to the coalition argument and isolates the proof of Theorem 1. I have no outstanding substantive readability objection. An optional clarification is to say “among the anchors outside $P$” when introducing the second count in Lemma 4, to distinguish these vertices from the external neighbors bounded by $M$.

# Lean statement and proof scope review

**Verdict on 2026-12-29.** The 14 Lean sources give an end-to-end argument for the three-color counterexample in Theorem 1. Its statement suffices to refute the original universal existence question. I found no omitted hypothesis or mathematical gap in the passage from the game to the formal claim. The formal statement fixes three colors. The general anchor lemma and the extension to each larger palette in Corollary 5 have written proofs only in the reviewed material.

This was an independent agent-assisted comparison of source statements, definitions and proof strategy after the blind mathematical review. The final proof of `order_graph` was included. The coordinator is responsible for the build, axiom report, comparison of the exported statement and independent kernel replay. This report makes no claim to have run those checks.

## Exact claim

In `CutClaim.lean`, `CutGame.Claim` asks for an ambient type, a finite vertex set $V$ of size 1,255, and a symmetric irreflexive binary relation. It asks for a vertex in $V$ to which every vertex of $V$ has an edge or a two-edge walk inside $V$. For every coloring, it requires another coloring and a nonempty coalition in $V$ satisfying `CutGame.improves`. The main theorem is `CutGame.resolution : CutGame.Claim` in `Resolution.lean`. It has no graph, coloring, equilibrium, optimality or computational assumption as a premise.

* `CutGame.Color` has exactly the three constructors red, green and blue. All players have the same choices. There is no requirement to use every color.
* `payoff` sums a one precisely for each adjacent vertex in $V$ with a different color. A proposition-valued relation with symmetry and irreflexivity gives the required simple undirected graph on $V$. No multiplicities or extra weights occur.
* `improves` requires a nonempty subset of $V$, equality of the two profiles at every player outside that subset, and both a color change and a strict payoff increase for every member. These conditions agree directly with [Gogoi, §1, pp. 2–3](https://arxiv.org/pdf/2610.04948v1#page=2). They also supply a deviation under [Carosi et al., §2, p. 5](https://arxiv.org/pdf/1810.09278v1#page=5) with unit weights and coalition bound $|V|$. Unchanged members can always be omitted.
* The ambient type can contain invalid labels. This is harmless because only $V$ indexes players, sums and coalitions. Any coloring of $V$ extends to a total function by assigning red elsewhere. Restricting the conclusion to $V$ therefore supplies a deviation for that original coloring. Changes of an extension off $V$ contribute no payoff, cannot make the coalition nonempty, and impose no restriction on moves within $V$.

In particular, quantification over all profiles and existence of a profitable deviation at each profile constitute precisely the required absence of any strong equilibrium. This gives a negative answer to the [general existence question in Carosi et al., §7, p. 12](https://arxiv.org/pdf/1810.09278v1#page=12) and hence also both [questions in Gogoi, §4, p. 15](https://arxiv.org/pdf/2610.04948v1#page=15). The formal conclusion directly states the counterexample. The consequence about choosing an optimal strong equilibrium follows logically without a formal definition of optimality.

## Proof comparison

1. **From utility to conflicts.** `Deviation.lean` proves `degree`, the pointwise identity between payoff plus conflict count and degree. Its `Stable` says that a plan under which every changed player strictly lowers conflicts must have no changed players. The theorem `deviation` extracts a nonempty set by filtering $V$ for the changed vertices of a witness to failure of `Stable`. The degree identity turns all its strict cost reductions into strict utility increases. Only this implication is needed. `Stable.nash` compares unilateral colors using irreflexivity to keep the moving vertex out of its own sum.
2. **Graph and order.** `Graph.lean` uses pairs of a part and a natural number. Membership is exactly the index bound for that part. I compared the seven complete core joins, both residue tests, the three complete anchor joins and the five initial segments of Z against the graph description. All agree. The finite sum decomposition `sum_graph` uses disjoint parts and the injective index labels. In `Resolution.lean`, `order_graph` specializes it to the constant one, so the result is the sum of the eight sizes, $20+6+20+4+5+3\cdot400=1255$. The theorem `connected` uses $Z_0$ as hub. Every vertex outside Z sees the hub directly. Every Z vertex, including the hub itself, reaches it in two steps via $X_0$. For the hub this is a closed walk. Together with symmetry these witnesses imply connectivity of the induced graph.
3. **Counting.** `Counts.lean`, `Totals.lean`, `Bills.lean` and `Pin.lean` reduce the neighbor sums to color counts for entire groups or filtered index sets. They give one E neighbor per C vertex, four C neighbors per E vertex, two D neighbors per B vertex and three B neighbors per D vertex. The filtered counts for a uniform Z give the stated 50, 19 and 1. The small residue counts use kernel reduction where indicated by `decide +kernel`.
4. **Strategic anchors.** `Obligation.lean` encodes the three types of commitment. Its `scarce` uses the unilateral inequalities for an ordinary anchor of the third color where two colors occur at most 55 times each in two parts. This covers the zero thresholds as well. `Partial.lean` completes the compatible commitments to three distinct colors. In `Anchors.lean`, `assign` recolors all anchor parts, and the proof checks strict gains for every anchor actually changed. `Fixed` forces equality on all valid vertices. The theorem `anchors` returns the needed consequence that Z is monochromatic. Its statement alone does not assert all of the conclusions of the written anchor lemma.
5. **Split groups.** `Colors.lean` excludes Z's color from A, C and E and chooses a majority in A. `Split.lean` rules out a split in A by a joint move detailed below. It then forces the opposite color in C. No other group is assumed uniform in this argument except Z.
6. **Final move.** `Forced.lean` forces E, D and B in the same order as the manuscript. `Resolution.lean` defines `switch` on precisely A, B, C and D, with E and the anchors unchanged. `final_move` verifies strict decreases by group and uses the change at $A_0$ to contradict stability. The theorem `impossible` applies these results successively without external premises. The main theorem uses `deviation` for each arbitrary profile, so the source-level chain reaches the original payoff definition.

## The two split arguments

Write $x,y$ for the two nonblue colors, with at least ten A vertices of color $x$. Write $a_x,b_x,c_x$ for counts of that color in A, B and C and similarly for $y$. If A is split, then so is C. Indeed, if C used only one of the two, an A player matching it would pay at least 20 and could switch for at most 15. This is the content of applying `opposite` in both directions. Both colors in A minimize cost against the same neighborhood.

**Written Lemma 3.** Three $x$ players of A and one $y$ player of C switch to the other color. Each A mover gains one from the C mover leaving $y$. The C mover's individual cost of switching exceeds its old cost by at most two, using an $x$ player of C as the comparison and allowing a change of one E neighbor. The three departing $x$ neighbors more than offset this possible loss. This proves the four-player argument independently.

**Lean theorem `no_split`.** The plan `separate` sets all A vertices to $y$ and all C vertices to $x$. The movers are exactly the initially $x$ players of A and the initially $y$ players of C. For an A mover the cost of choosing $y$ alone is at most its original cost by the best-response inequality of an existing $y$ player of A. The joint move then removes $c_y>0$ additional conflicts. For C, the old best response at an $x$ player and the bounds from `C_price` give

$$
a_x+b_x \le a_y+b_y+1.
$$

Every moving C player thus initially pays at least $a_y+b_y\ge a_x+b_x-1\ge9$. After the move this player sees no $x$ in A, at most six in B and at most one in E, so pays at most seven. This is a strict gain. At least one A player changes. The two proofs use different profitable coalitions and give the same exclusion. The Lean argument does not formalize the particular four-player deviation.

## Coverage limits

The formal result includes order, connectivity, simplicity and the universal deviation property of the three-color game. It does not assert the total edge count, the 70-edge decrease, an exact coalition size or gain in each case, or the least possible order of an example. These details are unnecessary for the stated three-color disproof. The stronger all-palette statement would need a separate generalization of the three-constructor color type, the graph and the anchor argument. The [independent extension review](#independent-review-of-the-revised-manuscript-and-all-color-extension) covers its written proof.

## Source identification

The following SHA-256 digests identify the 14 files reviewed.

```text
298d24e4de0c6029b3d4ab52a18064114d10045b9565bf1aecaa6c1c6c54882d  Anchors.lean
df40ebdb7bbbff8e17c9335b73c029dd3e8a27c0dfaf23c9798f8f142fce5a80  Bills.lean
40b18e0538c420eb7c13f43fe556116cbbd3df7563e5b7ee17f11e2f5377c6db  Colors.lean
743c93851a1ab9fb3060fdea11603b674433fa7d4544149b2fb9f242325bbf63  Counts.lean
41cf6d05faa0ce7492af950afef546115b35ca62085bfeae972ef56cc45e20db  CutClaim.lean
2049ae1f3f67911ae50d53e384e036ec4933cdb8660b7846b223cd5310bb1790  Deviation.lean
b8dcecc9fa5a65c645a9805b532ff475a2171828501d7aaf76513684ee76cf9b  Forced.lean
f839d5820714e960e1945a320bbc0993b238c8143f55a9437376274672495b48  Graph.lean
5c503974879cc946fe150bdf09ce96ec335366b9b4f2baa69a23a2cbbc4df709  Obligation.lean
21d74c86ff933f4a7ed7938e06c085671f1c0525040146e8f81deedd97788bd8  Partial.lean
3c986a2f4289f7db9b6d97ae84b9076b598d483a1821b3fba162fdf2ed053d72  Pin.lean
f7ddedd20316454c11589e7ec85c8aa3160b0d54c90c6f2c5188f449b8dd5c9c  Resolution.lean
edf9caa368f21be4206a35f5fb41c6900bf83c24c756b02a3fc4b07eff589ae4  Split.lean
2b5ed8fb373e5a06f79dd9ee9a8bc7174f5aabbe6c03c70e74c2e2ebf4f8a6d1  Totals.lean
```

## Coordinator checks

I checked the revised four-player argument, the alternate Lean coalition, the final deviation and the larger-palette counting proof. Both scripts matched the expected output. I inspected all seven revised pages including the formal comparison. The source links passed the automated check. The three Springer DOI identifiers appear in print with metadata checked separately because their publisher redirects returned HTTP 503.
