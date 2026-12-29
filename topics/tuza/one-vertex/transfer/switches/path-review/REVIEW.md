# Independent review of the path test and the odd-cycle family

Agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. I reviewed [paths.md](../adjacent/paths.md), [family.md](../adjacent/family.md) and [check.py](../adjacent/check.py). I used the setup and consequences in [propagation.md](../adjacent/propagation.md) as hypotheses. The separate propagation proof is outside this review.

**Verdict.** Lemma 1 and Theorems 2 and 3 in the reviewed version pass. The 21-owner example and the extension by any nonnegative number of modules pass. These are conditional results about the transfer and a limitation on keeping the bases. They leave the general conjecture open. No Lean or Rocq proof was checked. I include further observations below. They need review before being incorporated as new claims.

## Checks on the path test

**Thin incidences.** An ordinary contact uses two packed legs. A thick owner's opposite leg can occur only in a matching contact. A thin owner has a single tip, which is incident to at most one matching label. Propagation bounds the number of ordinary labels there by one. Count incidences without multiplicities. For a connected component the bounds $`n+m-1\le 2m`$ imply that the only case with more labels than owners has $`n=m+1`$, every owner of degree two, and no incidence cycle. In particular suppression cannot create a loop or parallel edges. An isolated label has $`n=1,m=0`$. An isolated owner is affordable.

**Weak gains.** If two choices on distinct labels share an edge, that edge has one head and one exterior endpoint. Distinct exterior edges share at most one endpoint. The head and that endpoint determine both contacts once the labels are fixed. Thus the conflict graph between choices on two labels is a matching. If a conflict uses a thin leg, the labels are adjacent across its suppressed owner. If it uses an opposite leg of a thick owner or a free leg, both labels must belong to the exterior matching and meet at a tip, which is impossible. A remaining conflict uses a thick leg. Only endpoints of a positive-length path can have such a leg. A singleton never conflicts with itself.

**Lemma 1.** Keep all thin incidences while deleting choices during the cover argument. Direct the arc across every thin owner used by a chosen contact. Each chosen contact has two different tips, so it cannot touch one owner twice. In a sink strongly connected component there is no outgoing arc to a different component, and each internal tree edge is crossed in both directions because deleting it disconnects the tree. Outdegree at most two now implies a path or singleton. Along each edge, distinct choices use opposite legs by the absence of a thin conflict. The converse is unnecessary.

The rooted-tree recurrence also works with empty choice lists. A deepest label with an empty list of extendible choices has only children with nonempty lists. Its individual choices fail because at least one child cannot accommodate them. Child subtrees are independent for thin conflicts. The matching property forces that child's list to have one element and permits each chosen child to block only one parent choice. Pay the shared leg for that pair. Continue down each chosen child for its remaining choices, all of which fail below it. Each visited vertex other than the initial one receives exactly one payment from above. Thus visiting $`v`$ vertices costs $`v-1`$ legs and at most $`n-v`$ labels elsewhere. The budget is $`n-1`$. If a new thin forest is built after a group purchase, the same proof applies with the new incidence counts.

**Theorem 2.** The cover counts the initial $`q`$ owner payments, at most $`s`$ affordable and tree payments, and the selected tags and tree vertices. Removing choices cannot produce a new weak gain on a fixed tree. A hypergraph cover therefore justifies the use of Lemma 1 for each unselected tree. On the packing side only a genuine gain guarantees a replacement by edge-disjoint contacts. Distinct trees have distinct labels and disjoint thin owners. If contacts from two gains shared a non-thin leg it would be thick by the conflict check above, and the gains would share a tag. Hence matching size $`m`$ yields $`s+m`$ triangles in $`F`$, giving $`m\le t`$. A weak gain with no tags is automatically genuine. The pruning example uses only inclusion-minimal hyperedges and genuine realizations of those same edges. This is sufficient.

**Theorem 3.** Thick owners are counted exactly once by edges of the bipartite graph of thick heads and tips. Its edges are distinct because no two owners have the same leg. In a selected connected component the inequalities $`e\ge h+p-1`$ and $`p'\le p`$ give $`e-p'\ge h`$ if either is strict. After the switches no lifted contact uses a selected thick leg. A selected owner can be blocked only on its other leg. At most one contact per exposed tip can do this because all such contacts use the unique matching label at that tip, and the lift uses every label at most once. At least $`e-p'`$ owners in that component remain available. They can all be inserted since the starting packing used disjoint edges. This proves the budget inequality, including arbitrary sets of selected heads satisfying its numeric condition.

For precision, the sentence about removing redundant tags or edges should specify deletion of inclusion-superfluous **edges**. Removing a vertex from a hyperedge changes its covering and matching behavior unless a separate argument justifies it.

## Checks on the 21-owner core and its modules

In the core, there are six hexagon bases and fifteen pendant bases. The exterior graph has no triangle. A vertex away from $`A,C,E`$ is either an ordinary leaf, or one of two paired tips whose other neighbors are distinct vertices of $`\{A,C,E\}`$. The only edge inside that triple is $`AC`$. Thus each triangle in $`F`$ uses exactly two of the 42 legs. In $`K=(F-M)+xU`$ an ordinary contact on one of the six doubled labels blocks both realizations away from $`x`$ of a hexagon base and the sole exterior realization of a pendant base. Each other ordinary contact blocks two pendant bases off $`x`$. In either case the blocked bases share a head, so at least one base goes missing. Two packing contacts cannot claim the same hexagon base because they would share its label, or the same pendant base because they would share a leg. This proves all three rank equalities with $`q=21`$.

The nine thick legs are precisely the three sets at $`A,C,E`$ listed in the note. At each end of a three-label path the matching choice forces the head opposite to it across the corresponding hexagon base. This leaves just the three stated pairs of tags. The singleton on $`AC`$ has tag $`b`$. The three pair edges need two covering vertices and permit only one matching edge. The singleton tree contributes one further unit to both figures. Hence the two numbers are 3 and 2. The thick graph contains the cycle through $`A,b,C,d,E,f,A`$, and its three other edges are leaves. The proposed 31-edge cover works.

Every module row has five distinct legs at its row head and one spoke there. Since contacts consume two of those six edges, using any contact leaves room for at most five triangles altogether in that row. With no contact, five bases bound the number as well. Overlap of the spoke at $`a`$ only relaxes this upper bound when the row counts are added. There are no other triangles between the parts since their only shared vertex before adjoining $`x`$ is $`a`$. In $`K`$ a triangle through $`x`$ comes from a single base. In $`F`$ a matching edge between rows has no shared ordinary neighbor and exactly one common head. Thick switches in the component of $`a`$ leave only the stated singleton gains in the modules and affordable core components.

**Sharper exact lower bound.** The 12 contacts

$$
aAD,\ dEL,\ eEJ,\ dIJ,\ bDF,\ bCH,\ fAP,\ fEO,\ cCI,\ fMN,\ dCK,\ bAG
$$

are edge-disjoint. The nine thick legs and $`DF,IJ,MN`$ cover all 22 core contacts. Each module row needs three covering edges on the five ordinary contacts because one edge covers at most two of them. Three alternating row legs suffice. The 15 matching contacts are disjoint from all ordinary contacts and from each other. Their labels suffice. Consequently, among covers containing every base, the exact minimum is

$$
q+12+33r=2q+3r-9.
$$

Already $`r=4`$ forces a switch away from retaining all bases in a cover of at most $`2q`$ edges. The lower bound $`3r-21`$ on the excess in the reviewed draft is valid.

## An exposed tree where a weak gain does not lift

Take the seven owners $`abB,bcC,cdD,deE,efF,faG,auA`$. Give the tips the ordinary edges $`AB,CD,EF,GA`$ and matching edges $`BC,DE,FG,AZ`$. Add the single free leg $`uZ`$. No other edges are present. The head graph is a hexagon with one leaf. The tip graph is a seven-cycle with a leaf. There are 15 legs in all, so the packing number of $`F`$ is seven. In $`K`$ each ordinary contact blocks the exterior realizations of its two incident bases. They share a head, and two packed contacts use disjoint pairs of bases. There are no alternate exterior realizations. This proves the same rank bound in $`K`$.

The only thick leg is $`aA`$, and its opposite $`uA`$ occurs in the untagged contact $`uAZ`$. The other seven contacts

$$
aAB,\ bBC,\ cCD,\ dDE,\ eEF,\ fFG,\ aGA
$$

give the only weak gain in their tree. Each interior choice meets both neighboring thin owners, forcing the whole path. Its two ends share $`aA`$, so there is no genuine gain in that tree. The weak hypergraph needs two vertices while the genuine hypergraph has matching size one. The thick incidence graph is one exposed edge. Yet the seven bases, $`AZ`$, $`aA`$ and the five internal labels give a cover of size 14. This example shows why the weak and genuine hypotheses must be distinguished.

## Refinements for exposed components

1. In Theorem 3 let $`L`$ count distinct matching labels touching the exposed tips of the selected owners on their opposite legs. Discard every gain in a lifted matching which uses any of these opposite legs. Each discarded gain has its own such label, so at most $`L`$ gains are lost. Restore the thin owners of each discarded gain, then insert all $`e`$ selected thick owners. The packing size is at least $`s+m-L+e`$. Thus $`e-L\ge |Y|`$ suffices. For example, an exposed tree with two of its exposed tips matched to each other meets this test.

2. On the original thin forest let $`\mathcal F`$ be the tree components admitting an untagged weak gain, and write $`f=|\mathcal F|`$. Pay all these components in full. With all thick heads purchased, all other components satisfy Lemma 1, so the total cost is at most $`q+s+f+h`$, where $`h`$ counts thick heads. Each thick owner can participate through its opposite leg in gains from at most one member of $`\mathcal F`$, since that leg has a unique possible matching label. Form a bipartite multigraph on the thick heads and $`\mathcal F`$ with one edge per thick owner, to that member if present, and to a separate dummy leaf otherwise. Each member of $`\mathcal F`$ has an incident edge because an untagged gain touching no opposite leg would augment the full native packing in $`F`$. In every component with a cycle or a dummy leaf, the edge count is at least the number of real vertices. If all components have this property, $`t\ge f+h`$ and the transfer follows. Parallel edges count as a cycle of length two here. Each remaining tree without a dummy leaf has a one-unit deficit in this count.

3. A follow-up suggested by the coordinator passes local review. After removing the paid labels in $`\mathcal F`$, switching some thick heads and rebuilding the forest, suppose each residual thick tip had its matching label removed and has at most one unswitched thick leg. In a surplus tree an ordinary choice using such a leg $`aR`$ on label $`RT`$ is forced at that label. A second ordinary choice would use a different leg at $`R`$. This cannot be free or opposite a thick leg. A different thick leg there was switched. A thin owner at $`R`$ has lost its only possible matching label and has degree at most one, which is impossible in this tree. A weak gain whose endpoints share $`aR`$ therefore has two distinct labels with forced choices. Buy $`aR`$ and all the other $`n-2`$ labels, meeting the $`n-1`$ budget. This argument addresses shared endpoints under these hypotheses. The residual disjoint gains require separate analysis.

## Reproduction

Use Python 3.10 or later with assertions enabled. In this directory run the following commands.

```sh
python3 -B review.py
python3 -B ../adjacent/check.py
```

The independent [review script](review.py) regenerates the core from its threefold pattern, enumerates all triangles, computes the maximum packing of $`K`$ by inclusion and exclusion with connected-component splitting, and checks the displayed witnesses. It also reconstructs the seven-owner example. I obtained the following results.

```text
q=7, #F=15, #K=18, contacts=8, contact cover=7
q=21, #F=49, #K=66, contacts=22, contact cover=12
```

The supplied checker passed for $`r=0,1,8,16`$, reporting cover sizes $`31,81,431,831`$. I also checked its thin-degree test for path enumeration. A suppressed owner in a surplus tree joins exactly two labels, so a selected set using $`k-1`$ owners twice on $`k`$ labels induces a connected subtree. The bound of two owners per choice makes this a path. The checker assumes every leg is packed, which holds for its family. It should not be used unchanged for the seven-owner example.

The reviewed source versions have the following SHA-256 digests.

```text
050534e57881d023bf0848008394ee2755262af5a1958e6b4d908fbe145547a5  paths.md
cf0dd8e5bf172c78bf04e90bb4b6ce1ca29bcfdbcfa861d0f9c87e393539e83b  propagation.md
f4a3d9be65172be43ee0b9e7d3d07eec5965876247e5031e07c34735563b5d91  family.md
0636249b5a7e3835fce3c2f493f2268ac4cc08c742205416443e055d0b947dc9  check.py
```
