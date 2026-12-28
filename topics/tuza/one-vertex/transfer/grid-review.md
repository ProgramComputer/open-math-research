# Independent review of the four-swap grid

28 December 2026 UTC. Agent-assisted mathematical and computational review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I took no part in developing [the grid](grid.md). I saw the parallel row-pair argument in the [four-swaps note](grid.md) before doing my own enumeration. This review was independent of the authors and was not blind. There is no Lean or Rocq check.

**Verdict.** The grid satisfies all packing and structural hypotheses of [the switch criterion](potential.md). It separates Proposition 1 from the sufficient linear conditions of Theorem 2. The grid itself admits a cover of size $`28<40`$. The general transfer and Tuza's conjecture remain open in this work. The separate observation about repeated auxiliary heads also passes under its stated hypotheses.

## Original definitions and triangle inventory

I checked the [AI Math Experiments proposed stronger transfer in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md), the [terminal definitions](terminal.md) and the weight note. Write $H$ for the twelve heads and $`T_i,U_i`$ for the two shared tips in row $i$. The source asks for a matching in $F$ outside $H$, equal packing numbers in $F$ and $F-M$ and compulsory head edges in $F-M$. Once $\nu(K)=\nu(F-M)$ is proved for $K=(F-M)+xH$, every head edge is compulsory. An omitted edge could be packed through $x$ in addition to a maximum packing of $F-M$. This form of the source question imposes no global maximality condition on $M$.

The twenty owners have distinct bases. Reindexing the owner at $`V_{i+u}`$ gives the fourth column neighbor $`b_{i+v}`$ in row $i$. The other heads of the bases in this row are $`b_i,b_{i+u},b_{i+u+v},c_i`$. Thus the head graph consists of a complete bipartite graph on four rows and four columns and a private leaf at each row. At each shared tip both row legs and both column legs are distinct. All other owners occur singly at their tips. These facts give twenty edge-disjoint owners in $F-M$.

The eight exterior edges form a matching. Each $`R_iS_i`$ has just one common head $`a_i`$. Each $`YZ_Y`$ in $M$ has exactly two common heads, the two columns at $Y$. Thus there are four ordinary and eight matching contacts. The matching contacts do not activate the columns. The active set is the independent set of four row heads.

The following table lists **all** third vertices for each base in $K$. It follows by intersecting the two head neighborhoods. Every triangle in $K$ is a listed page or an ordinary contact.

| Other endpoint of a base at $`a_i`$ | Third vertices |
| --- | --- |
| $`c_i`$ | $`S_i,x`$ |
| $`b_i`$ | $`R_i,T_i,x`$ |
| $`b_{i+u}`$ | $`T_i,U_i,x`$ |
| $`b_{i+u+v}`$ | $`U_i,V_i,x`$ |
| $`b_{i+v}`$ | $`V_{i+u},x`$ |

Deleting the $x$ choices leaves all two-head pages of $F$. No $`Z_Y`$ has a row neighbor. The four $`a_iV_i`$ are the only free row legs. The table therefore gives precisely eight required bases, on $`b_i,c_i`$ in row $i$, and four forbidden bases, on $`b_{i+u+v}`$.

## Packing bounds

In $F$ there are at most two packed triangles per pair $`R_i,S_i`$, since their contact meets both owners. Each $Y$ of type $T,U$ contributes at most two, including matching contacts, because each triangle there uses one of the two column legs. At $`V_i`$ both pages use the same column leg. This gives $8+8+4=20$. The owners attain this bound before and after deleting $M$. The alternative leg count in the grid is valid too. The native base at $`V_i`$ has no other page in $F$ by the last line of the table, and its native row leg occurs only there.

In $K$ every triangle has exactly one row head. A packing can use six triangles in row $i$ only by taking its contact and all five bases. Reading the table from top to bottom then forces the choices $`x,T_i,U_i,V_i,V_{i+u}`$. Let $j=i+u$. In row $j$ the last three lines of the table lose the options $`T_j,V_j,V_{j+u}`$ respectively, because row $i$ already used the corresponding column legs. This leaves only $x$ and $`U_j`$ among those three lines. Each can be used at most once because of its row leg. Without the row $j$ contact, the first two lines add at most two triangles, for at most four in total. With its contact the first line also requires $x$ if used, so lines one, three, four and five together allow at most two triangles. The second line and the contact again give at most four in total. Thus each pair of rows contributes at most ten. The owners show $\nu(K)=20$.

## Linear obstruction and switches

At $`T_i`$ the swap replaces the middle bases $`a_j b_{j+u}`$ by the required $`a_j b_j`$ for $j\in\lbrace i,i+u\rbrace$. At $`U_i`$ the swap replaces the forbidden bases by the middle ones for $j\in\lbrace i,i+v\rbrace$. These are perfect matchings on the same endpoint sets as their respective native matchings. Summing the two $T$ inequalities bounds the total middle weight below by four. Summing the two $U$ inequalities bounds it above by minus four.

In fact, all four swaps are necessary for a witness of this form **in this grid**. They are the only possible alternating cycles. To cancel the middle coordinate in row $i$, the two multipliers at $`T_i,U_i`$ must be equal. Every $u$-pair meets every $v$-pair, so all four multipliers are equal.

For Proposition 1, acyclicity at each $`T_i`$ requires at least one middle switch in the corresponding $u$-pair, since the two cross bases are required. At each $`U_i`$ it permits at most one middle switch in the $v$-pair, since the native bases are forbidden. These conditions suffice because the only possible cycles have length two there. Counting the switches gives exactly one in each pair of either kind. The middle index set is therefore $\lbrace 0,u+v\rbrace$ or $\lbrace u,v\rbrace$. The four bases on $`b_{i+v}`$ can each be switched or retained independently, as they occur at no shared tip. This gives 32 valid choices, including the proposed choice. Separately, the twenty bases and eight exterior edges meet every triangle of $G=F+xH$ by the triangle inventory.

## Separate review of the path observation

I checked the [auxiliary-head observation](potential-review.md#reviewer-observation-on-the-remaining-obstruction) under the original rank and head assumptions. A cycle contributes an outgoing arc from the introduced row base to the displaced native base. Thus the signed row vector equals outgoing flow minus incoming flow. A positive-divergence vertex must reach a negative one, since the total divergence of its reachable set is nonpositive. The sign constraints make the first base required and the last forbidden.

Taking a shortest path over all such starts and ends excludes every other required base on the path. This excludes the partner of the initial ordinary contact. Base uniqueness and the packing give distinct row neighbors and distinct packed row tips. The final free row leg is at a different tip. For each displaced auxiliary owner the auxiliary head differs from the row head by base uniqueness. It differs from all row neighbors by triangle-freeness and absence of loops. These exclusions apply also to the optional final auxiliary owner, which need not have an active auxiliary head.

If each auxiliary head occurs in just one constant block, the first replacement of each block can use its two spokes. Their endpoints are all distinct and avoid the partner's two spokes. Here a column is any neighbor of the row head in the head graph. Every later replacement in the block uses the row owner's freed column leg and the preceding auxiliary owner's freed leg at that block's head. The incoming shifted page at this tip uses the row and the preceding column, so there is no leg conflict. The final shift uses a free row leg and either a free column leg or the last freed auxiliary leg. All removed bases are used once, and the initial ordinary contact adds a triangle in $K$. This contradicts the rank. A separated repetition requires at least three auxiliary entries. Before the repeated head returns, two distinct auxiliary heads already occur. Both are active since only the final auxiliary entry could be inactive. A single alternating cycle would give a path of one step and at most two auxiliary entries, which excludes a one-cycle witness. In the grid the auxiliary list in row $i$ is $`a_{i+u},a_{i+v},a_{i+u}`$, as predicted.

## Exact checks

I independently generated vertex triples from the defining edges with $u=1,v=2$ before reading either checker. My recursion used the graph of conflicts between triples sharing two vertices. For a vertex of maximum degree I took the larger of the answers after deleting it or counting it and deleting its closed neighborhood. An edgeless graph contributes all its vertices. The separate old groups above had ranks $2,2,2,2$ for the ordinary pairs, $2,2,2,2$ for the shared tips and $1,1,1,1$ for the tips of type $V$. The two row pairs in $K$ each had rank ten. Checking all $2^8$ optional switch subsets gave sixteen choices for each of the two middle index sets.

| Graph | Vertices | Edges | Triangles |
| --- | --- | --- | --- |
| $F$ | 32 | 80 | 44 |
| $F-M$ | 32 | 76 | 36 |
| $K$ | 33 | 88 | 56 |
| $G$ | 33 | 92 | 64 |

I also checked [the contact search](grid.py) and [the row-pair checker](grid-pairs.py). The contact enumeration may skip the empty subset since every remaining triangle uses a distinct base in a packing. It considers $2^4-1=15$ nonempty disjoint contact sets in $K$ and $2^4\cdot 3^4-1=1295$ in $F$. Each matching label permits either of two contacts or neither. The remaining-base upper bound and the include-or-omit branches are valid. The row-pair checker tests all six choices of independent $u,v$.

With Python 3.13.5 and assertions enabled, both commands printed no differences.

~~~sh
python3 -B grid.py | diff -u grid.txt -
python3 -B grid-pairs.py | diff -u grid-pairs.txt -
~~~

SHA-256 prefixes of the reviewed drafts before editing links and combining the two proofs follow.

~~~text
8d8c7b5dc9fd021d  grid.md
f0d3b743374f6d76  grid.py
98e1758bbf277dfb  grid-pairs.py
ed29e48f18225ea2  potential.md
7e8b68a502c2d394  potential-review.md
01e1cacdea495943  terminal.md
~~~
