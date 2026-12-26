# A reciprocal pair of auxiliary positions would augment the packing

Proposed lemma toward [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 25 December 2026. An independent agent-assisted check of the exchange passed. No formal verification.

Use [the local orders](local-order.md) and their directed graphs. An arrow $p\to q$ at one label records that $p$ is one of the two indicated positions in a third-case demand, with $q$ the auxiliary position on the remaining owner carrying the same label. We use the local observations and first exchange of the [pair theorem](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts), and the [localization theorem](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md), including its distinct-tip conclusion. No multiplicity assumptions are required in the following lemma.

**Lemma.** No two positions have arrows in both directions.

**Proof.** In an arrow, the two positions share one terminal. Write them $p=sa$ and $q=sc$ with owners $X=sab$, $Y=scd$ and tips $t,u$. The arrow from $p$ to $q$ uses the only edge of $Y$ other than $q$ through $s$, namely $sd$. The reverse arrow uses $sb$. Hence we have two demands

$$
sad,\qquad scb
$$

and owners $Z=adf$ and $W=cbg$ with tips $v,w$. The four owners are distinct. In particular $Z$ and $W$ contain the disjoint edges $ad,cb$. We will exchange these four owners for five triangles, retaining the number packed in every unit. The two new demands take two edges from each of $X,Y$ and one from each of $Z,W$. We can keep one page from $X$ and one each from $Z,W$ because all three pages can attach their terminal spokes to just the vertices $a,b$ of $X$.

The spokes $bt,du$ are packed in different four-clique units opposite a common shared label by construction. Thus $tu$ is absent in $R$ by the private-parts observation. In particular the four-clique units $U,V$ packing $su,st$ respectively are different. These units exist by the third localization case. Write $L,M$ for the edges in $U,V$ opposite $su,st$. The spokes $fv,gw$ are packed respectively in four-clique units $A,B$ opposite those same edges $L,M$. Here $A$ differs from $U$, and $B$ from $V$.

The labels $L,M$ are different since $U,V$ already meet at $s$. Neither contains $t$, as $tu$ is absent in $R$ and $M$ is opposite $st$. All four endpoints, allowing repetitions, are adjacent to $s$ in $R$. None can be adjacent to $a$ or $b$ in $R$, since $t$ is the only common neighbor in $R$ of $s,a$ and of $s,b$. The endpoints also cannot be $a,b$ themselves since $sa,sb$ are outside $R$.

In particular $A,B$ contain neither $a$ nor $b$. Each such containment would make that vertex adjacent in $R$ to the endpoints of $L$ or $M$. Also $f,g$ cannot be $a,b$ by disjointness of owner edges, and $v=b$ or $w=a$ would put $ab$ in $R$. No unit through either vertex shares an edge with $A$, as such a unit would miss both endpoints of $L$ and the other edge $fv$ is packed in $A$. The same holds for $B$. Also $A,B$ are distinct. Indeed $s$ lies outside both because neither can contain its own label and $s$ without sharing three vertices with $U$ or $V$. If $A=B$, the two distinct units $U,V$ through the external vertex $s$ would each share an edge with $A$. This is impossible by the uniqueness observation in the localization proof. Specifically when a unit through $s$ shares an edge with $A$, its endpoints are exactly the neighbors of $s$ in $A$ by the private-parts observation, so a second such unit would share three vertices with the first.

Insert

$$
sad,\quad scb,\quad abt,\quad afv,\quad bgw.
$$

The required owner edges are distinct. The incident pairs $at,av$ and $bt,bw$ each have different edges by distinctness of the tips in the corresponding original demand. They can be freed independently by the incident-pair observation and separation at $ab$. The remaining required edges $fv,gw$ are distinct packed edges in $A,B$ and meet neither $a$ nor $b$. Free these two while keeping one packed face in each of $A,B$. If the units share an edge, it is not opposite both required edges since $L\ne M$. In one of the units it therefore meets the required edge, and both can be avoided there by omitting the common vertex. No simultaneous change can interfere with the changes through $a,b$. The packing has increased, a contradiction.

## Consequence for labels of size at most three

In the three-cover result retain the earlier assumptions from [the local-order proof](local-order.md), except that at each label carrying an arrow it now suffices to have at most three designated positions or to have an acyclic graph. Distinct groups are still assumed there. This statement allows arbitrarily many positions on labels with no arrows under the conditions in [the original argument](labels.md).

At a size-three label, the only possible cycle is a directed triangle. If it occurs then every position has exactly one outgoing neighbor, by the lemma. If at least two matching colors occur then in every used color the unmatched subgraph has at most two vertices, so it has a sink when nonempty. Use the sink rule in each used color and omit nothing in any unused color. This gives enough omissions since each used color has at least one unmatched position. The matching color at the head of an arrow is still the only color in which its tail can be omitted.

It remains to treat a directed triangle with a common matching color for all three positions. Here the duplicate savings already give two, so a single omission in either remaining color suffices. Choose any one position. It can be indicated in at most one third-case constraint, because its unique outgoing neighbor determines the third owner and the two incident edges determining that demand. Its possible partner is omitted in at most one color. Thus, processing all these exceptional labels successively, we can choose the omission color to avoid any previously assigned conflict, as in [the size-two argument](third-case.md). Every cover hits every demand and the total charge is within the same allowance.
