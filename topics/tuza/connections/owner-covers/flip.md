# Exposing both choices of a one-mark owner

Partial theorem toward [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 25 December 2026. [Independent review](flip-review.md) passed. No formal verification. The question is how to handle owners that lack a second available request. The idea is to keep the original packing for the cover, but to exchange faces temporarily in order to prove structural properties of the additional demands.

## Statement

Use the [packing setup](README.md). Divide the chosen type 3 owners into the **core**, with at least two marks, and those with one mark. Write the latter as $D=abc$, tip $t$, where only $ct$ is packed among its spokes.

The **enlarged** system consists of every triangle on two core edges from different core owners and a connector in

$$
R^+=R\ \cup\ \bigcup_D\lbrace ac,bc\rbrace .
$$

Here $R$ and $R^+$ are viewed as edge sets. No core edge belongs to $R^+$. The common vertex of the two core edges need not lie in the one-mark owner. Crucially the cover will handle *all* these demands at once.

Impose the following hypotheses.

1. The two unused spokes $at,bt$ of every one-mark owner lie in no unit and are not spokes of any other chosen owner.
2. For each core owner retain two marked positions, including every position used in a demand of the enlarged system. No packed spoke is opposite two retained positions.

Then $\tau(G)\le2k+m$. In particular, if the first hypothesis holds and packed spokes of core owners never repeat, the second hypothesis is automatic by the proof. The assumptions concern the original maximum packing only.

Buy $ab,ct$ for each one-mark owner. This covers the owner, its pages and any demand using $ab$. In a pair demand the one-mark owner would supply its unique marked position by the first pair exchange. The same holds if it supplies an indicated position in any witness for a three-owner demand, by [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md). Consequently any still uncovered demand involving a one-mark owner uses one of $ac,bc$ and two core edges from different owners. The opposite spokes of the other two positions must be packed. In fact the first localization case applies, as the one-mark owner's position is opposite an unused spoke and its two other positions cannot both be labeled.

## 1. Configurations

Independently at each one-mark owner we may replace $abc$ by $abt$, exposing the connectors $ac,bc$ in place of $at,bt$. Call a set of such replacements a configuration. It gives another maximum packing. Indeed the new edges were unused and the replacement pairs are disjoint by hypothesis 1. Every old unit persists with the same packed faces, since its edges are unchanged. There may be new units.

Every core owner $Y$ stays exceptional. To see this, suppose it enters a new unit. Its three original spokes are either unused or packed in old units, and their status did not change. They belong to the new residual graph, since none are packed in exceptional owners. All three pages of $Y$ would lie in that graph too. Each page contains one edge packed by $Y$, so the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md) puts it in this same new unit. But that unit would then contain a spoke packed by an old unit, impossible for distinct units. Thus every core owner stays exceptional of type 3 with the same tip. In particular all its marks and the opposite edges in their units are unchanged.

An original connector in $R$ stays in the residual graph of the configuration unless it is one of the newly used spokes. Likewise $ac,bc$ become residual edges whenever $D$ is switched. Thus each enlarged demand is an ordinary pair demand in some configuration. Its two positions have the same shared label at distinct four-clique units, by the [first exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange). These are old units because the packed spokes of core owners have not changed.

Two differently positioned demands at the same core owner must have the same connector whenever they can be realized in a common configuration, by the [second exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#second-exchange). We next treat the only pair of opposite choices which could evade that argument.

## 2. Incompatible connectors

**Lemma.** Two demands in the enlarged system through different positions of a core owner have the same connector.

**Proof.** Suppose the two demands cannot be realized in a common configuration. The connectors must belong to opposite choices at one $D$. No core owner contains two vertices of the clique on $a,b,c,t$, since all its edges lie in $R$ or in $D$. Each connector meets the core owner. They therefore have to meet it at the same vertex. After interchanging $a,b$ if necessary the connectors are $ac,at$. Write the core owner as $Y=avw$, the demands as $avc,awt$, and the two other owners as $Z=vcf$ and $W=wtg$, with tips $s,u$. These are different owners, as $vc,wt$ are disjoint edges. Write $y$ for the tip of $Y$.

We will replace $D,Y,Z,W$ by

$$
avc,\quad awt,\quad bct,\quad vfs,\quad wgu .
$$

Here is the edge count for the exchange.

| New face | Old owner edges | Edges in $R$ |
| --- | --- | --- |
| $avc$ | $av,vc,ac$ | none |
| $awt$ | $aw,wt$ | $at$ |
| $bct$ | $bc$ | $bt,ct$ |
| $vfs$ | $vf$ | $vs,fs$ |
| $wgu$ | $wg$ | $wu,gu$ |

The edges $at,bt$ are unused and lie in no unit. We must free $ct$ and the four spokes $vs,fs,wu,gu$.

The unit of $ct$ shares no edge with any unit needed for the four spokes. Indeed use the [separation of units through different vertices of a type 3 owner](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts), at $c$ against $v,f$ in $Z$ and at $t$ against $w,g$ in $W$. Thus we can free $ct$ independently.

Here are the details for the four remaining spokes, in the original units. The two first exchanges in Section 1 put the spokes $wy,fs$ in different four-cliques $B,L$ opposite a common label $p q$. The spokes $vy,gu$ lie in different four-cliques $A,M$ opposite another common label $l n$. The labels differ since $v,w$ are in $Y$. Neither $p$ nor $q$ is adjacent in $R$ to $v$ or $a$, since either would give a second common neighbor with $w$ besides $y$. Likewise $l,n$ are not adjacent in $R$ to $w,a$.

In fact $A\cap L=B\cap M=\varnothing$. Indeed $p,q$ lie outside $A$, and $f,s$ lie outside $B$ and have no edge in $R$ to $y$ by the [private-parts observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts) for $B,L$. Every vertex of $A$ other than $y$ is adjacent to $y$ in $R$. Interchange the pairs for the second disjointness. Hence $L,M$ are distinct, since $M$ meets $A$. Their intersection can contain neither $p$ nor $q$, so the only possible common edge would be $fs$, which is packed. Repack each unit separately to free its specified spoke. These changes use the two shared labels.

No unit through $v$ shares an edge with $L$, by separation in $Z$. A unit through $v$ sharing an edge with $M$ must be $A$. Indeed $v$ lies in the private part of $A$ relative to $M$, so the only neighbors of $v$ in $M$ are $l,n$. The triangle $vln$ belongs to just one unit. Likewise no unit through $w$ shares an edge with $M$ and only $B$ through $w$ can share one with $L$. But $s$ is outside $A$ and $u$ is outside $B$, so neither $A$ nor $B$ needs to change. Units through $v$ and $w$ are separated in $Y$. Free $vs,wu$ in their own units if packed. An unused $vs$ or $wu$ is safe, since the other changed units do not contain its terminal. The two terminal spokes are distinct since $vw$ is an owner edge, and neither is an old unused spoke $at$ or $bt$ by hypothesis 1. All changes are therefore compatible. This gives one more triangle than a maximum packing, proving the lemma.

## 3. Applying the cut

At any core owner with at least two positions used in the enlarged demands, the lemma forces one common connector for all such demands. There are exactly two demands. In particular at most two positions per owner are required in hypothesis 2. If a demand joined two nonuniform owners, both owners' remaining demands would use that same connector. All three occur in one configuration, so [the nonuniform exclusion](isolated.md#1-nonuniform-owners-form-an-independent-set) rules them out.

Apply the [redirected cut](redirect.md) with these enlarged demands. Its probabilistic arguments concern the original units and original core owners. To use [the independence statement for one preferred position](isolated.md#2-independence-at-the-opposite-face), work in a configuration exposing the particular connector. The contradiction there uses only another pair with that very connector or uniqueness of a tip. For the [two adjacent preferred positions](blocks.md), every pair of core edges completing a triangle with a given connector is still included. The argument needs only that connectors are outside the core edge set and nonuniform positions are used once. All labeled spokes in these calculations are in the same old units. Thus the cut pays at most two per core owner on average above the unit budget.

Any triangle on three core owners is hit by the cut. All other demands have been covered as described at the start. There are $k-r-m$ packed faces in units. The separate cost of two per one-mark owner and three per other exceptional owner therefore gives

$$
\tau(G)\le 2(k-r-m)+2r+3m=2k+m.
$$
