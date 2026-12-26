# Bipartite graphs of groups, with unrestricted repetitions

Proposed additional partial theorem, 25 December 2026. A separate agent checked the mathematical argument, including the mixed-degree calculation. No formal verification.

Use the same-label hypotheses in [the three-color argument](labels.md), except for the multiplicity condition. Thus each demand has two designated positions with opposite spokes in different four-clique units and with the same opposite unused edge as label. Only designated positions count. Group the positions of each label by their unit. Suppose the groups with each label can be split into **two classes** such that each designated pair meets both classes. This includes the case of two units per label with arbitrarily many repetitions. More generally, the graph of designated pairs on the groups of each label need only be bipartite. Let $a$ count chosen owners with at least one designated position. Then

$$
\tau(G)\le 2k+m-a/216.
$$

## Constructing the cover

The one vertex outside the packed face of a four-clique and each of the three packed vertices determine its three possible labels. In particular, at any unit each packed edge has one possible label and the three labels are distinct. A designated position at that unit means one whose opposite spoke is a packed edge there.

For each label toss an independent fair coin and buy all positions in one of its two classes. This meets all the demands. For a chosen owner with $d>0$ designated positions, choose one of its purchases uniformly and request the opposite spoke. If it has no purchases, choose a designated position uniformly, buy it, and request the opposite spoke. Make the choices independently conditional on the coins. Since different designated positions of the same owner have different labels, its expected position cost is $d/2+2^{-d}$. A chosen owner without a designated position pays two for an arbitrary opposite pair. Each of the other $m$ exceptional owners pays three. These purchases together with the requested spokes meet all owners and their pages.

Units pay two per packed triangle plus one at any four-clique with requests on at least two different packed edges. Indeed a single requested edge fits in an opposite pair and otherwise we buy all three packed edges. Five-cliques have no requests. The unit and tip lemmas therefore ensure a cover. It remains to bound the expected extra payments.

## Conditional calculation in one unit

Fix a four-clique unit $U$. Condition on all label coins other than those of its three packed edges. Any owner making a request at $U$ can use only one position there. Its other designated positions have labels outside this triple. In fact, their units do not share an edge with $U$, since they contain different vertices of the same type 3 owner. Here we used [the separation observation](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts). Thus the three events of receiving requests on the three packed edges are conditionally independent. Write $q_1,q_2,q_3$ for their probabilities.

For independent events with probabilities $z_i\le 2/3$, the probability of at least two is at most $(10/27)\sum_i z_i$. The difference is affine in each variable separately, so it suffices to check endpoints. With exactly two nonzero entries the ratio is $1/3$, with three it is $10/27$, and otherwise the probability vanishes. Increasing one entry by $b$ increases the probability by at most $b$. Thus the conditional charge probability is at most $\sum_i f(q_i)$, where

$$
f(q)=\frac{10}{27}\min(q,2/3)+\max(0,q-2/3).
$$

For one packed edge let $p_X$ denote the conditional probability of a request there by owner $X$. We show

$$
f(q)\le\sum_X c_{d_X}p_X,
\qquad c_1=c_2=2/3,\qquad c_3=10/27 .
$$

When $q\le 2/3$ this follows by the union bound. A position with $b>0$ initial purchases elsewhere in its owner requests with probability $1/(2(b+1))$. A position with no purchase elsewhere, called forced here, requests with probability $(1+1/d)/2$.

All positions at this packed edge belong to one group, so they share the same initial purchase bit. With no forced position there is no request on the unpurchased outcome. With $s$ forced positions, all of degree three, we have $q=1-(2/3)^s/2$. For $s=1$ the bound just proved applies. For $s=2$ we have $f(q)=29/81<40/81$ and for $s\ge3$ we have $f(q)\le47/81<60/81$, covered by the forced positions alone. A forced position of degree one pays $2/3>47/81$. A single forced position of degree two gives $q=3/4$ and $f(q)\le 1/2$. If another forced position is present, their combined payment is at least $1/2+20/81>47/81$.

Summing and averaging the conditional bounds is valid even though different units use different conditioning. Every active owner requests exactly once, so its total expected cost beyond the original units is at most $d/2+2^{-d}+c_d$. For $d=1,2,3$ these bounds are respectively $5/3,23/12,431/216$. All are at most $2-1/216$, proving the claim.
