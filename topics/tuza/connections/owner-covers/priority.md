# A vertex cut with priority for positions in pair demands

Partial result toward Tuza’s conjecture, 25 December 2026. [Independent agent-assisted review](priority-review.md) passed. No formal verification.

## Result

Use [the packing setup](README.md) with $r$ chosen type 3 exceptional owners, $m$ remaining exceptional owners and packing size $k$. Let $u$ count the positions of chosen owners whose opposite spoke is unused by the packing. Suppose no packed spoke is opposite two positions of the chosen owners.

Then

$$
\tau(G)\le 2k+m+\frac{19u-r}{96}.
$$

In particular all label sizes, all three-owner demands and all five-clique units are allowed. When $m=0$, it suffices that $19u\le r$. The proof below also gives a test with arbitrary repetitions.

Here $u$ counts positions with multiplicity. A spoke opposite two positions contributes twice if unused. The distinctness hypothesis applies to every packed spoke, even one outside the pair demands.

We use [the pair exchange theorem](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md), including its first and second exchanges, and [the cut and independence argument](checkpoint.md). In the cut proof, dense families of pair demands can require buying many crossing edges. Here we give priority to requests from these same positions. Each priority selection buys a shared edge at a unit. Repeated purchases return part of our budget. At each label, the cost of its first purchase is bounded in expectation by the number of crossing positions we can safely leave out of the repair.

## 1. Classify the pair demands

An owner participating in a pair demand is **uniform** if all pair demands at that owner use the same position. Call that position preferred and write $H$ for the number of such owners. By the first exchange each preferred position is opposite a packed spoke in a four-clique unit. Its label is the shared edge of that unit opposite this spoke. Every pair demand uses two positions of a common label.

The [second exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#integral-assignment-and-savings) shows that at every other participating owner the demands all have the same connector. There are exactly two demands at the owner. Indeed a connector has just one endpoint in the owner, and each of the two possible triangles through the connector and a second owner vertex accounts for at most one demand there.

Group these nonuniform owners by their common connector. Let $Z$ count those in groups of one and $Y$ those in larger groups. Then $H+Z+Y\le r$. Every demand between two nonuniform owners is in a larger group.

## 2. Make the cut purchases

Use independent fair vertex bits. Buy all three edges of the $m$ other exceptional owners. At the $r$ chosen owners buy all edges with equal endpoint bits. This costs $3r/2$ in expectation and meets all three-owner demands. At each split chosen owner, the unique bought position together with its opposite spoke also meets the owner and its pages. Request this spoke when packed and otherwise buy it separately, at total expected separate cost $u/4$.

A packed unit face receives a charge of one when two or more of its distinct edges are requested. Otherwise its charge is zero. The [unit purchase rules](checkpoint.md#the-cut-cover) cover the units and all requests within twice their packed face count plus these charges. Write $C$ for the expected total charge.

Modify the rule in a four-clique whenever at least one preferred position requests its spoke and at most two distinct spokes are requested. Choose one such preferred request, buy its spoke and label, then buy any other requested edge. This stays within the same budget. Call the preferred request **selected**. Let $A$ be the expected number of selections. If several selections buy the same label, count its edge only once. Let $B$ be the expected number of distinct selected labels. These purchases thus save at least $A-B$ on average.

## 3. Compare two repairs of the missed pair demands

Only demands with both owner positions crossing the cut can still need repair. In every larger connector group buy the connector whenever its endpoints have equal bits. This pays at most $Y/4$ in expectation, since there are at most $Y/2$ groups and each costs $1/2$ on average.

The first repair buys all crossing preferred positions. This takes care of every remaining demand, including every demand at a group of one. Disregard all duplicate savings for this repair. Its expected payment beyond the common budget is at most

$$
H/2+Y/4.
$$

For the second repair, first clear all groups of one. At each, buy the connector only when both owner edges of at least one of the two demands cross. The endpoints of the connector must have equal bits and one of the two distinct remaining vertices must have the opposite bit. The probability is $(1/2)(3/4)=3/8$, giving expected cost at most $3Z/8$.

It remains to cover the demands between uniform owners. For each label, buy all crossing preferred positions except for a matching of such edges in the original graph. No pair demand can involve two matching edges since its two owner edges are incident.

**Claim.** For each label the expected size of a largest such matching is at least the probability of any selection of this label.

If two preferred positions of this label are disjoint, retain the crossing ones of this pair. Their expected number is one, as required. Otherwise the preferred edges are pairwise incident. They either have a common endpoint or form a triangle. To see this, two incident edges $ab,ac$ force any third edge avoiding $a$ to be $bc$, and only these three edges can meet all three.

In a star of $h$ edges, the probability of at least one crossing edge is $1-2^{-h}$. A selected request requires an edge with equal endpoint bits. The probability of at least one such edge is again $1-2^{-h}$. In a triangle the probability of at least one crossing edge is $3/4$. Each of its three edges can make a request with probability $1/4$, so the probability of any selection is at most $3/4$ by the union bound. This proves the claim.

The matching omissions therefore save at least $B$ in expectation. With the additional duplicate savings $A-B$ the second repair adds at most

$$
H/2+Y/4+3Z/8-A
$$

to the common budget. To see the accounting, the common expected payment is $2(k-r-m)+3m+3r/2+u/4+C$. The second repair buys at most $H/2-B$ crossing preferred positions in expectation and retains at least $A-B$ in duplicate savings. The argument did not require independence of the matchings and the selected labels. Taking the better repair proves

$$
\tau(G)\le 2k+m-r/2+u/4+C+H/2+Y/4+\min(0,3Z/8-A).
$$

This inequality does not assume that the packed spokes are distinct.

## 4. Bound the charges and selections for distinct packed spokes

By [independence inside a packed face](checkpoint.md#the-cut-cover), the request events at each such face are independent with probability $1/4$. For one, two and three marks the probabilities of a charge are respectively $0,1/16,5/32$. These are at most $5/96$ times the number of marks. Hence

$$
C\le (5/96)(3r-u).
$$

In a unit containing $j>0$ preferred incidences the probability of a selection is at least $1-(3/4)^j-1/64$. Indeed the only reason for not selecting any preferred request when present is that all three packed edges are requested. For $j=1,2,3$ the bounds are $15/64,27/64,36/64$, respectively. Each is at least $3j/16$, so $A\ge 3H/16$.

Use the first repair with weight $1/9$ and the second with weight $8/9$. The expected extra payment is bounded by

$$
H/2+Y/4+Z/3-(8/9)A\le H/3+Y/4+Z/3\le r/3.
$$

Substituting in the common budget gives $-r/2+u/4+5(3r-u)/96+r/3=(19u-r)/96$ above $2k+m$, as asserted.

## Computing the test with repetitions

For each packed unit face let $a_i,b_i$ count all marked positions and the preferred subset opposite edge number $i$, respectively. Put $q=3/4$ and $x_i=1-q^{a_i}$. Independence implies the contribution to $C$ is

$$
x_1x_2+x_1x_3+x_2x_3-2x_1x_2x_3 .
$$

The contribution to $A$ is

$$
1-q^{b_1+b_2+b_3}-x_1x_2x_3+
\prod_{i=1}^3(q^{b_i}-q^{a_i}).
$$

The last term restores the event where every edge is requested but none has a preferred request. In faces of five-clique units all $b_i=0$, so this formula gives zero as needed. The bound of Section 3 depends only on these counts and $r,m,u,H,Y,Z$. We do not know that its right hand side is always at most $2k$.
