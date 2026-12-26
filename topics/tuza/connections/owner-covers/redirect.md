# Covering all demands with two retained marks per owner

Partial theorem toward [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 25 December 2026. [Independent agent-assisted review](isolated-review.md) passed. No formal verification.

## The combined theorem

Use the [packing setup](README.md). Choose $r$ exceptional owners of type 3 in a maximum packing of size $k$. Let $m$ count all other exceptional owners. A position is marked when its opposite spoke is packed in a unit.

**Theorem.** Suppose each chosen owner can retain two marks including every position used in a pair demand. Require the opposite spokes of all retained positions to be pairwise distinct. Then $\tau(G)\le 2k+m$. In particular, choosing every exceptional owner gives Tuza's inequality under these hypotheses. Neither the number of demands nor the number of occurrences of a label is bounded.

A **slot** is a retained position, specified before making the random cut. It gives a potential request on one edge of a packed face. Each slot makes a request only for certain outcomes of the cut. Unretained spokes may repeat or be unused.

**How the proof fits together.** Each owner participating in pair demands either uses just one position in them, called its preferred position, or uses two positions with a common connector by the [second exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#integral-assignment-and-savings). Call these owners uniform and nonuniform, respectively.

1. [The exchange in Lemma 1](isolated.md#1-nonuniform-owners-form-an-independent-set) shows that two nonuniform owners cannot meet in a pair demand, even without the retention hypothesis.
2. Use Section 1 below with all nonuniform owners treated as owners without a preferred position. The rule buys every uncut owner position and initially every preferred position. It covers the three-owner demands immediately. The remaining task is to recover the cost of the extra purchases. An owner without a preferred position has slack at least $7/48$. Each nonuniform owner assigns $7/96$ to each of its two pair demands.
3. For each label let $h$ be its number of preferred positions. If $h=0$, there is no demand to handle there. For $h>0$ with no nonuniform partners the calculation below applies unchanged. With nonuniform partners use [the single-position rule](isolated.md#3-a-saving-on-a-label-used-by-just-one-preferred-position) when $h=1$ and [the larger-label argument](blocks.md) when $h\ge2$. In all cases the savings and assigned slack total at least $7h/32$ in expectation. Compute duplicate savings before the single-position cancellations. Those cancellations remove requests only from labels with a single preferred position and preserve all selections at other labels under the same random priorities.
4. The total expected payment is at most $2k+m$. Each outcome gives a cover, so some outcome attains the bound.

## The basic case with only uniform participants

Use [the packing setup](README.md). There are $r$ chosen exceptional owners of type 3, $m$ other exceptional owners and packing size $k$. A position is marked when its opposite spoke is packed in a unit. A pair demand uses two chosen owner edges and an edge in the residual graph.

Suppose each participating owner has a single position used by all its pair demands. Call this its preferred position. Suppose each chosen owner can retain two marked positions, including its preferred position when present, so that no packed spoke is opposite two retained positions.

Then $\tau(G)\le2k+m$. This allows one unused spoke per chosen owner, arbitrarily large labels and all three-owner demands. Among the chosen owners, the only remaining pair pattern outside the first assumption is the [common-connector case](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#integral-assignment-and-savings) at an owner with two demands on two positions.

As in [the priority cut](priority.md), buy all positions with equal endpoint bits. Each split owner needs a spoke opposite a purchased position to cover its pages. If the purchased position is unmarked we can route its request through the preferred position instead. This works because we plan to buy almost every preferred position anyway. Two benefits offset the additional payments. Some preferred positions can be omitted when they cross the cut, and selected requests with the same label give duplicate payments.

## 1. Purchases and charges

Give the graph vertices independent fair bits. Buy all edges of the $m$ other exceptional owners and the equal-bit edges of each chosen owner. The latter cost $3r/2$ in expectation and cover every three-owner demand. A monochromatic owner and its pages need nothing more.

At an owner with no pair demand request the spoke opposite its unique equal-bit position when split and that position was retained. For the remaining split buy the opposite spoke separately. This costs $1/4$ in expectation above the initial purchases and the two retained positions each make a request with probability $1/4$.

Write an owner with a preferred position as $abx$, with preferred position $ab$ and second retained position $bx$. Buy $ab$ regardless of the bits, subject to the omissions below. The additional expected cost is $1/2$. At this owner do the following.

* If $bx$ is the unique equal-bit position, request the spoke opposite $bx$. In this event $ab$ is eligible for omission.
* In all other splits request the spoke opposite $ab$. In particular this includes a split whose only equal-bit position is $ax$.

The preferred request occurs exactly when $b,x$ have different bits. Its probability is $1/2$. The request at $bx$ has probability $1/4$. The owner has a purchased position and its opposite spoke in every split, even if an eligible omission is made.

Cover all units and requests as in [the previous cut](checkpoint.md#the-cut-cover), with an extra charge of one per packed face with more than one request. By the [first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange), every preferred request is at a four-clique and opposite its shared label edge. When at most two requests occur there and at least one is preferred, select one of the preferred requests uniformly. Use independent choices in different units. Buy its spoke and label and add the other requested spoke, if any. If all three edges are requested buy the packed face.

Within each packed face the requests on different edges are independent. Indeed, as in [the independence proof](checkpoint.md#the-cut-cover), conditional on the face bits the requesting owners have disjoint pairs of outside vertices. Each ordinary request prescribes both outside bits, whereas a preferred request prescribes just one. The conditional probabilities stay fixed.

Allocate charge $1/6$ to each preferred slot and $5/96$ to any other retained slot. This covers the expected charge per face. For three slots with $j=0,1,2,3$ preferred slots, the probabilities of at least two requests are respectively $5/32,1/4,3/8,1/2$, at most the corresponding allocations. With two slots the three probabilities are $1/16,1/8,1/4$, again within the allocations. With fewer slots the charge is zero.

A chosen owner without a preferred position thus costs above the unit budget at most $3/2+1/4+10/96<2$ in expectation. A chosen owner with a preferred position costs at most $3/2+1/2+1/6+5/96=2+7/32$. It remains to recover $7/32$ per preferred position.

## 2. Independence at a common label

Fix a label on $h$ preferred positions. Index these by $i$ and use $a_i,b_i,x_i$ as above. Write $t_i$ for the tip at this owner. The units containing $x_it_i$ all share the label edge $pq$. They are distinct because each unit has just one edge opposite $pq$ and the retained spokes are distinct.

The vertices $x_i$ are distinct, and no $x_j$ for $j\ne i$ lies in any chosen owner with a retained request slot in the unit $U_i$ containing $x_it_i$. Indeed such an owner contains a vertex $y$ in the packed face of $U_i$. The vertex $x_j$ lies outside $U_i$, since distinct units already share $pq$. If $y$ is $p$ or $q$, its edge to $x_j$ lies in the residual graph and cannot be an exceptional owner's edge. Otherwise $yx_j$ would have both $p,q$ as common neighbors in the residual graph, contrary to the [unique tip property](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md).

Consequently, conditionally on all bits except those at $x_1,\ldots,x_h$, the preferred requests at this label are independent fair events. Their random index set $S$ has the uniform distribution on subsets. Furthermore, for any $i\in S$, conditioning on the whole set $S$ gives the same local request distribution in $U_i$ as just conditioning on the preferred request at $i$. To see this, first expose all bits other than $x_j$ for $j\ne i$. This determines all requests at $U_i$, and each assignment of the other $h-1$ request indicators still has probability $2^{1-h}$.

## 3. Duplicate savings

Let $T$ count selections at this label. Their duplicate savings are at least $(T-1)_+$. Given the request set $S$, each $i\in S$ is selected with probability at least $1/2$. In fact, the two other requests at $U_i$ are independent and each occurs with probability at most $1/2$, by Sections 1 and 2. If neither occurs, select $i$. If one occurs, select $i$ with probability at least $1/2$. Thus even when both probabilities equal $1/2$, the selection probability is at least $1/4+(1/2)(1/2)=1/2$.

This proves a conditional saving of at least $(|S|/2-1)_+$. For $|S|=2$ we can improve this zero bound to $1/8$. Each of the two relevant units has probability at most $1/4$ of receiving both other requests. With probability at least $1/2$ neither does. Given the actual requests on this event the independent local tie choices select both with probability at least $1/4$.

Since $|S|$ has the binomial distribution with parameters $h,1/2$, the resulting expected duplicate saving is at least

$$
D_h=\frac h4-1+2^{-h}\left(1+\frac h2+\frac18\binom h2\right).
$$

The first two corrections inside the parentheses replace negative bounds at sizes zero and one by zero. The last is the size-two improvement.

## 4. Omitting a preferred position

At each label omit just one eligible position when one exists. Every pair demand contains two preferred positions of the same label, so at least one remains purchased.

The preferred edges at a label form a simple $h$-edge graph $F$ on the vertices $a_i,b_i$. Conditional on their bits, let $C$ be the number of crossing edges. Each crossing edge is eligible exactly when the bit at $x_i$ equals the bit at $b_i$. These are independent fair events by Section 2. Thus the expected number of omissions at this label equals

$$
M(F)=1-\mathbb E[2^{-C}].
$$

We give the elementary bounds

| $h$ | 1 | 2 | 3 | 4 | $\ge5$ |
| --- | --- | --- | --- | --- | --- |
| Lower bound on $M(F)$ | $1/4$ | $7/16$ | $9/16$ | $43/64$ | $95/128$ |

The quantity is nondecreasing when edges are added, so for the last column take just five edges. In a forest, crossing indicators are independent fair bits by exposing vertices from roots to children. Thus $1-M(F)=(3/4)^h$ there.

If the graph has one independent cycle of length $d$, the crossing indicators on that cycle are uniform subject to even parity. Tree edges still contribute independent indicators. This gives

$$
1-M(F)=(3/4)^h+(1/4)^d(3/4)^{h-d},
$$

which is largest at $d=3$. With at most five edges the only simple graph with two or more independent cycles, ignoring isolates, is a four-clique missing one edge. Indeed disjoint cyclic components would need six edges, and a connected component with at least two independent cycles must have at most four vertices in this range. On the four-clique minus one edge, the 16 vertex assignments have $0,2,3,4$ crossings with multiplicities $2,4,8,2$, respectively. This gives $M(F)=95/128$. These computations give the table.

## 5. Budget

The needed omission contribution $7h/32-D_h$ equals

$$
1-h/32-2^{-h}\left(1+h/2+\binom h2/8\right).
$$

For $h=1,\ldots,8$ it is respectively $7/32,13/32,35/64,41/64,89/128,369/512,743/1024,367/512$, each below its column of the table. For $h\ge9$ it is at most $1-9/32<95/128$.

Thus $D_h+M(F)\ge7h/32$ in each label. Distinct labels give savings on different edges. All omitted positions belong to exceptional owners, so these savings are separate from the duplicate savings inside the units. The resulting expected cover size is at most $2k+m$. No restrictions on the sizes of labels carrying auxiliary arrows enter this argument.
