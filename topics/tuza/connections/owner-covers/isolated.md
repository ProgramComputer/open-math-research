# Nonuniform owners and labels with a single preferred position

25 December 2026. [Reviewed arguments](isolated-review.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). No formal verification. Use the [priority notation](priority.md).

## 1. Nonuniform owners form an independent set

Fix the maximum packing and the chosen type 3 owners. A nonuniform owner participates in pair demands at two positions. By the [pair theorem](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#integral-assignment-and-savings), both demands use one connector. Each position at this owner occurs in at most one pair demand.

**Lemma 1.** A pair demand never joins two nonuniform owners. This does not require a hypothesis on repeated spokes.

**Proof.** Suppose it did. Use the notation of [the reciprocal exchange](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/two-cycle.md). Write the two owners as $X=sab$ and $Y=scd$, with tips $t,u$. The demand is $sac$ and the connector is $ac$. The other demands use $ab$ and $cd$, respectively, hence supply owners $W=cbg$ and $Z=adf$ on $cb,ad$. The vertices $s,a,b,c,d$ are distinct by edge-disjointness, so these are four different owners. In particular $W$ and $Z$ contain disjoint edges.

The original pair supplies the common opposite label of the two distinct packing units at $bt,du$. The pair on $acd$ supplies the shared label opposite $su,fv$, where $v$ is the tip of $Z$. The pair on $acb$ gives the shared label opposite $st,gw$, where $w$ is the tip of $W$. In each case the two spokes are packed in distinct four-clique units by the first pair exchange.

Now $sad$ and $scb$ are three-owner demands. The distinct-tip conclusion of [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) applies separately to each. Thus all the hypotheses of the exchange in the reciprocal proof are supplied directly, regardless of which localization witnesses were designated. In particular the four owners can be replaced by

$$
sad,\quad scb,\quad abt,\quad afv,\quad bgw
$$

while retaining the number of packed triangles in each unit. This contradicts maximality.

## 2. Independence at the opposite face

Here and below follow the [redirected cut](redirect.md), with uniform owners using a preferred position. A nonuniform owner uses the rule for an owner without a preferred position. Retain both of its pair positions. The opposite spokes of retained positions are required to be packed and pairwise distinct over all chosen owners.

**Lemma 2.** Let $X=abx$ be uniform with preferred position $ab$. In a demand $abd$ using the position $bd$ of $Y=bdz$, the connector is $ad$. No other chosen owner with a retained slot on the packed face of $X$'s preferred request can contain $d$. The same holds after swapping $a,b$.

**Proof.** With tips $t,v$ at $X,Y$, the first exchange gives units $U$ on $x,t,p,q$ and $V$ on $z,v,p,q$. The edge $pq$ is opposite the packed spokes $xt,zv$. The vertex $d$ is outside $U$. Indeed $d=x$ would repeat the owner edge $bx$, $d=t$ would put $bd$ in the residual graph, and $d=p,q$ would put $dz$ there.

Any other requesting owner through $d$ has a vertex $y$ on the packed face of $U$ and its tip in that face. If $y=x$, then $axd$ is a second pair demand at $X$ through a different position, impossible for a uniform owner. If $y=t$, the edge $dt$ has common neighbor $a$ in the residual graph. By uniqueness this would be the other owner's tip, but $a$ lies outside $U$. If $y=p$ or $q$, the common neighbor $v$ of $y,d$ in the residual graph would have to be its tip, again outside $U$. This proves the lemma.

## 3. A saving on a label used by just one preferred position

Let $h$ count uniform preferred positions at one label. Put $h=1$ and call its unique owner $X$. All its pair demands go to nonuniform owners by uniqueness and Lemma 1. Let $l\ge1$ count these demands. Their third vertices $d$ are distinct because two graph edges determine a triangle and each packed edge has one owner. Conditional on the bits at $X$, each partner edge is uncut independently with probability $1/2$. This is true even if the partners meet different endpoints of $X$'s preferred edge.

In the [redirected cut](redirect.md) the preferred position $H$ of $X$ is eligible for omission when the second retained position $Q$ is the sole uncut position. Omit $H$ then exactly when all partner edges are uncut. The expected saving is $2^{-l}/4$. This label contributes no duplicate saving among preferred positions.

For $l=1,2$ make a further change. If the third position $P$ is the sole uncut position and all partners are uncut, cancel the preferred request. Buy the opposite spoke of $P$ separately instead of buying the crossing position $H$. This costs the same before the unit charge, still covers all pages and meets every incident pair demand. The already purchased uncut positions continue to meet every three-owner demand. An eligible cancellation occurs with probability $2^{-l}/4$.

Use the original independent priorities at the faces, removing canceled requests before applying the rule. A surviving preferred request selected before the cancellations is still selected. This follows by using the same random order among preferred slots. Thus no duplicate savings at other labels are lost.

At a face with three slots, conditional on a particular cancellation, the two other **original** requests remain independent with their original probabilities in $\lbrace 1/4,1/2\rbrace$. Indeed Lemma 2 keeps all the partner vertices outside the face and outside every other owner at that face. Conditional on the face bits and $X$'s bits, the other owners' private pairs of bits are disjoint and fair by the [cut independence lemma](checkpoint.md#the-cut-cover). The probability of exactly one other original request is at least $3/8$. A cancellation in this event saves one unit of charge. At most two such cancellations can claim the same unit, so each can be credited with half a unit. Thus the expected credit per such slot is at least $3\cdot 2^{-l}/64$.

For a face with fewer slots this credit can be taken from the slack in the original allocation. Two preferred slots have allocation $1/3$ and charge probability $1/4$. One preferred and one ordinary slot have allocation $1/6+5/96$ and charge probability $1/8$. A lone preferred slot has allocation $1/6$ and no charge. In all cases the slack is at least $3/128$ per preferred slot present.

Each nonuniform owner has two incidences and slack at least $7/48$ under the ordinary rule in the redirected cut. Assign $7/96$ to each incidence. To meet the $7/32$ deficit at $X$ it suffices that

$$
2^{-l}/4+\mathbf{1}_{l\le2}\cdot 3\cdot 2^{-l}/64+7l/96\ge7/32 .
$$

For $l=1,2$ the margins are respectively $1/384$ and $1/768$. For $l\ge3$ the incidence credits alone suffice. No independence across labels is needed.
