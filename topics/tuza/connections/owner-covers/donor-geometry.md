# Two marks with arbitrary pair demands

Partial result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. See the [geometry review](donor-geometry-review.md) and [budget audit](donor-recount.md). No formal verification.

**Two-mark theorem.** In the [maximum packing setup](README.md#setup), choose any $r$ type 3 exceptional owners, leaving $m$ other exceptional owners. If each chosen owner has at least two marked positions (opposite packed spokes in units), then $\tau(G)\le 2k+m$. We place no restrictions on the pair demands or on how often positions use the same packed spoke.

We extend the [uniform cut](uniform.md) and use the [two-demand bound](two-units.md) with [the review repairs](two-units-review.md) and the [orientation theorem](oriented.md). The first obstacle is a nonuniform owner. Its two demanded positions call for competing purchases, each needed by a different neighbor. We can often redirect a single unit of expenditure toward the more useful position. The second obstacle is repeated spokes. Even when several owners make the same request we pay for that spoke only once. At different units, paying for a common opposite edge may also give a duplicate saving. To make these gains work together we prepay some labels at random. The proof below gives the geometry and probability estimates. The [budget calculation](donor-budget.md) completes the proof.

## 1. Roles and geometry

A **slot** is a packed edge in a unit. Keep two marked positions of each chosen owner, always including any required in pair demands. A position uses the slot opposite it in the owner's four-clique with its tip. Call a chosen owner incident with pair demands at only one position **uniform**, and that position $H$. A chosen owner incident at more than one position is **nonuniform**. By the [pair proof](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md) and [nonuniform independence](isolated.md), it has exactly two demanded positions $A,B$, with one demand each to distinct uniform neighbors through the same connector. We call $A,B$ donor positions. For every owner let $P$ be its third position. For uniform owners denote the second marked position by $Q$.

A slot is **distinguished** if it carries any $H,A,B$. Each such slot lies in a four-clique unit with a shared opposite edge, its **label**. The slots of each pair demand have the same label in distinct units. Let $s$ count the distinguished slots of a label and let $h$ count the distinguished slots on one face. A label has one slot per participating unit, so $s\ge2$. On one packed face the labels of distinct distinguished slots are distinct.

**Lemma 1.** A uniform owner has degree at most $s-1$. If its $H$ uses a face with $h\ge2$, its degree is at most two. When $h=3$ at least one slot has no $H$ of degree two.

**Proof.** The argument of [Lemma 1 for uniform pairs](uniform.md#2-geometry-at-a-preferred-position) uses only the chosen pair at each neighbor. Thus it also applies when some neighbors are nonuniform. In particular, in the notation $X=abx$ with tip $t$, the other owners at the demands on $ab$ use different slots opposite the label of $xt$. Their exterior terminals $d$ and their private vertices $f$ are all distinct and outside the face and every other requesting owner there. Here and below, an exterior terminal or exterior vertex of a position means an endpoint of that position. The private vertex is the remaining owner vertex.

For the second assertion take any other distinguished slot, with any one demand there. We justify using the two-demand proof even when this comparison demand comes from a nonuniform $T$. Use its notation $X=sax$, $T=rby$, tips $t,u$ and demand $rbe$ at $T$, with connector $be$. In [the initial separations](three.md#1-the-exchange), first $d\notin\lbrace r,b\rbrace$ uses only uniformity at $X$. To check $e\notin\lbrace s,a\rbrace$, suppose $e$ were such a root.

* If $x=y$, the edges $xe,xb$ and connector $eb$ give a second demanded position at $X$.
* If $x=u$, then $b$ is an extra common residual neighbor on the owner edge $xe$, since $b$ lies outside the common face.
* Otherwise $x$ is a label endpoint at the comparison slot. The partner of $T$ has tip $k$ in the unit sharing this label. Now $k$ is an extra common residual neighbor on $xe$.

For unequal tips, the exclusion of residual edges joining the two root pairs uses uniformity only when $x=y$, where it is enough that $X$ is uniform. The other cases use uniqueness, including the interchanged argument when $t=y$. The absence of $du$ when $u=x$ uses uniformity at $X$. All other steps of the two-demand proof use the single fixed demand at $T$ and the owner and unit geometry. This proves the second assertion. If all three slots have some $H$ of degree two, select one per slot and apply the orientation theorem to these three uniform owners. This is impossible. $\square$

We will condition on the face bits and on the pattern at a uniform owner. Lemma 1 and the opposite-face observation in its proof ensure that the other two bits at each partner remain independent fair bits even after conditioning on the initial request patterns of all other occurrences at the same packed face. We also need independence in the other direction.

**Lemma 2.** Write

$$
Y=abx,\qquad Z=bdz,\qquad W=azg
$$

for a nonuniform owner $Z$, its two neighbors $Y,W$ and their common connector $ad$. The tips are $t,v,k$ respectively and $A=bd,B=zd$. Conditional on the bits at the packed face receiving $A$, the bits of $Y,Z,W$ outside that face are disjoint from the exterior bits of every other request there. The analogous assertion holds at $B$.

**Proof.** Let $U=xtpq$ and $V=zvpq$ be the four-clique units receiving $ab,bd$. Here $p,q$ are the label endpoints. The terminals $a,b,d$ are outside both units by the usual shared-label observation. The vertices $b,d$ cannot occur in any other request at $V$ by [disjointness at a packed face](checkpoint.md#the-cut-cover). No private vertex of $U$ such as $x$ can be an exterior vertex in any request at $V$. Indeed its owner edge to the face would either be residual or have the two distinct common residual neighbors $p,q$.

The vertex $a$ has no residual neighbor in $V$. Its edge to $z$ belongs to $W$. An edge to $v$ would give a second common neighbor on $ab$, and one to $p$ or $q$ would do so on $ax$. Therefore $k$ lies outside $V$ since $ka$ is residual. The vertex $g$ lies outside $V$ since $gz$ belongs to $W$. A residual neighbor of $g$ in $V$ would be a common neighbor on $gz$ and thus $k$, impossible. This excludes both $a,g$ from other requests since every exterior vertex has its owner's tip in the face. Finally the vertices $a,b,d,z,x,g$ are distinct by edge-disjointness of the owners and their specified pairwise intersections. $\square$

## 2. The random requests

Use fair independent vertex bits and independent continuous uniform ranks on the uniform owners. Buy all three edges for each of the $m$ other exceptional owners and all uncut positions at the chosen owners. This hits all three-owner demands. Prepay each label of a distinguished slot independently using a probability $\rho_s$ that depends on its size $s$. In particular $\rho_s=1$ for $s\ge7$. On a face with $h=1$ and $s\ge7$, always buy the distinguished slot. Fix all its $H$ owners by buying $H$ in addition to their uncut positions. They make no requests. Still treat them as virtual participants in the tests below.

Use the [ordinary rule](uniform.md#3-requests-and-two-kinds-of-omissions) for owners with no demands, and initially also at nonuniform owners. An owner with all bits alike has already bought all positions. At a split request the spoke opposite the sole uncut position if retained, and otherwise buy the spoke opposite $P$ separately. A nonfixed uniform owner also buys $H$ and initially requests its spoke at $H$ and $P$ splits, or the spoke opposite $Q$ at a $Q$ split.

For each nonuniform $Z$ as in Lemma 2, modify its $P$ split when both neighboring $H$ positions cross. At a $P$ split, $b,z$ have the same bit, so both positions cross or neither does. In the crossing case both neighbors have a $Q$ or $P$ split.

* For two $Q$ splits, buy $A,B$ in place of the separate spoke opposite $P$. This costs one extra.
* For one $Q$ split, buy the donor position on that side instead of the separate spoke. Add a **late request** for its opposite spoke.
* Otherwise make no change.

This never alters the initial requests. Each of the first event and the two specified late requests has probability $1/32$, by the $P$ split probability $1/4$, crossing probability $1/2$ and the four equally likely choices of the bits at $x,g$. Lemma 2 shows that conditioning on any such event leaves all other initial request patterns at the receiving face independent with the original probabilities.

Apply the uniform omission and cancellation rules to nonfixed owners, using just their uniform neighbors in the rank tests. In addition, for a $Q$ omission require at each nonuniform neighbor that its incident donor is uncut or that it splits at $P$. For a $P$ cancellation require every incident donor uncut. These additional tests guarantee payment at the other end. In the first test a $P$ split at the donor sees both neighboring $H$ crossing, so the incident donor position is indeed bought. As before, an omitted $H$ at a $Q$ split saves one. A $P$ cancellation omits $H$, drops that request and buys the spoke opposite $P$ separately at zero net cost before unit charges. All owner pages remain covered.

For $f$ uniform and $l$ nonuniform neighbors the event probabilities are

$$
M_f (3/4)^l,\qquad K_f 2^{-l},\qquad
M_f=\frac{1-(3/4)^{f+1}}{f+1},\qquad K_f=\frac{(3/4)^{f+1}-(1/2)^{f+1}}{f+1}.
$$

Indeed a donor passes the two tests with probabilities $3/4,1/2$. Lemma 1 supplies independence including the rank factors exactly as in the uniform rule. As there, the joint probability of cancellation and any specified pattern of other initial requests in the same packed face is the product.

## 3. Face charges and late requests

Use counts $g_i,z_i,o_i$ of $H$, donor and ordinary positions at slot $i$, respectively. Ordinary positions include the $Q$ positions. Exclude fixed owners from every request count, even their $Q$ positions on other faces. Keep their $H$ positions in the structural counts $s,h$ and their virtual ranks and split types in the neighbor tests. Put

$$
F_i=2^{-g_i}(3/4)^{z_i+o_i},\qquad S_i=(3/4)^{g_i+z_i+o_i}.
$$

Thus $F_i$ is the probability of no initial request, $S_i$ that of no **stable request**, meaning a request with its own position the sole uncut edge. All these patterns factor across the packed face by disjointness. A stable request survives all cancellations.

Let $J$ be the prepaid distinguished slots on this face. Apply the [unit charges](uniform.md#4-charges-at-a-packed-face) after cancellations and **before** late requests. Use the [improved cancellation credit](oriented.md#7-consequence-for-all-uniform-pairs-with-two-marks) and replace the cancellation probability by $K_f2^{-l}$. Donors are ordinary in these formulas. When $J$ is empty and one or two slots are active, choose a distinguished active slot in preference to any ordinary-only slot, with fair independent ties among distinguished slots. With three active slots buy the packed triangle and select no label. A face with $h=1,s\ge7$ always buys the distinguished slot and has the single-slot charge in the uniform proof.

Handle late requests last. Preserve all selected labels. Pay at most one per late request whose slot has no stable request, since any other is already bought. With $b,c$ the other slots at this face, charge the following upper bound in expectation **per donor occurrence** at $i$ conditional on the prepayment pattern.

$$
\frac{S_i}{24}
\begin{cases}
1-F_bF_c/2,&J=\varnothing,\\
1,&J\ne\varnothing,\ i\notin J,\\
1-\prod_{j\in J\setminus\lbrace i\rbrace} F_j / |J|,&i\in J.
\end{cases}
$$

The late request has probability $1/32$. Given this event, the probability of no stable request in its slot is $4S_i/3$. Lemma 2 gives the initial inactivity products at the other slots independently.

For the first discount, if both other slots initially had no requests, the cost is at most half per discounted occurrence. When exactly one distinct slot qualifies for this discount there is no extra cost at the qualifying slot. It was already covered if still active, or we can choose it for free since no label was selected. When at least two slots get a discount this way, all initial requests on the face were absent, so the packed triangle suffices for one extra. Any nondiscounted purchases retain their full allowance.

For the last discount, a prepaid slot receives the rebate only if all other prepaid slots initially had no requests. If just one distinct slot qualifies, either that slot survives as active or we may choose it as the free prepaid slot. If more than one distinct slot qualifies then all prepaid slots were initially inactive. We can buy one of the requested prepaid slots for free and the others for at most one each. This gives the stated rebate even with repetitions, since at most $|J|$ distinct slots qualify. No nonprepaid selected labels were counted on this face.

## 4. Joint selections at arbitrary distinguished slots of one label

Fix a label with $\rho_s<1$ and condition on its not having been prepaid. For a distinguished slot $i$ with this label, denote its two competitors by $b,c$. Put

$$
L_i=\max\left(\frac{F_b+F_c}{2},\ F_b\mathbf{1}_{c\text{ not distinguished}},\ F_c\mathbf{1}_{b\text{ not distinguished}}\right),\qquad
x_i=(1-S_i)L_i\prod_{j\in\lbrace b,c\rbrace}(1-\rho_{s_j}),
$$

taking $\rho=0$ for nondistinguished slots. If there is a stable request at $i$ and neither competitor was prepaid, the conditional chance of selection given the initial requests and cancellations is at least half the number of initially inactive competitors. We may alternatively use the indicator of initial inactivity at $b$ if $c$ is not distinguished, and similarly after interchanging $b,c$. Choose in advance the rule attaining the largest mean $L_i$.

**Lemma 3.** Any two distinct distinguished slots $i,j$ at this label are both selected with conditional probability at least $x_i x_j$. A pair demand between them is unnecessary. All stable occurrences in each slot count.

**Proof.** Their units $U,V$ share the label $pq$. Other labels on the two faces differ, since each contains a private vertex of its own unit. Thus the absence of other prepayments supplies just the product of the two prepayment factors. By the selection rules and independent tie choices, it suffices to show that having stable requests at both primary slots $i,j$ and initial inactivity at one specified competitor of each has probability at least the product of the four separate probabilities.

We check how the exterior pairs of positions on the two faces can intersect. Every exterior vertex is outside both units by the shared-label argument of Lemma 2. The exterior pairs are disjoint within a face.

* A primary position cannot share an exterior vertex $w$ with a competitor at the opposite face. If the competitor has tip $p$ or $q$, the primary owner's edge joining its face vertex to $w$ would have this extra common residual neighbor. If the competitor uses $p$ or $q$ as its face vertex, the primary tip is an extra common neighbor on that competitor's edge to $w$.
* The overlaps between competitors at the two specified slots form disjoint pairs of positions, sharing one vertex each. This is [the competitor argument](uniform.md#6-joint-selections-at-two-neighboring-owners). In brief, an overlap forces the same label endpoint as both tips. A repeated overlap with one position across both exterior vertices repeats an owner edge or gives a three-owner demand with equal tips, impossible by [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md).
* The primary overlaps also form disjoint pairs. Otherwise an exterior pair $ab$ at $U$ is split across two occurrences at the opposite slot $yv$ in $V$. If both have the same face vertex, say $y$, then $aby$ is a three-owner demand with two equal tips, again impossible. With opposite orientations suppose their owner edges are $ay,bv$ respectively. Then $by$ is residual. The triangle $aby$ is a pair demand, forcing the same label $pq$ at $ab,ay$. But the owner on $ay$ already uses the label $pq$ at its exterior pair. Different positions of one owner have different labels, a contradiction.

Write all bits as fair signs. Condition on the signs of the two units. For an overlapping pair with common exterior vertex of sign $W$ and face vertex signs $Y,Z$, average first over the private exterior bit of each occurrence. The conditional probability of no stable request at the first primary occurrence has the form $a_0+a_1WY$ with $a_0=3/4$, $a_1=1/4$. The probability of no initial request at a competitor has the same form for donor or ordinary occurrences. For $H$ it is $(1+WY)/2$ or $1/2$ depending on which exterior sign determines its request. With coefficients $b_0,b_1$ at the second occurrence, averaging over $W$ gives

$$
a_0 b_0+a_1 b_1 YZ .
$$

All coefficients are nonnegative. The remaining unmatched positions contribute their constant probabilities.

Thus conditional on unit signs the probability of no stable request in either primary slot is a polynomial in those signs with nonnegative coefficients and constant contribution $S_i S_j$. Inclusion-exclusion shows the probability of at least one stable request **in each** has constant contribution $(1-S_i)(1-S_j)$ and nonnegative remaining coefficients. The probability that both specified competitors are initially inactive has constant contribution equal to the product of their $F$ values and nonnegative remaining coefficients too. The exterior signs in these two calculations are disjoint, so multiply these polynomials. Averaging over the unit signs gives every monomial expectation zero or one. Keeping the product of the constants proves the desired lower bound. $\square$

For $s$ slots let $T$ count the selected slots at this label. The duplicate savings $(T-1)_+$ are at least $2\binom T2/s$. Lemma 3 and the square $(\sum_i x_i-st)^2\ge0$ therefore give expected conditional savings at least

$$
\frac2s\sum_{i<j}x_i x_j\ \ge\ \sum_i\left(2t x_i-t^2-\frac{x_i^2}{s}\right).
$$

Each term must be multiplied by $1-\rho_s$ for its unconditional contribution. We can replace each $x_i$ with a lower nonnegative value before applying the square inequality. This concludes the geometric and probabilistic arguments.
