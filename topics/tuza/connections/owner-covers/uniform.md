# Arbitrary repeated spokes with uniform pair demands

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](uniform-review.md). No Lean or Rocq verification.

We first prove a cover estimate under local degree assumptions. Sections 2–7 give the probabilistic argument used in [the final result](oriented.md#7-consequence-for-all-uniform-pairs-with-two-marks), which removes the two extra degree assumptions below.

## 1. Result and strategy

Use [the packing setup](README.md#setup). Fix a maximum packing of size $k$. Choose $r$ exceptional owners of type 3, leaving $m$ other exceptional owners. Suppose every chosen owner has at least two marked positions and every chosen owner participating in a pair demand is uniform, meaning that only one of its three positions occurs in pair demands. This position is preferred. We call a uniform participant a preferred owner and refer to the owners paired with it as its neighbors. We count all pair demands before choosing covers. There are no restrictions on the number of pair demands, three-owner demands or occurrences of one packed spoke.

**Theorem.** If all units are four-cliques, then $\tau(G)\le 2k+m$.

The same conclusion holds with arbitrary units under the following two degree hypotheses. Call a packed edge of a unit a slot, and say that it carries every position opposite it. A preferred slot carries at least one preferred position. Count the preferred slots on each packed face, giving a number $h\le3$. Every preferred owner using a face with $h=2$ must have at most two pair demands, and every one using a face with $h=3$ must have exactly one. No degree hypothesis is needed at $h=1$. Here and below, an owner uses a face in this classification if its **preferred** slot belongs to that face.

These degree hypotheses follow for four-clique units. For distinct tips use [the degree-one exchange](single.md). At $h=3$, each owner can be compared with a second owner whose preferred spoke misses the first tip. The two tips then differ, so the first owner has degree one. For equal tips $t=u$, the bound three in [the four-clique argument](three.md) improves to two. Its source $N$ contains $t$, so it cannot consume any request $wz$ since $zt$ is absent. If it contains neither root, it cannot even share an edge with a request unit. Indeed $t$ and that unit's root $w$ would lie in the private parts, despite the edge $wt$. If it contains a root the argument already excludes opposite-edge conflicts. An unused prescribed edge $rt$ does not matter either because request units miss $t$. The exclusion of simultaneous side conflicts in that argument still uses all three sources. Only after this exclusion can we remove $N$ from the final count.

The proof combines two uses of the [redirected cut](redirect.md). A label appearing at four or more distinct preferred slots is cheap enough to buy in advance. Then the units using it can cover requests at a reduced cost. At smaller labels we exploit the independence of requests in each face. We cancel certain requests when this leaves every pair demand covered, reducing the number of units charging an extra edge. For the few tight combinations, we show that requests at two units meeting a shared label have a useful probability of both buying that label. The last arithmetic step is a finite inequality on three slots, checked over exact fractions.

## 2. Geometry at a preferred position

By the [first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md), the preferred slots for the two positions in any pair demand belong to distinct four-clique units. They have the same shared edge opposite them, called their label. In particular every preferred slot has a single label, even if it carries many preferred positions. Let $s$ denote the number of preferred slots with a given label. At one unit there is only one edge opposite a label, so these are $s$ distinct units.

**Lemma 1.** The pair degree $d$ of any preferred owner on this label is at most $s-1$. With independent fair bits on the graph vertices, fix the bits of the owner, its preferred face and all other owners making potential initial requests there. The two remaining vertices of each neighbor have independent fair bits, also independent across the neighbors.

**Proof.** Write $X=abx$ with preferred position $ab$ and tip $t$. Let $U$ contain the preferred slot $xt$, with label $pq$. A demand $abd$ (here $d$ denotes a vertex only) has a partner $Y$ on $ad$ or $bd$ with private vertex $f$ and tip $v$ in another unit $V$ with vertices $f,v,p,q$. Its outside pair $ad$ or $bd$ lies outside every unit of this label. Indeed an owner edge between private vertices of different such units would have both $p,q$ as common residual neighbors, whereas an edge to $p$ or $q$ inside a unit is residual.

We use [disjointness of outside pairs at a packed face](checkpoint.md#the-cut-cover) without excluding pair demands. If two requesting owners shared an exterior vertex, their vertices on the face would differ by edge-disjointness. Distinct tips on the face would form a residual triangle with the exterior vertex on a packed edge belonging only to the original unit. Equal tips would give a pair demand between the two owners, forbidden for equal tips by the first exchange. Thus the outside pairs are disjoint even with repeated spokes.

Consequently two partners on one slot would have to use different endpoints of $ab$, say $ad,be$, with connectors $bd,ae$. If both have private vertex $f$, the triangle $fbd$ gives a pair demand between owners of equal tip, which is impossible. If the second has private vertex $v$, then $d$ is a common residual neighbor on its owner edge $bv$, distinct from its tip $f$, again impossible. This proves the degree bound.

The new vertices $d$ in the demands are distinct. A repeated one would either give the same triangle or require an owner's edge to be a residual connector. All private vertices $f$ are distinct by the degree argument. They are disjoint from all the outside pairs. None occurs in an owner requesting at the face of $U$, by the same shared-label observation. Also none of the new vertices $d$ occurs at that face or in the other requesting owners there, by [opposite-face independence](isolated.md#2-independence-at-the-opposite-face). Here is why this last step needs no distinctness assumption. Suppose $Y$ uses $ad$, so $bd$ is residual. Another requesting owner through $d$ would have a vertex on the face of $U$ and its tip on that same face. An edge from $d$ to $x$ in that owner would give the demand $bdx$ at the nonpreferred position $bx$ of $X$. An owner edge $dt$ would force the exterior vertex $b$ as tip. An owner edge to $p$ or $q$ would force $v$ as tip, again exterior to $U$. Exchanging $a,b$ gives the other orientation. The remaining pairs of bits at the neighbors of $X$ are therefore disjoint from each other and from the conditioned bits.

## 3. Requests and two kinds of omissions

Prepay the labels with $s\ge4$, buying each such edge once. At a face with a single preferred slot whose label has $s\ge7$, **fix** all its preferred owners. Buy the preferred position and its opposite spoke outright, the latter being counted in the unit cost. These owners need no other requests.

Give the vertices independent fair bits. Cover the $m$ other exceptional owners by their three edges each. At every chosen owner, including the fixed ones, buy each position whose endpoints have equal bits. These uncut edges hit every three-owner demand. At all preferred owners also buy the preferred position $H$, subject to omissions below. Counting the uncut positions and $H$ once gives expected cost two per preferred owner.

Call an owner split when its three bits are not all equal. A split owner has one uncut position. At each chosen owner with no preferred position retain two marks. For a split owner request the spoke opposite the sole uncut position if it is retained. Otherwise buy its opposite spoke separately. This gives two ordinary requests, each with probability $1/4$, and expected cost $3/2+1/4$ outside the unit costs.

At each preferred owner that is not fixed, write $Q$ for a second marked position and $P$ for the remaining position. On a split request the spoke opposite $Q$ when $Q$ is uncut, otherwise the spoke opposite $H$. This ordinary request at $Q$ has probability $1/4$ and the preferred request at $H$ has probability $1/2$. In the notation $X=abx,H=ab,Q=bx$, the latter occurs exactly when $b,x$ have different bits. A monochromatic owner has all its positions paid and needs no request.

Give each preferred owner an independent uniform rank in $[0,1]$, independent of the bits. Resolve ties by a fixed order. They have probability zero. Classify all split preferred owners by their sole uncut position $H,Q,P$, even using virtual marks and ranks at fixed owners. Apply these rules only to nonfixed owners.

* Omit $H$ at a $Q$ split if it has smallest rank among itself and its neighbors with a $Q$ split.
* At a $P$ split with no neighbor having a $Q$ split, omit $H$ if its rank is smallest among itself and its neighbors with a $P$ split. Also cancel its preferred request and buy the spoke opposite $P$ separately.

Two adjacent $Q$ omissions or two adjacent $P$ cancellations would give contradictory strict rank comparisons. A $Q$ split at one end prevents a $P$ cancellation at the other, so every pair demand retains a purchased position. All owner pages are still covered by a bought position and its opposite spoke, or by the whole owner. A $Q$ omission saves one. A $P$ cancellation has no immediate net cost but can save a unit charge.

At degree $d$ the probabilities of the two events are respectively

$$
M_d=\frac{1-(3/4)^{d+1}}{d+1},\qquad
K_d=\frac{(3/4)^{d+1}-(1/2)^{d+1}}{d+1}.
$$

Indeed by Lemma 1, conditional on the owner's bits and rank $z$, each neighbor passes the respective test independently with probability $1-z/4$ or $3/4-z/4$. Raise each probability to the power $d$ and integrate against $dz/4$. Both probabilities are nonincreasing with $d$.

## 4. Charges at a packed face

At a preferred slot with fixed owners, we will use the special single-slot formula below. Elsewhere write $g_i,o_i$ for the numbers of initial preferred and ordinary request positions at slot $i$ of the face. Ignore all positions with no request mechanism, in particular those of fixed owners. Conditional on the face bits, all initial requests are independent, even with repetitions, by disjointness of outside pairs. A request fixes either one or both outside bits. Hence the initial inactivity probability of slot $i$ is

$$
F_i=2^{-g_i}(3/4)^{o_i}.
$$

Call a slot active if at least one of its positions makes a request. Apply the following purchases to the active slots **after** cancellations.

**No prepaid preferred slot on the face.** Charge one above the budget of two per packed face when at least two slots are active, using [the usual unit covers](checkpoint.md#the-cut-cover). In a four-clique with no active slot buy any opposite pair. With one or two active slots, select one of those slots uniformly, independently across units conditional on the requests and cancellations. Buy its spoke and opposite edge, adding the other requested spoke if needed. With three active slots buy the packed triangle. Put $u_i=1-F_i$. The expected charge before cancellations is

$$
C=u_1u_2+u_2u_3+u_3u_1-2u_1u_2u_3 .
$$

**A nonempty set $J$ of prepaid preferred slots.** Only four-clique units occur. Let $a$ count active slots. Buy one spoke with a prepaid label, preferring an active one, and all other active spokes. That spoke and its prepaid opposite label cover the unit. The charge above two equals $a-2$ if some prepaid slot is active, and $a-1$ otherwise. Before cancellations the expected charge is

$$
C=1-\sum_i F_i+\prod_{i\in J}F_i .
$$

These purchases can count a label already bought elsewhere again. That overcount is harmless. We will only claim specific duplicate savings in the first case.

**Single preferred slot, prepaid.** Always buy the preferred spoke. Its opposite label has already been paid for. Each other slot adds $1-(3/4)^o$ in expectation for its $o$ ordinary positions. This is the same formula as above but works also for fixed owners. We use no cancellation credit on this face.

## 5. Savings from cancellations

Outside the special single-prepaid-slot case of Section 4, consider a preferred position in slot $i$. The probability that it cancels and is the only original request at its slot is $2F_i K_d$. Indeed, conditioning on its own bits and the cancellation test leaves the other original requests in the face independent with their original probabilities by Lemma 1. Requiring inactivity of the other positions at its own slot contributes $2F_i$. The two other slots $b,c$ also retain their initial distributions.

If $J$ is empty, count this cancellation when exactly one of $b,c$ was active. Give it one credit, except that the credit is halved if the other active slot also had just one initial request and that request came from a preferred owner at a $P$ split. These are the only two cancellations that could claim the same saved charge. Conditional on our isolated cancellation, slot $b$ has just one such candidate and no other request with probability $g_b F_b/2$, since each candidate is at a $P$ split with probability $1/4$ and its own request probability is $1/2$. Thus the expected saving credited to this position is at least

$$
2F_i K_d\left(F_b+F_c-2F_b F_c-\frac{g_b+g_c}{4} F_b F_c\right).
$$

If $J$ is nonempty, an isolated cancellation outside $J$ always saves one by the charge formula. At a slot in $J$ give half a credit if another slot of $J$ was initially active. If all $a'$ initially active prepaid slots cease to be active, the charge decreases by $a'-1$ from these changes. This suffices for the half credits when $a'\ge2$. With $P_J=\prod_{j\in J}F_j$, the respective credits per preferred position are

$$
2F_iK_d\quad(i\notin J),\qquad
(F_i-P_J)K_d\quad(i\in J).
$$

In each case only the guarantee supplied by isolated cancellations has been used.

## 6. Joint selections at two neighboring owners

This section concerns labels with $s\le3$, where no prepayment has been made. They give a small extra margin for the tight cases in Section 7. For a preferred slot $i$ put

$$
p_i=\frac{F_b+F_c}{8}
$$

when its face has no prepaid slot, where $b,c$ are the two other slots. Set $p_i=0$ when any preferred slot on its face is prepaid. The definition does not require knowing which preferred position is considered when the slot has several.

**Lemma 2.** For any pair demand with preferred slots $i,j$ on such a label, the probability that both are selected in Section 4 is at least $p_i p_j$.

**Proof.** It suffices to consider two faces with no prepaid slot. Use the units $U,V$ and outside terminals $a,b,d$ of Lemma 1, say the preferred positions are $ab,ad$ and the private vertices are $x,f$. Consider the event that both preferred positions are the sole uncut position at their respective owners. Its probability is $1/16$, since $a,b,d$ must have the same bit and $x,f$ the opposite bit. Neither request can be canceled. Conditional on these bits and all initial requests, and even given the cancellations, the chance to select slot $i$ is at least half the number of initially inactive competitors among its other two slots. The same applies to $j$ with independent tie choices.

It remains to check that for one specified competitor slot at each face, conditional on the event just imposed, the probability that both competitor slots are initially inactive is at least the product of their individual inactivity probabilities. This check takes account of overlapping exterior vertices across the two faces.

1. Each owner in a competitor slot uses two exterior vertices outside both units, by the shared-label argument. Neither exterior vertex can be $a,b,d$, by the packed-face and opposite-face observations in Lemma 1, applied at both ends.
2. Suppose an exterior vertex $w$ occurs in competitors at both units. Neither of these owners can have its vertex on its packed face at a label endpoint, say $p$. Otherwise the other owner's tip is in $V$ and adjacent in $R$ to $w$. It cannot be $p$, since $wp$ is then an owner edge. So it is a common residual neighbor of $p,w$ and must equal the first owner's tip. But that tip is a private vertex of $U$, outside $V$. Thus the two owners both use private vertices of their respective units and their tips are label endpoints. These tips coincide, since otherwise $w$ and its first private vertex would have two common residual neighbors.
3. For each of the two specified competitor slots, all owners with such shared exterior vertices have the same private vertex on their face. Indeed that slot joins this vertex to a label endpoint, so the preceding step fixes the orientation. No one of these owners can share both exterior vertices with the specified opposite slot. Sharing both with one owner repeats a packed edge. Sharing them with different owners would give a triangle on those two exterior vertices and the private vertex of the opposite slot. Its three owners would have the same tip, impossible by [the equal-tip exclusion in localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md#all-tips-equal). Thus the overlapping requests form disjoint pairs, one shared vertex in each pair.

For a direct computation, represent the bits by signs $+1,-1$. Condition on the unit bits. For one such pair of requests, let $Y,Z$ be the signs at the two private vertices and $W$ the sign of the shared exterior vertex. After averaging the remaining exterior bit, the first request's probability of **not** occurring is of the form $a_0+a_1WY$ with $a_1\ge0$. For an ordinary request it is $3/4+WY/4$, since a request requires both exterior signs opposite to $Y$. For a preferred request it is $(1+WY)/2$ or the constant $1/2$, according to whether its comparison uses the shared vertex. The other probability has the form $b_0+b_1WZ$ with $b_1\ge0$. Averaging their product over $W$ gives $a_0 b_0+a_1 b_1YZ$.

All overlapping pairs use the same two private vertices, hence the same product $YZ$. Under the imposed primary event this product is identically one if the two vertices are $x,f$, and otherwise is a fair sign. The unshared exterior bits are independent across the remaining factors. On expanding the product of these expressions, all coefficients are nonnegative and every power of $YZ$ has nonnegative expectation. The constant term alone gives the product of the individual inactivity probabilities. This proves the required check.

Taking the four choices of competitor slots in the two faces, multiplying by the probability $1/16$ of the primary event, and dividing by four for the two tie choices gives the asserted bound.

### Allocating these duplicate purchases

For a label with $s\le3$, attach weight $1/(2g_i g_j)$ to each pair demand between its slots $i,j$. The total weight at slot $i$ is at most one since each of its $g_i$ owners has degree at most two. On any outcome with $T$ selected slots for that label, the weight on demands with both slots selected is at most $T/2$, and zero for $T<2$. It therefore never exceeds the duplicate savings $(T-1)_+$. This counts only repeated label purchases in Section 4.

Write $x_i=p_i/g_i$, $t_0=2/25$ and

$$
\phi(x)=t_0\min(t_0,x)-t_0^2/2.
$$

For $x,y\ge0$, $xy\ge\phi(x)+\phi(y)$. If both are at most $t_0$, this is $(x-t_0)(y-t_0)\ge0$. Raising either argument beyond $t_0$ cannot hurt. Thus Lemma 2 lets us allocate a credit $d\phi(x_i)/2$ to each preferred owner of degree $d$ on a nonprepaid label. Some credits are negative. The total remains a valid lower bound on the expected duplicate savings.

## 7. The local arithmetic

Allow $q=137/2000$ for each ordinary request position. A chosen owner without a preferred position has two such allowances and $7/4+2q<2$. A nonfixed preferred owner contributes one ordinary request position as well as its preferred position. Its base cost is two, so after funding the ordinary allowance it leaves $M_d-q$ for the preferred slot. We can add the cancellation credit of Section 5 and any duplicate credit of Section 6 to this balance.

At $h=1$ with a prepaid label on $s$ preferred slots, we obtain a net surplus of at least $1/s$. Indeed the excess of the activation probability of any other slot over its ordinary allowances is bounded by

$$
\max_{o\ge0}\left(1-(3/4)^o-qo\right)=1-(3/4)^5-5q,
$$

since the consecutive differences decrease and change sign there. By the single-slot rule in Section 4, this leaves a credit of at least $1-2(1-(3/4)^5-5q)=2043/12800$ before paying for the label. This exceeds $1/7$, covering all fixed owners. For $s=4,5,6$ add at least one preferred owner's $M_{s-1}-q>0$ by Lemma 1. Each resulting number exceeds $1/s$.

Here are the other cases. Write $j=|J|$. For $h=0$ use only ordinary allowances. For $h>0$ let $D=1$ if $h=3$, and $D=2$ otherwise. Every relevant degree is at most $D$ by the degree hypotheses or by Lemma 1 at $h=1$ and $s\le3$.

* Start each slot with $q o_i+(M_D-q)g_i$ and add the cancellation credits of Section 5 with $K_D$. For $h=0$ omit all preferred terms.
* For $j>0$, allow $1/4$ per prepaid slot to pay its share of the label, and subtract $t_0^2/2$ per nonprepaid preferred position to cover any negative credit in Section 6.
* For $j=0$ and $h=3$, use the same possible debit $t_0^2/2$ per preferred position. For $j=0$ and $h=1,2$, add $\phi(x_i)$ per preferred position. At degree two this is the exact allocated credit. At degree one the difference $M_1-M_2>t_0^2/2$ already covers any overestimate.

The resulting balance covers $C$ in every case. The [exact checker](uniform-check.py) verifies this inequality. To see why it is finite, let $n=\sum_i g_i$ and $o=\sum_i o_i$. Both expected charges are at most one, since a face requires at most three local purchases in the four-clique rules and receives at most one extra charge in the five-clique rules. All cancellation credits are nonnegative. It suffices to test arrays with

$$
qo+(M_2-q-t_0^2/2)n\le1+j/4 .
$$

The coefficients on the left are positive. The program orders slots by prepaid preferred, other preferred, and ordinary only, sorting within each class. It tests all counts within the displayed bound. The smallest slack for a face with preferred requests in this check is $562463/491520000$, at two nonprepaid preferred slots each also carrying one ordinary position and a third slot carrying three ordinary positions.

Every prepaid label is covered by its shares at its $s$ slots. The expected total cost is therefore at most

$$
2(k-r-m)+2r+3m=2k+m .
$$

Each triangle in $R$ lies in a covered unit. Every triangle using an edge of an unchosen exceptional owner meets the three edges purchased for that owner. For the remaining triangles, the positions and spokes protect the chosen owners and their pages, and the omission rules meet all pair demands. Every three-owner demand retains an uncut edge. Averaging proves the theorem.

## Reproduction

Use Python 3.10 or later with assertions enabled and no third-party dependencies. From this directory run

~~~sh
python3 -B uniform-check.py
~~~

Compare the output with [the recorded log](uniform-check.log). The first four lines check the single prepaid case. The remaining lines give the numbers of arrays checked and the minimum slack for each remaining face type. The finite check covers the local arithmetic. The structural and probability arguments are written proofs.
