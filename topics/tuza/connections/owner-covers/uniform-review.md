# Review of uniform pair demands with repeated spokes

25 December 2026. Independent agent-assisted mathematical review of [the proposed proof](uniform.md) and [its exact checker](uniform-check.py), original draft SHA-256 prefixes `ac98566ed62b` and `80b910210946`. No Lean or Rocq verification.

**Verdict.** The argument gives $\tau(G)\le 2k+m$ under the stated hypotheses. I found no missing case in the new proof. The supporting exchange now includes the [endpoint correction](single-review.md#edits). This is a partial result toward Tuza’s conjecture. For $m=0$ it gives the factor two in these packing classes. For $m>0$ the bound retains the additive $m$.

## Scope and dependencies

Fix one maximum packing of size $k$. Choose $r$ exceptional type 3 owners, leaving $m$ other exceptional owners. Count **all** triangles with one edge from each of two chosen owners and the remaining edge in $R$, before making purchases. Each chosen owner has at least two marks. Each participating owner has just one position among its pair demands. There is no condition on the number of three-owner demands. A preferred slot carries one or more such participating positions. The count $h$ on a packed face counts distinct preferred slots. At $h=2$ all owners preferring those slots must have pair degree at most two, and at $h=3$ at most one. No such degree restriction is required at $h=1$. These conditions suffice even with five-clique units. The proof that these degree assumptions follow automatically in this note uses four-clique units throughout. The [later proof](oriented.md#7-consequence-for-all-uniform-pairs-with-two-marks) treats arbitrary units with a modified estimate.

I checked the uses of the unit and tip lemmas, the first pair exchange and the equal-tip exclusion for three-owner triangles from the sources linked in the proof and its setup. Each chosen owner's three edges are absent from $R$. Every two of its vertices have just its tip as a common neighbor in $R$. A packed edge of $R$ belongs to exactly one unit. Units sharing an edge have no residual edge between their private parts. The first pair exchange supplies distinct tips and two distinct four-cliques with the same shared opposite edge. These facts concern the original maximum packing, before any random choices. They allow multiple positions on the same packed spoke.

## Why the degrees suffice in four-clique units

I checked [the four-clique exchange](three.md) with [its review](eight-review.md), and [the unequal-tip exchange](single.md) with [its review](single-review.md). The general bound of eight is unnecessary here. The new reduction from three to two for equal tips uses the four-clique argument only.

* For equal tips, every variable request $wz$ satisfies $wt\in R$ and $zt\notin R$. For $z=d$ use uniqueness on $id$ and for $z=v$ use the private parts of $U,V$. Thus $N$ cannot consume a request directly and every request unit misses $t$. If $N$ misses both roots, any shared edge with a request unit would put $w,t$ in opposite private parts, contrary to $wt\in R$. If $N$ contains a root, a unit through the other root shares no edge with it. A distinct unit through the same root can share only an edge incident with that root, never the opposite edge. This also treats consolidation with $A$. An unused prescribed $rt$ lies in no request unit. The earlier exclusion of simultaneous consumption of both side edges still uses all three sources. Only after that exclusion do we remove $N$ from the count. The two remaining sources each block at most one of the distinct requests across both orientations.
* For unequal tips, omitting $\gamma$ at $N_\gamma$ leaves $u$ as the endpoint in its replacement triangle. This is the correction to Section 2 of the supporting proof. Both request units miss $u$ as required. Choosing $\gamma$ avoids opposition at $C$, and $D$ cannot be opposed to either choice. Two demands therefore force different blockers $E,B_r$. The contact of $E$ with the other demand fixes the only unit through a root that can share an edge with $E$. If $B_r$ opposes $D$, switching to $P$ avoids $B_r$ by uniqueness at $v$. If the mandatory edge of $E$ lies in $P$, then $d$ lies on that edge. Any $C$ equals the other demand's contact unit, and the choice $N_r$ is safe when $u=\ell$ since $vr$ is absent. If $u=x$, choose the page at $T$ avoiding $P$.
* If $B_r$ opposes $C$, switching to $B_e$ leaves $C$ free of that conflict. As in the supporting review, neither $B_e$ nor $D$ can contain both $v,k$. Otherwise $vkp$ is a residual triangle and each of the three containing units misses its opposite vertex. All three edges would have to be unused. This removes the direct contact and the case of an unused $ek$ opposite $iv$. Opposite omission requirements at $D$ would force $N_r,B_e$ to meet outside $k$, impossible by separation in $Z$. The remaining opposition of $B_e,D$ permits the switch to $P$ by uniqueness at $v,i$ and separation at $j$. Thus two demands are impossible.
* At $h=3$, for each owner there is a preferred slot on that face missing its tip. Any preferred owner at that slot has a different tip. At $h=2$ compare each owner with one at the other slot. The comparisons need no restriction on how many other owners use either slot.

## Geometry and conditional independence

A requesting owner has only one vertex in its unit. If a second vertex belonged to a different unit sharing the label, the two vertices would either be adjacent in $R$ inside a unit or have both label endpoints as common residual neighbors. Both alternatives are impossible. This applies to ordinary competitors as well as preferred requests.

For a fixed packed face, two requesting owners cannot share an exterior vertex. Equal face vertices would repeat an owner edge. Different tips would give an exterior triangle on the packed edge between the tips. Equal tips and different face vertices would give the forbidden equal-tip pair demand. Thus the initial requests at a face depend on disjoint exterior pairs after fixing the face bits.

At $X=abx$, two different neighbors at the same partner slot would have to use $ad,be$, respectively. With the same private vertex $f$, the triangle $fbd$ would have equal tips. With reversed orientation, $d$ would be a second residual common neighbor on $bv$. Hence distinct neighbors occupy distinct other slots, giving $d\le s-1$ where $d$ now denotes degree. Their new exterior vertices are distinct because a repeated vertex gives the same demand. Their private vertices are distinct by the common-label geometry and disjoint from all the exterior pairs.

The new exterior vertex of a partner cannot occur in another initial request at the face of $X$. In the orientation with partner $ad$ and connector $bd$, a second owner edge $dx$ would yield the demand $bdx$ at a nonpreferred position of $X$. An owner edge $dt$ would force tip $b$ outside the face. An owner edge to a label endpoint would force the partner's tip outside the face. This proof does not require distinct spokes. The partner's private vertex is also excluded by the common-label argument. Consequently each neighbor contributes two fresh bits even given the face, $X$ and the other **initial** requests at that face. No statement conditioning on other cancellations is needed.

## Coverage and cancellations

Each split without a preferred position buys its sole uncut edge and obtains the opposite spoke, separately if necessary. A preferred owner normally adds its preferred position and obtains a spoke opposite a purchased position. Omitting at a $Q$ split leaves the $Q$ request intact. Canceling at a $P$ split buys the spoke opposite $P$ instead. A fixed owner still buys all uncut positions and always receives its preferred spoke. All these rules protect the owner and its pages. Omissions at either split remove only crossing positions. Three-owner demands retain an uncut edge. Two adjacent $Q$ omissions or two adjacent $P$ cancellations are impossible by strict rank comparisons, and a $Q$ split forbids a neighboring $P$ cancellation. Break ties by a fixed order if desired. Virtual tests at fixed owners only suppress omissions.

Conditionally on the owner's bits, a neighbor's shared terminal is fixed and its two fresh bits give four equally likely types. With rank $z$ at the owner, a neighbor passes the $Q$ test with probability $1-z/4$ and the $P$ test with probability $(3-z)/4$. Independence across neighbors and integration, with a factor $1/4$ for the owner's own split, give $M_d,K_d$. The integral formulas show monotonicity. At a specified slot, the probability of exactly one request, a preferred $P$ split, is $g_iF_i/2$. Given that particular sole request the cancellation probability is $4K_d$. The other initial requests at the face retain their distributions by the preceding geometry.

Without prepayment, charging cancellations only at exactly two active slots is safe. One sole $P$ candidate can take a full credit. Two such candidates must split it even if only one actually cancels. With prepayment, every lost nonprepaid active slot saves one. Losing all $a'$ originally active prepaid slots costs one replacement spoke, leaving $a'-1$ savings. This pays half per isolated cancellation for $a'\ge2$. If a prepaid slot survives, each lost prepaid slot saves one. The proof never assumes independence between two cancellations. In five-cliques every request is ordinary. A triple and a pair can include any two specified edges internally. With one charged face buy the face and opposite pair, plus at most one request on the other face. With both charged, buying both faces works since the unused graph is triangle-free.

## Joint purchases

For a specified demand, the two sole uncut preferred positions impose $a=b=d$ in bit values, and the opposite bit at $x,f$. These are five distinct vertices, giving probability $1/16$. The two requests survive. The tie choices are independent across units after cancellations. Half the initial number of inactive competitors gives a lower bound for each conditional selection probability, including the possibility of three initially active slots.

Fix one competitor slot at each end. Their exterior bits avoid all five specified vertices by the geometry above. If they share an exterior vertex $w$, an owner using a label endpoint on the face would have the other tip as a residual common neighbor on its edge to $w$. This cannot be its own tip, which would be private to the first unit. Thus both owners use private face vertices, and the two tips must coincide by uniqueness on the edge to $w$. The specified slot fixes the orientation. Sharing both exterior vertices with one owner repeats a packed edge. Sharing them with two owners at the opposite slot gives a three-owner triangle with the same tip, excluded by localization. Hence the overlap graph for the two specified slots is a matching, regardless of multiplicity.

For a matched pair, averaging its two unshared bits and then its shared bit gives a factor $A+B YZ$ with $B\ge0$. Ordinary inactivity has conditional probability $3/4+WY/4$. Preferred inactivity has conditional probability $(1+WY)/2$ or $1/2$. All pairs use the same two private vertices for the specified slots. The sign $YZ$ is either $+1$ or fair under the imposed event. Thus every term in the product has nonnegative expectation, and its constant term supplies the desired lower bound. The calculation first conditions on unit bits and then averages them under the imposed event. It needs no positive correlation for fixed opposite signs. Summing over the four competitor choices and accounting for ties gives $p_i p_j$.

Each selected slot has incident demand weight at most one by $d\le s-1\le2$ and $g_j\ge1$. On a realization with $T\ge2$ selections, their internal demand weight is at most $T/2\le T-1$. For fewer selections it is zero. These savings use repeated copies of the very same nonprepaid edge. They remain available after cancellation charges. The inequality for $\phi$ and the allocation $d\phi(x_i)/2$ follow by summation over the demand endpoints. Negative allocations are safe in the global sum.

## Independent exact checks

Use Python 3.10 or later with assertions enabled and standard library only. From this directory run

~~~sh
python3 -B uniform-check.py | diff -u uniform-check.log -
python3 -B uniform-review.py
~~~

The first command gave an empty diff. The [independent checker](uniform-review.py) does not import the submitted program. It counts equally likely owner split types, with three states per slot (empty, sole preferred $P$, other active), and checks the pointwise cancellation credits for every possible pattern of surviving slots. It weights the three states by $2^g3^o$, $g2^g3^o/2$, and the remainder of $4^{g+o}$, respectively. It computes omission and cancellation by counting competing ranks. As a separate test it enumerates 7,380 lists of one through four matched exterior pairs for both possible private sign products. The written matching and sign argument above handles arbitrary lengths.

With $q=137/2000$ and $t_0=2/25$, the lower bound per preferred position is $M_2-q-t_0^2/2>0$ before cancellation savings. The charge never exceeds one, and prepaid shares cost at most $j/4$ outside the separate single-slot case. Thus the finite cutoff covers every array needing a check. The independent enumeration uses ordered positive compositions within the fixed slot classes. It keeps all permutations within each class and computes charges from outcomes directly. All four single-slot margins agreed. The other checks gave the following counts and minimum margins.

| $h$ | $j$ | Ordered arrays | Minimum |
| --- | --- | ---: | ---: |
| 0 | 0 | 680 | 0 |
| 1 | 0 | 1,246 | 3944543/983040000 |
| 2 | 0 | 1,555 | 562463/491520000 |
| 2 | 1 | 4,832 | 31213/1920000 |
| 2 | 2 | 12,402 | 33929/384000 |
| 3 | 0 | 1,287 | 1056071/10240000 |
| 3 | 1 | 5,958 | 403541/2560000 |
| 3 | 2 | 19,162 | 1273901/5120000 |
| 3 | 3 | 51,342 | 294896263/8388608000 |

The total was 98,464 ordered arrays. The smallest preferred margin occurs at $((1,1),(1,1),(0,3))$ in the nonprepaid case. The explicit program's minima agree in every class with the submitted checker. The test establishes the local arithmetic. The graph reductions and probability arguments are written mathematics.
