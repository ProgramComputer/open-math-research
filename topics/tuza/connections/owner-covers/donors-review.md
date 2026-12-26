# Independent review of repeated donor slots

25 December 2026. Independent agent-assisted mathematical review for Tuza #343. No Lean or Rocq proof.

**Verdict.** The [donor theorem](donors.md) passes. In the [packing setup](README.md#setup) retain two marks per chosen type 3 exceptional owner, including all pair positions. On each packed face with a preferred position all retained spokes must be distinct. Other faces allow arbitrary repetitions, including several nonuniform pair positions at one spoke. Under these assumptions the proof gives $\tau(G)\le 2k+m$, with $m$ the number of unchosen exceptional owners. It settles the factor two under these assumptions when $m=0$. It leaves the unrestricted conjecture open.

I checked the application of the earlier packing exchanges, the [nonuniform exclusion and opposite-face lemma](isolated.md), the [common duplicate estimate](all-label.md) and the [unblocked omissions](blocks.md). This review takes the preceding packing theorems as inputs.

## Purchases and credits

The [redirection rules](redirect.md#1-purchases-and-charges) include all three edges of each unchosen exceptional owner and a separate spoke when the unretained position is the sole uncut position of an owner without a preferred position. These two purchases should be explicit when reading the cut instructions. They account for the $3m$ payment and the $1/4$ expected separate cost. The changed tie rule in a four-clique still buys every active spoke. At a requesting preferred slot its conditional selection probability is one, one half or zero according as zero, one or two other slots are active. The comparison and thinning proof of the common duplicate estimate therefore still applies. The donor priority exception only affects faces without a preferred slot.

At a label let $P$ count the actual selected preferred slots and $L$ count the selected donor slots whose fixed partners were selected. If $L>0$ then $P>0$. The distinct purchases give at least $(P-1)_++L$ duplicates, including when many donors use one partner. One uses actual selections for this inequality and then lower bounds the preferred part by thinning. No common independence between the two savings is required.

## Joint selection

I checked the potential source of dependence in Section 2 of the proof. Use its notation for the preferred request $E$, donor selection probability $A$ given the bits, and the two units $U,V$ sharing $pq$.

* A requesting owner's outside vertices at either unit lie outside both units. Otherwise its edge to the packed face would be residual or would have two residual common neighbors. This argument uses the geometry of the common label, without any restriction on the multiplicity at $V$. The opposite-face lemma keeping $d$ out of competitors at $U$ uses uniformity of $X$. It also survives the repetition allowance.
* When the nonuniform position is $ad$, a requesting owner at $V$ cannot use $b$. At the terminal $v$ or a label endpoint the forced tip would lie outside $V$. At $z$, tip $v$ would give a pair with equal tips via connector $bd$. A label endpoint as tip would give another common residual neighbor on $bx$. For a competitor meeting $U$ at label endpoint $p$, a shared exterior vertex $w$ would force the other owner's tip to be the same as the competitor's. It cannot be $p$ since $pw$ is an owner edge, and $q$ is outside this packed face of $U$.
* These separations make the comparison fair for competitors at $t$ or a label endpoint, even conditioning on $E$ and the bits used for $A$. For a competitor at $x$, exposing the bit at $x$ last reduces the calculation to comparing $b$ and $w$. The case $ad$ follows from the exclusion of $b$ at $V$.

In the case $bd$, disjoint outside pairs imply that $b,d$ affect $A$ only through the representative request. The comparison endpoint $w$ differs from both and is outside $V$. With $A_0$ the value for an absent representative request, the increment $\Delta$ is zero when the donor slot is otherwise active. Otherwise it is the chance of selecting this slot if activated. Both tie rules make the increment nonincreasing in every other request. Averaging the two independent bits at $b,d$ cancels $A_0$ in the signed expectation and gives

$$
\mathbb E[A(2\mathbf 1_{b\sim w}-1)]
=\tfrac14\mathbb E[\Delta(2\mathbf 1_{w\not\sim z}-1)].
$$

At most one remaining request at $V$ uses $w$. Given the face bits and $w$, that request has probability $\mathbf 1_{w\not\sim u}/2$ for an ordinary request, or $\mathbf 1_{w\not\sim u}$ or $1/2$ for a preferred request, where $u$ is its face terminal. All other requests apart from the representative have independent private pairs with constant probabilities under this conditioning. Thus the conditional mean of $\Delta$ is nonincreasing in the single indicator $\mathbf 1_{w\not\sim u}$. When $u=z$ the signed expectation is nonpositive. Otherwise the two comparisons sharing $w$ are independent fair bits and it is zero. With no such request the expectation is also zero. This proves the required upper bound $\mathbb E[\mathbf 1_E J A]\le\mathbb E[A]/4$ for each competing comparison $J$. Using $\mathbb E[\mathbf 1_E A]=\mathbb E[A]/2$ and independent local ties gives the joint selection lower bound.

As a separate check I fixed the three background activity bits at $V$ before adding the representative and a possible request involving $w$. I tested both selection rules, $u=z$ or independent $u$, and ten possibilities for the extra request (absent, or three slots times the three comparison types above). For all $8\cdot2\cdot2\cdot10=320$ cases I enumerated bits at $x,b,d,z,w,u$ and a second private endpoint. The comparison slack was zero in 296 cases and positive in 24, all with $u=z$. These local checks include configurations that need not occur in a graph.

## Repeated slots and omissions

Two nonuniform positions sharing a spoke are disjoint edges. A first position $rd$ with private vertex $x$ paired to $rs$ forces $sx$ to be a chosen owner edge, by its second demand with connector $sd$. If the other position meets $s$, it either supplies $sx$ itself, giving two adjacent nonuniform owners, or has $sx$ as a residual spoke. This rules out sharing one preferred partner. For partners $ab,ac$ joined by a demand, it also rules out either nonuniform edge meeting $a$. In the remaining case they meet $b,c$. Equal private vertices make $bc$ the connector between two nonuniform owners. Reversed private vertices give a second residual common neighbor on the other owner's edge, as in Section 4. Thus both stated exclusions hold.

On a common label the unit of each donor slot differs from every preferred unit there. Otherwise its spoke would coincide with the preferred spoke opposite the label, prohibited on that face. The private bits in the unblocked-omission calculation remain outside the terminal trees. The trees use the nonuniform positions themselves, and each such edge occurs in just one demand. Repetition of their opposite spoke causes no extra identification. For $h=j=2$ and one donor slot, each preferred position has one nonuniform neighbor and the preferred pair has no demand. Omitting both whenever individually permitted saves $1/4$ in expectation by addition, without assuming independence.

## Independent finite checks

I ran `python3 -B donor-check.py` and compared its output with [the log](donor-check.log). They matched. I also independently counted ordered triples using binomial request counts for each spoke and summed over active subsets, crediting the actual fraction of the tie choices selecting a donor. Sorting the triples gave the following 943 cases. Here $D_g$ means a donor slot with $g$ ordinary positions, $O_g$ another ordinary slot, and $P$ a preferred slot.

| Preferred slots | Donor slots | Triples | Minimizing triple | Minimum slack |
| --- | --- | --- | --- | --- |
| 0 | 1 | 444 | $D_1,O_3,O_3$ | $9431/589824$ |
| 0 | 2 | 372 | $D_2,D_2,O_3$ | $55/8192$ |
| 0 | 3 | 123 | $D_3,D_3,D_3$ | $9839/393216$ |
| 1 | 1 | 2 | $P,D_1,O_1$ | $5/128$ |
| 1 | 2 | 1 | $P,D_1,D_1$ | $13/576$ |
| 2 | 1 | 1 | $P,P,D_1$ | $1/288$ |

The [checker](donor-check.py) counts preferred positions toward the cutoff of 16. This excludes no needed case, since a face with a preferred slot has at most three retained positions. At 17 or more ordinary positions the fee exceeds $1+3/18$ by at least $1/72$.

For the 252 label rows I separately enumerated all 7,086 nondecreasing lists of $h$ nonnegative neighbor counts summing to $j$. Applying the omission calculation to the smallest $\min(h,4)$ entries always gave at least the stated balanced lower bound. The minimum total slack is zero at $h=j=1$. At $h=j=2$ the lower bounds give slack $1/144$ for one donor slot and $3/64$ for at least two. The maximum of $T_h$ occurs at 11. Both $95/128+2/18$ and $16/18$ exceed it, covering the two remaining ranges. I found no unresolved mathematical objection.
