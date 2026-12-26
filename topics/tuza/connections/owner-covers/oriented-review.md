# Independent review of the orientation exchange and the two-mark cover

25 December 2026. Independent agent-assisted mathematical review of [the orientation argument](oriented.md) and [the revised checker](oriented-check.py), original draft SHA-256 prefixes `edfda4fae115` and `94ca562a465e`. No Lean or Rocq verification.

**Verdict.** Both the directed degree-one statement and the covering corollary pass. The [supporting theorem](two-units.md#3-equal-tips) now incorporates the unused $rk$ repair from [the two-demand review](two-units-review.md). The orientation exchange itself uses its unequal-tip part, while the corollary needs both comparisons of tips. I found no additional missing case.

## Exact scope

Fix a maximum packing of $k$ triangles, as in the [uniform setup](uniform.md). Count all ordinary pair demands in the chosen family of exceptional type 3 owners before any purchases. A preferred position belongs to a participating owner with all its demands at the same position. The directed statement requires occurrences at two **distinct** slots of the same packed face. In $y\to x\to t$, the owner at the **second** arrow $x\to t$ has degree one. This does not assert degree one at both arrows. No uniformity on the other partners, restriction on repetitions or exclusion of five-cliques is needed for this exchange.

For the cover, require at least two marked positions per chosen owner and uniformity of every chosen owner participating in ordinary pair demands. There are $m$ exceptional owners outside the family. The conclusion is $\tau(G)\le 2k+m$, hence Tuza's inequality when $m=0$. There is no further assumption on the number of demands, the incidence of three-owner triangles, the sizes of labels, the repetition of individual spokes or the types of the units. The proof does not settle Tuza for all graphs.

## Directed exchange

**Initial choices.** Here $u=x$ places both $N_\gamma$ choices at a vertex of $X$ different from each root. The separation by $X$ excludes contact with either variable request unit. The choice of $\gamma$ stays free for a later switch because $N_\gamma$ can avoid its own shared edge with the source at $\gamma$. None of the other sources has to change to make this possible. The prescribed edge of a missing $E$ or $B_r$ cannot block a request since neither $b$ nor $r$ has a residual edge to either root.

**Classification of two blocking sources.** Suppose at least two demands fail. For a fixed change at $B_r$, an effective four-clique source $E$ needs a mandatory contact. Its unused edges all meet, so two contacts through different roots are impossible. A five-clique $E$ has the two complementary options of [the five-clique exchange](eight.md). Each creates at most one conflict. For the matching option one edge touches $b$, which cannot be in any request unit. In the other option the two new edges meet and cannot contact opposite roots. The two choices must each make a contact, since $B_r$ alone can block at most one request. They cannot contact the same request unit, since the options use disjoint sets of unused edges and that unit shares at most one edge with $E$. Consequently at least one choice has separate contact units for the two sources. Both units must then be four-cliques with opposite-edge conflicts. This prevents a common five-clique obstruction for the other choice as well. The two choices must oppose the two requests of the same demand, with $B_r$ blocking the other demand.

After this step, no $A_\alpha$ can share an edge with $E$. At each root already represented by a contact this follows from uniqueness of the unit through that root sharing an edge with $E$. It cannot be $A_\alpha$ since request units miss $t$. In the four-clique case contact at the opposite root would force $t$ to be the fourth vertex of $E$. Thus one may rechoose $\alpha$ to free the change at $B_r$ and repeat the argument there. This gives exactly the three cases in Section 2.

**Page switch.** A unit $P$ through $dv$ misses $i,j$ because $id$ is an owner edge and $jv$ is absent in $R$. It misses $t,u$ since $dt,du$ are absent. A unit $A_\alpha$ misses $d,v$, but $\alpha$ is adjacent to $d$ or $v$ in $R$. Private-parts separation rules out any shared edge of $A_\alpha,P$. Choose $\gamma$ to avoid a shared edge of $N_\gamma$ with $P$, possible by uniqueness through $u$. $C$ can avoid its prescribed edge and any edge shared with $P$ at $d$. If $P$ is absent the prescribed $dv$ cannot be in $A_\alpha,N_\gamma,C,V,W$. The interaction with $E,B_r$ or $B_e$ is checked in each case below.

1. **One source meets both request units.** The vertices $d,v$ are private to $C,D$ respectively across their contacts with $J$. Through $d$, the unique unit sharing an edge with $J$ is already $C$, so $P$ cannot. Choose the change of $J$ avoiding $C$. Neither $C$ nor $D$ can share an edge with the disjoint other source $J'$, since unused edges in each meet. If $d$ or $v$ lay on a contact of $J'$ for the other demand, the contact root must be $j$ or $i$, respectively. The packed $jd$ or $iv$ would force the contact unit to be $C$ or $D$. Thus $v$ is outside $J'$ and $d,v$ are outside its contact edges. In the five-clique case two disjoint contacts occupy four vertices and the fifth is $b$ or $r$. In the four-clique case the only additional vertices are the prescribed terminals. Hence $dv$ is free of $J'$. A mandatory contact cannot recur at $P$, since the root of the previous contact unit has a residual edge to one of $d,v$. A side contact or a single contact in a five-clique can be avoided by the change at $J'$.
2. **Both contacts in one five-clique.** The two-demand proof shows that at most one failed demand can have $jd$ in $K$, so one of the failed demands has $iv$ there. Its root $i$ is the center. The two disjoint mandatory edges cover all four noncentral vertices. Thus $v$ lies on one of them. The triangle $vkp$ excludes $v$ from $B_r$, so $v$ lies on the mandatory edge $vh$ of $E$. The only contact with $B_r$ through $v$ is already $K$. Also $d$ is outside $K$ since $id$ is an owner edge. For $d=e$, omitting $e$ in $E$ handles both $be$ and $dv$, even if one of those edges was unused. Otherwise $d$ is outside $E$. A separate $P$ sharing $vh$ with $K$ would give $v,h$ as two common residual neighbors of $i,d$. Therefore any shared edge of $P,E$ is avoidable in $E$. The connector request is at the other root and unaffected.
3. **Separate opposite edges.** When $B_r$ opposes $D$, $v$ cannot lie on $F$ since the existing contact unit at $E$ would have to be $D$. The switch to $P$ removes contact at $B_r$ by uniqueness through $v$. If $P$ contains $F$, it must contain $d$ on that edge, permitting joint avoidance with $dv$. If $C$ has a contact with $E$, then $C=K_0$ is a four-clique. Its contact $F$ is opposite a different request through $j$, so contains $d$. Omitting $d$ covers both avoidances in $C$.

   When $B_r$ opposes $C$, the switch to $B_e$ cannot affect $C$ by uniqueness through $k$. With $\gamma=r$ the only possible remaining obstruction after trying the original $iv$ is opposition of $D,B_e$. In fact $B_e$ misses $v$ and $D$ misses $k$ by the triangle $vkp$. If $D=K_0$, the contact $F$ is $vh$ at the fourth vertex $h$, and any additional contact with $B_e$ would give $E,B_e$ the edge $eh$ with adjacent private vertices. If $D$ has no contact with $E$, a single nonmandatory conflict is avoidable at one end. In the remaining opposition $v$ is outside $E$, and $d$ is outside $F$ by uniqueness at the two roots. Now $B_e$ misses both roots and has its unique contact through $v$ with $D$. Switching to $P$ is feasible, including $d=e$ because $E$ misses $v$. In all cases six edge-disjoint triangles replace five while the other changed units keep their packing counts.

The integrated text specifies the two complementary changes in a five-clique in Section 1. It allows either orientation at a repeated slot without requiring simultaneous realizability.

## Repeated slots and revised charge

Suppose each of three preferred slots has an occurrence of degree at least two. Select just one such occurrence per slot. Either orientation of the resulting tournament on three vertices (cyclic or transitive) has a directed path on three distinct vertices. The second arrow must have degree one, a contradiction. Thus **one entire slot** consists of degree-one owners. This quantifier is needed before multiplying the extra gain by $g_i$. The two-demand bound gives degree at most two for the other slots whenever $h\ge2$.

For prepaid slots, an ordinary request or a preferred request at a sole $H$ split survives all cancellations. Both have probability $1/4$ for their respective positions. Given the isolated $P$ cancellation under consideration, all other initial request types on the face retain their joint distribution by the independence argument in [the uniform review](uniform-review.md). No independence between different cancellations is asserted. If another prepaid slot has such a permanent request, losing the current slot saves a whole unit, permitting the extra half credit. Otherwise the original credit is unchanged. This gives the additional coefficient $F_i(1-(3/4)^{n_i})$ of $K_d$.

Starting at degree two, replacing all degrees at a slot by one raises each omission saving by $M_1-M_2$ and each cancellation contribution by $L_i(K_1-K_2)$. The maximum overestimate of the duplicate credit is $t_0^2/4$ per position since $\phi\le t_0^2/2$. This deduction is conservative on prepaid faces as well. All other degree-one occurrences are already paid for by their omission improvement. Taking the minimum whole-slot bonus is therefore valid. The original finite cutoff remains sufficient.

## Reproduction

Use Python 3.10 or later with assertions enabled, the standard library and `diff`. In this folder run

~~~sh
python3 -B oriented-check.py | diff -u oriented-check.log -
python3 -B oriented-contact-review.py
python3 -B oriented-review.py
~~~

The first command gave an empty diff. The [abstract contact test](oriented-contact-review.py) checked 7,679 combinations of two request roots and two sources with independent choices, allowing each common five-clique contact to obstruct every requested edge there. Only 60 separate four-clique, 12 common five-clique and 26 double-contact patterns could block both demands for every choice. This test checks the final classification once the freedom of choice is proved. It does not test realizability of the abstract patterns.

The [independent charge count](oriented-review.py) enumerated all eight directed triangles, then all ordered arrays in the cutoff. It partitions slot outcomes into inactive, one $P$ only, multiple $P$ only, and at least one permanent request. Their weights among $4^{g+o}$ equiprobable local types are $2^g3^o$, $g2^g3^o/2$, the remainder of $3^{g+o}$, and $4^{g+o}-3^{g+o}$, respectively. For each prepaid set it checks all 216 transitions of those initial states to allowable final slot activities. It sums the initial charges and the pointwise half credits directly. All 98,464 ordered arrays passed. Every class minimum matched the supplied checker.

| $h$ | $j$ | Ordered arrays | Minimum margin |
| --- | ---: | ---: | ---: |
| 0 | 0 | 680 | 0 |
| 1 | 0 | 1,246 | 3944543/983040000 |
| 2 | 0 | 1,555 | 562463/491520000 |
| 2 | 1 | 4,832 | 31213/1920000 |
| 2 | 2 | 12,402 | 25277/192000 |
| 3 | 0 | 1,287 | 71429/2560000 |
| 3 | 1 | 5,958 | 1851/80000 |
| 3 | 2 | 19,162 | 1777677/10240000 |
| 3 | 3 | 51,342 | 33052669/10485760000 |

The separate single-prepaid-slot calculation is unchanged from the uniform cover. Its four margins agreed with [the prior independent count](uniform-review.py). These enumerations verify the local arithmetic, alongside the written graph and probability arguments.
