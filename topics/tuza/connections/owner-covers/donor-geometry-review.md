# Review of the geometry and probabilities for the two-mark cover

26 December 2026 UTC. Independent agent-assisted review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

**Verdict.** Sections 1–4 of [the proposed proof](donor-geometry.md) give valid local estimates with the conventions below. I checked the extension of the packing exchanges, the coverage and cost of the random changes, and the joint selection bound. The full range of the final budget inequalities lies outside this review. The stated target is $\tau(G)\le 2k+m$ for the chosen type 3 owners with at least two marks each in a fixed maximum packing. This leaves the general conjecture open.

## Scope and corrections

I started with draft SHA-256 prefix `369edf903711`. I confirmed the following corrections in revision `ec18f05c9df7`. The review identified three places where the scope of a count or event matters.

* A fixed owner contributes its $H$ to $s,h$ and supplies a virtual split and rank. Neither its $H$ nor its $Q$ contributes to an initial request count, even on another face. If a fixed $Q$ were the only potential request at a slot, that slot would actually be inactive with probability one. Counting it would give $F_i=S_i=3/4$. The revised draft excludes both positions from the request counts.
* The free choice when $J$ is empty and exactly one slot qualifies applies to that **qualifying** slot. A single late request elsewhere can cost one when another slot already has a selected label. The revised draft makes the qualification explicit.
* The conditioning in Section 1 concerns the other **initial requests on the same packed face**. The partner's own initial request on another face could disclose one of its bits. Section 4 needs a conditional estimate only when $\rho_s<1$. Fully prepaid labels earn zero duplicate credit. Prepayments are needed only on labels used by distinguished slots.

## 1. Roles and the two-demand exchange

Use the [packing definitions](README.md#setup) and the first two exchanges in the [pair proof](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md). A nonuniform owner has two demands with a common connector. Its neighbors are distinct and uniform by [the independence argument](isolated.md). Thus retaining two marks never discards a demanded position.

The distinct partner slots and disjoint partner bits in [the uniform proof](uniform.md#2-geometry-at-a-preferred-position) still hold at $X$. For instance, two partners on the same slot would use opposite roots of $X$. With the same orientation they create a pair demand of equal tips. Reversing one orientation gives an extra common residual neighbor on its owner edge. The proof that a new terminal cannot appear elsewhere on the face uses uniformity at $X$ only. A partner's private vertex is outside every other partner's exterior pair by the shared-label argument. These facts give the bound $s-1$ and the required conditional independence at $X$.

I compared the [initial separations](three.md#1-the-exchange) and the [two-demand argument](two-units.md) including the [unused-edge repair](two-units-review.md#required-repair-in-section-3). Allow the comparison owner $T=rby$ to be nonuniform and fix its one demand $rbe$ on $rb$. If $e$ were a root of $X=sax$, then $x=y$ gives the forbidden demand $xeb$ through $xe$, and $x=u$ makes $b$ a second common residual neighbor on $xe$. Otherwise $x$ belongs to the shared label of the comparison slot. The partner tip $k$ then sees $x,e$ in the residual graph, and differs from $t$ because $t$ is in the private part of the original unit. Thus $e$ misses both roots. For distinct tips a residual edge across the two root pairs would contradict uniformity of $X$ when $x=y$, or tip uniqueness when $x=u$ or $t=y$. In the case $u=x$ a residual $du$ would give a second demanded position of $X$.

These are the role-sensitive separations. In particular the choices of $\gamma$ and $\beta$ change the pages at $T$ and its specified partner, keeping the same demand $rbe$. The equal-tip consolidation, the repair for unused $rk$, and the switch at a common five-clique require no other demand at $T$. The bound two is therefore available at $X$. If each of three slots carries an $H$ of degree two, one can select those three uniform occurrences and apply [the orientation theorem](oriented.md) without using a donor as a comparison owner.

## 2. Requests and omissions

At $Z=bdz$ the two exterior vertices $b,d$ are private to that occurrence on the face receiving $A$. The vertex $x$ cannot occur in another exterior pair there because an edge from it to the face would be residual or have both label endpoints as common residual neighbors. The vertex $a$ has no residual neighbor in the receiving unit. The edge $az$ belongs to $W$, while $av$ would contradict uniqueness on $ab$ and $ap,aq$ would contradict uniqueness on $ax$. Therefore $k$ is outside that unit. The owner edge $gz$ then precludes both membership of $g$ and any residual neighbor of $g$ there. This verifies the reverse independence needed for a late request. Interchanging $b,z$ and their two neighboring owners proves it for the other side.

Given the bit at $z$, a $P$ split with both neighboring $H$ positions crossing requires $b,z$ to have the same bit and $d,a$ the opposite bit. The independent bits at $x,g$ determine the two $Q$ or $P$ splits, giving probability $1/32$ for each specified pair of outcomes. With two $Q$ splits we buy all three positions of the donor. With one $Q$ split we buy its incident donor position and request the opposite spoke. The uncut position remains purchased throughout.

For a tested uniform owner at a $Q$ split, a donor passes on an uncut incident position or on a $P$ split. In the latter event the two neighboring $H$ positions cross, and the tested side is purchased even if the opposite neighbor is fixed. A $P$ cancellation requires the uncut incident donor position. Conditional on the common vertex bit, these two tests pass on three and two of the four equally likely assignments, respectively. Given the tested rank $u$, uniform neighbors pass independently with probabilities $1-u/4$ and $3/4-u/4$ for the two tests. Integration with measure $du/4$ gives $M_f(3/4)^l$ and $K_f2^{-l}$. Two omissions of the same kind on a uniform pair would reverse a strict rank comparison. A $Q$ split at one end blocks a $P$ cancellation at the other. No conditioning on another cancellation is required.

## 3. Payment conflicts

The savings from isolated cancellations apply before late requests. When $J$ is empty, two isolated $H$ requests from $P$ splits at the only two active slots can both cancel but save just one charge. The two half credits suffice. For nonempty $J$, losing every active prepaid slot costs one free choice. The extra half credit requires a stable request elsewhere in $J$, so it cannot be claimed when that happens.

Given a late request at slot $i$, its own initial request is absent. Removing this occurrence from the stable inactivity product gives $4S_i/3$. Multiplication by $1/32$ gives $S_i/24$. The discount tests use initial inactivity elsewhere and factor by the disjoint bits just checked. Several late events need not be independent.

With $J$ empty, two distinct qualifying slots force all initial requests to be absent. There is no selected label to lose, and two half payments buy the extra edge of the packed triangle. With one qualifying slot, if it does not survive, no slot survives. Choose its opposite pair and add any other late slots at full price. With $J$ nonempty, if $d\ge2$ distinct prepaid slots qualify, every prepaid slot was initially inactive. One can be included free and $d-1\le d(1-1/|J|)$ covers the others. Repetitions only increase the allowance. For a singleton $J$ the prepaid slot always costs zero extra, including the forced purchase when $s\ge7$. In all cases the purchases preserve previously selected labels.

## 4. Unrelated slots sharing one label

A primary and an opposite competitor cannot share an exterior vertex by tip uniqueness, regardless of their orientations. For two competitors a shared exterior vertex forces coincident tips at a label endpoint. Splitting a pair of exterior vertices across two occurrences then forces a three-owner demand with equal tips. For two primary slots there is an additional case with opposite orientations. The owner edges $ay,bv$ put $by$ in the residual graph, so $aby$ forces position $ay$ to have the same label as $ab$. The owner of $ay$ already has that label at its exterior pair. Two positions on one owner cannot share a label. Repeating both vertices in a single occurrence would repeat an owner edge. Thus each set of overlaps is a matching.

The two matching calculations use disjoint exterior bits. Given unit signs, a single primary slot has probability $S_i$ of no stable request regardless of the signs. Only the joint inactivity term in inclusion-exclusion can depend on them. Each overlapping pair gives the claimed polynomial with nonnegative coefficients after averaging the shared sign. The same holds for the two competitors. Products of signs may repeat, but every monomial has mean zero or one, so keeping only the contributions from constant factors is safe. The other prepayment labels are distinct across the two units. Independent tie choices give the product lower bound even with dependent cancellations, since the selection guarantee uses stable primary requests and initial inactivity alone. Clipping $x_i$ downwards is valid in the pair products before applying the square inequality. On each outcome $T(T-1)/s\le (T-1)_+$, so the credits fit the repeated purchases.

## Independent local tests

Use Python 3.10 or later with assertions enabled. Run the [local checker](dg-review-local.py) in this directory.

```sh
python3 -B dg-review-local.py
```

Expected output follows.

```text
Donor and neighbor purchase cases 1384
Face cases with selected labels retained 14472
Joint stable and inactivity cases 7200
```

The first test varies all six bits, both choices of each neighbor's $Q$, virtual fixed owners and every admissible local omission. It checks the pages and pair payments directly. The second minimizes over four-clique covers for six initial and surviving states per slot, every prepaid set, late slot set and possible selection. The third sums the sign probabilities for one or two overlapping pairs in each matching, all private face orientations and the three possible competitor request rules. The written arguments cover unbounded repetitions. These tests do not enumerate global maximum packings or verify the final budget.
