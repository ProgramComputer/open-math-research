# Independent review of propagation and thick switches

Agent-assisted mathematical review, 29 December 2026 UTC, for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I reviewed the note “When opposite switches can meet” (Git blob `8278c1895554bdaf85dfcc38a2257191b58f3b62`) against [the pinned hypotheses of Theorem 1](https://github.com/ProgramComputer/open-math-research/blob/682dfc10f636c60a0a5cb33fe818c593d7fd1224/topics/tuza/one-vertex/transfer/cut/global-cut.md). The public research version of that reference has the same blob as the pinned copy, `e8ea8d39c906f8f895996b65c6d3fd4ed294eea4`.

**Verdict.** Lemma 1 and the subsequent switch rule pass for girth at least six in $`F[U]`$. The proof uses no independence of active heads. I checked these statements only. I did not review any subsequent payment argument or a proof of the full transfer. No Lean or Rocq verification is claimed.

## Conventions and edge conflicts

Specify that each arc comes from a triangle $`abT`$ of $`F`$ with $`T`$ exterior and different from the owner's tip. The two orientations interchange the heads $`a,b`$. They do not reverse the direction from owner to alternate. This excludes the new vertex $`x`$ as a target tip. When describing a side's head set in the two-path argument, include **all** heads $`b_i`$, even if the corresponding leg $`b_iR_{i+1}`$ is free and no auxiliary spoke is used. These are clarifications of the proof.

I checked the following points directly.

1. Every head edge occurs once among the bases. Otherwise its triangle through $`x`$ augments the packing in $`(F-M)+xU`$. No packed triangle contains an exterior edge. Thus a contact on two free legs augments in $`F`$. An ordinary contact on just one packed leg can be combined with the spoke triangle on its owner's base in place of that owner. This augments in $`(F-M)+xU`$.
2. At a fixed head each label occurring there has exactly two starting legs, because its two exterior endpoints determine the contact. A shortest path from this set never revisits a tip or visits the unused starting tip $`S`$. The path owners and the partner $`ahS`$ have distinct bases, since their legs at $`a`$ are distinct. For a packed terminal leg the same argument excludes its owner from that list.
3. Every packed leg $`b_iR_{i+1}`$ needed by a shift has an owner $`b_id_iR_{i+1}`$ with $`d_i\ne a`$ by uniqueness of the base $`ab_i`$. A head triangle would result if $`d_i`$ were adjacent to $`a`$. Thus $`d_i`$ is outside the whole first neighborhood, including $`h`$ and every $`b_j`$. Repetition $`d_i=d_j`$ with $`i\ne j`$ gives the four-cycle $`ab_id_ib_ja`$. The auxiliary owners are therefore distinct and separate from all owners with head $`a`$. Their spoke triangles and $`xah`$ have disjoint sets of spokes.
4. For a path of length $`\ell`$ with $`m`$ auxiliary owners, delete $`\ell+m+1`$ triangles. Insert $`\ell`$ shifts, $`m`$ auxiliary spoke triangles, $`xah`$ and the starting contact. The shifts use distinct bases and distinct target tips excluding $`R_0,S`$. Their legs are free or released, provided the terminal leg is free or released separately. The contact takes the two released starting legs and its ordinary exterior edge. All insertions belong to $`(F-M)+xU`$. This gives a gain of one. A path of length zero can occur only at a packed terminal leg, where that leg is used directly by the contact.
5. For a terminal owner $`acT`$, the side at $`a`$ uses heads $`a,h`$, all $`b_i`$ and the existing $`d_i`$. The edges from $`a`$ to $`h,b_i`$ and from $`b_i`$ to $`d_i`$ connect each of these heads to $`a`$ in at most two steps without $`ac`$. The partner and path owners have bases different from $`ac`$, and no $`d_i`$ is adjacent to $`a`$. Apply the same reasoning on the other side. A common head would give a walk from $`a`$ to $`c`$ of length at most four avoiding $`ac`$. Erasing repeats and adding $`ac`$ gives a cycle of length at most five. With disjoint head sets, even coincident exterior tips cannot produce a shared leg. The only possible shared edge is the ordinary exterior label, which is excluded by the choice of distinct labels. Removing the terminal owner just once gives a net gain of $`1+1-1=1`$.
6. Two nonempty opposite label sets admit no distinct cross-pair exactly when their union is a singleton. Thus only one leg of a thick owner can be thick. All alternates of a switched base have a thick leg at the same selected head by forward propagation, and every such leg is packed. The purchases therefore cover every triangle with at least two heads, including those through $`x`$. Thin owners see at most one ordinary label and at most one matching label, the latter because both legs have the same tip. Coverage of the remaining contacts requires a separate argument.

The free-leg part of Lemma 1 needs only girth at least five. The final disjointness step uses the exclusion of five-cycles. The example below shows that dropping that exclusion can invalidate the conclusion itself.

## Boundary test at girth five

Take heads $`a,b,c,d,e,f,h,j`$, exterior tips $`P,Q,S,T,V,W`$ and $`M=\varnothing`$. Define $`F`$ by taking exactly the union of the edges of the following eight owners

$$
acT,\quad abP,\quad afQ,\quad bdQ,\quad ceV,\quad deT,\quad ahS,\quad cjW
$$

and the following five additional triangles

$$
abQ,\quad afT,\quad ceT,\quad aPS,\quad cVW.
$$

The heads induce the five-cycle $`abdeca`$ with leaves $`f,h,j`$. The owners are edge-disjoint. The displayed list exhausts all triangles of $`F`$, as one checks by intersecting the exterior neighborhoods at the ends of each base and inspecting the only exterior edges $`PS,VW`$. Adding $`x`$ creates exactly the eight spoke triangles.

A packing in $`F+xU`$ has at most one triangle per base, plus any contacts it uses. If the packing uses $`aPS`$ and all of $`ah,ab,af`$, it must choose $`xah,abQ,afT`$ in that order. These block both $`xac`$ and $`acT`$. Thus $`aPS`$ requires an omitted base in $`\{ah,ab,af,ac\}`$. Likewise $`cVW`$ forces an omission in $`\{cj,ce,ac\}`$ since using $`cj,ce`$ forces $`xcj,ceT`$. If both contacts occur and just one base is omitted, that base must be $`ac`$. Then both forced sequences apply. The used legs $`bQ,eT`$ leave only $`xbd,xde`$ for the two remaining bases $`bd,de`$, but those triangles share $`xd`$. The number of omitted bases is therefore at least the number of packed contacts. This proves $`\nu(F)=\nu(F+xU)=8`$.

The path $`aP\to aQ\to aT`$ carries $`PS`$. The path $`cV\to cT`$ carries $`VW`$. These are distinct labels on opposite legs of $`acT`$. The auxiliary heads on the two sides coincide at $`d`$. This example refutes the opposite-label conclusion at girth five only. It leaves the matching transfer untouched.

Run `python3 check-girth-five.py` from this directory with Python 3.8 or later and assertions enabled. The standard-library script constructs the graph, enumerates every triangle and edge-disjoint subfamily, computes the closure of the label arcs, and checks the girth. I obtained 13 and 21 triangles in $`F`$ and $`F+xU`$, respectively. The maximum packing sizes are both eight, with one and 113 maximum packings, respectively.
