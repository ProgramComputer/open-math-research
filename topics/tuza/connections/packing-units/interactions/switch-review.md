# Independent review of the leg-hinge argument

Agent-assisted mathematical review, 24 December 2026. **Pass.** I compared `switch/argument.md` with the pure type 1 question in TUZA-18. The proof gives its required cover for a simultaneous choice of pages with all hinges on legs and no reciprocal pair. It does not require that different choices use different hinge edges. For a maximum packing of size $p$, taking all $p$ bases leaves at most $p$ distinct additional edges, all legs of that packing. The unrestricted question, including mixed choices and reciprocal pairs, remains outside this argument. I used no Lean or Rocq verification.

## Why an uncovered triangle forces the first switch

Distinct owners share at most one vertex. A shared edge of their pages must be red. For such an edge, equal tips force a shared base endpoint. Unequal tips force each tip onto the opposite base, so both owners have their apex at the common vertex. This would give reciprocal hinges. Separately, a page conflict with the red edge of a two-leg triangle would make the other leg a chosen hinge. Thus a triangle missed by the stated cover must force a page conflict between two of its owners. Otherwise their pages, the page of any third owner involved and the triangle increase the packing size.

For the resulting owners $A,C$, the three edges of $vsx$ are legs or red. No owner can contain two of them, since it would be $vsx$ and lack a base. This separates the hinge owners $B,E$ and the possible connector owner $F$. The page of $F$ cannot contain $x$. The edges $vx,sx$ are already blue legs, so $x$ cannot be its tip or a third vertex of that owner.

In the switch using $vzs,vxt,xzd$, the page of $B$ must collide. With apex $v$ it must use a red edge at $x$. The tips $z,t$ would reciprocate $A$, leaving $d$. With apex $x$ the page misses $x$, so it either uses red $vs$ or shares a red edge through $v$ with the page of $F$. The symmetric alternatives at $E$ give the stated mixed orientation. Two outer apices allow $vsx$ and the pages of its owners. Two apices at $x$ force reciprocity or inconsistent orientations of $F$.

## The last switch

The new owner $H$ of $st$ is distinct. In particular, including $t$ in $F$ would repeat $vt$ from $A$. I checked the two exchanges with the following possible conflicts in mind.

* With apex $s$, the first three inserted triangles use only red $xz,xd,xt$ besides freed blue edges. The page of $B$ misses $x$, and a tip $p=x$ of $H$ would reciprocate $E$. In the red connector case both red edges of the page of $B$ touch $s$, which the page of $H$ omits. In the blue case any shared red edge would force $p$ to equal one of $v,w,y$. The first would require red $tv$. The other two would create a page on a leg, respectively $xw$ or $tv$.
* With apex $t$, the page of $H$ misses $t$ and cannot meet $xz,xd$. With blue connector, $a$ differs from $v,k$ by packing disjointness and from $y$ because $sa$ is a base whereas $sy$ is a leg. This excludes collision with the page of $F$. With red connector and $p=v$, substituting $atv$ uses the freed edges $at,tv$ and red $av$, all unused by the other inserted triangles.

As a secondary check I enumerated possible identifications of the extra labels. Starting with six distinct $v,z,t,s,d,x$, each next label could be any previous vertex or a new one. I rejected repeated vertices within an owner and its tip, repeated packed edges, red and blue overlaps, red triangles, red two-edge paths closing on a leg, red or base hinges and reciprocal choices. I tested disjointness by expanding triangles into unordered edge pairs. The first switches left just the stated mixed pattern up to symmetry for each connector color. In the last switch the red case included the coincidence $p=v$ and the blue case allowed, among others, $a=w$. All surviving assignments passed the respective exchanges. The proof above does not depend on this check.

The enlargements use maximum cardinality throughout. No further disjointness assumption on remote tips or external owners is needed. I found no gap requiring a correction.
