# Independent review of the two-mark reduction

Agent-assisted mathematical review, 24 December 2026. **Pass under the stated hypotheses.** I compared `roles/argument.md` with TUZA-18. In the pure type 1 setting the proof uses one simultaneous choice of pages with absent or base hinges. For that choice it proves the requested bound unless the specified three owners occur with both connectors directed out of the first apex. It imposes no global separation of vertex roles. The exceptional pattern is a remaining case of the argument. The proof makes no claim that it violates the cover bound. No Lean or Rocq verification was used.

## Local exchanges

A shared red edge of two chosen pages of intersecting owners either joins the common base endpoint to an equal tip or puts each tip on the other base. The latter forces a leg hinge at their common apex. A conflict of one page with a residual triangle would also force a leg hinge by using the red side of a two-leg triangle. Both possibilities violate the hypothesis. Maximum cardinality now forces a common head with equal tips in each residual triangle. Two different such heads would require four incoming legs in a triangle, so the marking rule is unambiguous.

For marks on both legs of $vzt$, the apices are disjoint from the base vertices. Each base vertex has a red edge to $x$, whereas an apex has either a paid base to $x$ or no edge to $x$. If the two partner apices and the two secondary base endpoints each differ, the proposed four triangles replace three owners. The connector owners are separate from those three. Each distinct blue connector owner needs to be removed just once, even if it owns both connectors. Its page cannot use $v$ or $x$, hence cannot use a red connector or either partner page's red sides. Two such pages cannot conflict since their owners share apex $v$.

For two witnesses at $z$, the two partner apices differ because otherwise the partners would share a leg. Their secondary endpoints differ because otherwise the partners would share a base. The witness at $t$ must therefore agree with one on its apex and the other on its secondary endpoint. With the proposed labels the extra triangle $uzb$ uses $uz$ from $uzc$, $ub$ from $utb$, and $zb$ from $wzb$. These are all distinct from the edges of $vzw,vtu,xtb,xzc$. The connector pages remain compatible by the same argument. This proves uniqueness of the original witness at each leg of an owner marked on both legs.

## Erasure and payment

All erasures are monotone. A paid owner with only one marked leg loses all its marks and cannot be charged again. At termination each owner retaining marks had both legs marked originally, with a unique witness at each.

For a mixed owner $vzt$, the red and blue connectors force different partner apices, hence a common secondary endpoint $b$. Its red partner $utb$ still has a mark at $b$. A partner with apex $v$ there would require a leg from $v$ to $b$ with a surviving red witness via $u$ and an original blue witness via $w$. The latter counts even if its triangle was erased. This contradicts original uniqueness at a surviving owner. The other possibility forces the owner of $zb$. The connector $uw$ cannot be red, since $uvw$ would give a page on the leg $vw$. The mark at $b$ forces the orientation from $u$ to $w$.

The triangle $vuw$ survives because its only legs still occur in the two surviving blue witnesses. Selecting one of those legs for this red connector therefore covers at least one of the two witnesses. This works for every choice made in the red-pair payments. The mixed owners form disjoint pairs since each has just one red mark.

Let $e$ count erasure payments, and let $r,m,b$ count surviving owners with two red, mixed, and two blue marks, respectively. Red-pair payments cost $(2r+m)/2$. The mixed pairs need at most $m/2$ more. Under the exclusion each two-blue owner can use a single shared connector. Thus the total additional cost is at most $e+r+m+b$, which is at most $p$. Without the exclusion one extra payment suffices for each surviving two-blue owner with distinct partner apices.

I found no mathematical gap. For readability, I suggest the heading “One witness per leg when both legs are marked” and defining the color of a mark as the color of its connector. Every marked leg is itself blue.
