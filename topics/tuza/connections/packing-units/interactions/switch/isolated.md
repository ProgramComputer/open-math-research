# Allowing reciprocal pairs with no outside choices

Reviewed strengthening of [the one-way choice theorem](argument.md), 24 December 2026. This concerns the pure type-one question in [AI Math Experiments, TUZA-18](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). [Independent review](../isolated-check.md). There is no formal verification or priority claim.

Let $P$ be a maximum triangle packing in a finite simple graph. Its members are owners. Color packed edges blue and all other edges red. A page is a triangle with exactly one blue edge. Suppose that each owner has pages on exactly one edge, its base. Its other two edges are legs directed from the apex to the base endpoints. Write $v:zt[x]$ for the owner $vzt$ with base $zt$ and chosen page $xzt$. The hinge of this choice is $vx$.

**Theorem.** Suppose each owner can choose a page whose hinge is another owner's leg. Draw an arrow to the owner of that leg. Suppose that whenever two owners point to one another, no other owner points into the pair. Then all triangles have a cover of size at most $2|P|$ contained in the packed edges. There is no other restriction on the number of arrows pointing into an owner.

## Payments

Owners sharing a vertex cannot share another vertex. Two chosen pages at such owners can share only a red edge. When the shared vertex belongs to one base, the tip of that page cannot be a vertex of the other owner, since its edge to the shared vertex is red. Hence if both bases contain the shared vertex, the pages meet in an edge exactly for coincident tips. If only one contains it the pages cannot share an edge. If neither contains it, the pages can meet in an edge only when both tips lie on the opposite bases, a reciprocal choice. Conversely, reciprocal choices require a common apex. Indeed each apex belongs to the other owner as an endpoint of the chosen leg, and two owners have at most one common vertex.

Buy all bases. Budget one leg per owner on average, counting repetitions.

* Outside reciprocal pairs pay the chosen hinge.
* For a reciprocal pair $A=v:zt[x]$, $B=v:xw[z]$, the four edges between the bases are $xz,xt,wz,wt$. The first three are red. If $wt$ is absent or is a base, buy the two hinges $vx,vz$. Otherwise buy both legs of either one of $A,B$.

Thus every triangle using legs of both members of a reciprocal pair is covered. The only way a chosen hinge can be unpaid is in such a pair when $wt$ is red or a leg.

Suppose a triangle escapes. It has two or three legs of distinct owners. Indeed there is no red triangle by maximality, a triangle with one blue edge uses a base, and two edges of the same owner determine that owner. If the chosen page of an owner supplying a leg of the escaping triangle uses a red edge of that triangle, the leg of that owner has its base endpoint at one end of the red edge, with the chosen tip at the other end. Thus the other leg is the chosen hinge. The triangle would have been paid for, since the hinge is bought or the triangle uses legs of both owners of a reciprocal pair.

Replace the owners of the legs by their pages and the escaping triangle. To prevent an augmentation two of the pages must meet in an edge. Their owners are not reciprocal, so the two legs have common head and equal chosen tips.

## What a common head forces

The following calculations apply to any triangle $vzs$ using two legs directed to $z$ with common tip $x$ and with $vs$ red or a leg. The triangle need not be unpaid. Write

$$
A=v:zt[x],\qquad C=s:zd[x].
$$

The six vertices are distinct. Call the owners of $vx,sx$ respectively $B,E$. When $vs$ is a leg call its owner $F$. No two sides of $vsx$ can belong to one owner since $vsx$ has no possible base. Thus $A,C,B,E$ and $F$ when present are distinct. The page of $F$ omits $x$, since an owner through $x$ would be $vsx$, and tip $x$ would require a red edge to $v$ or $s$.

**First switch.** Remove $A,C,B$ and $F$ when present. Insert

$$
vzs,\quad vxt,\quad xzd,\quad
\text{the page of }B,\quad
\text{the page of }F\text{ when present}.
$$

The first three triangles are edge-disjoint. When $F$ exists their red edges are all incident with $x$, so the page of $F$ avoids them. The page of $B$ must interfere. If $B$ has apex $v$ the page omits $v$. It cannot meet the page of $F$, since a reciprocal pair involving $B,F$ would have the outside arrow from $A$. Thus the page uses $xz,xt$ or $xd$. Since $x$ is a base endpoint of $B$, this forces

$$
B=v:xw[p],\qquad p\in\lbrace z,t,d\rbrace.
$$

If $B$ has apex $x$ the page omits $x$. It must use $vs$ when red or meet the page of $F$ otherwise. Thus

$$
B=x:vw[y],\qquad y=s\text{ when }vs\text{ is red},\qquad F=s:vk[y]\text{ otherwise}.
$$

The same alternatives hold at the other end, with $v,t$ exchanged with $s,d$.

If both $B,E$ have the first form, their tips at the common base endpoint $x$ must coincide. Otherwise switching them and $F$ when present to their pages, and inserting $vsx$, is an augmentation. Neither can reciprocate $F$ since $A,C$ already point to them. If both have the second form they prescribe opposite apices for $F$ in the blue case, and reciprocate one another despite outside arrows in the red case. Thus both cannot have the second form.

**Second switch.** In the first alternative $p=d$ is impossible. By symmetry we prove the equivalent assertion that $E=s:xq[t]$ is impossible. Its hinge $st$ is a leg of an owner $H$ with third vertex $a$. Here $H$ differs from $A,C,E$ and from $F$ if present. We have $a\notin\lbrace v,z,d,x,q\rbrace$ since $sv$ is red or a leg of $F$ and $sz,sd,sx,sq$ are already packed. When $F$ exists it has third vertex $k$ with $k\ne t,x$, since $vt$ and $vx$ are already packed. Its page omits $t$ too. Indeed tip $t$ would need $vt$ or $st$ red. Also $a\ne k$ since $sk$ is packed by $F$.

Remove $A,C,E,H$ and also $F$ if present. Insert

$$
vzs,\quad xzt,\quad sdx,\quad qst,\quad
\text{the page of }H,\quad
\text{the page of }F\text{ if present}.
$$

The first four triangles are edge-disjoint. Their red edges are $xz,xt,xd,qt$ and possibly $vs$. The page of $F$ avoids them because it omits $x,t$ and is used only when $vs$ is blue.

If $H=s:ta[p]$, its page $tap$ cannot use $xt$ or $qt$, since $p=x$ or $p=q$ reciprocates $E$, with $C$ pointing to $E$ from outside. It cannot use $xz,xd,vs$ since $a\notin\lbrace x,z,d,v,s\rbrace$ and $t$ is not on these edges. It cannot meet the page of $F$ because the owners share $s$ at the apex of $H$, and a reciprocal pair would have an outside arrow from $E$.

If $H=t:sa[p]$, its page $sap$ omits $t$ and cannot use $xz,xd$ since $a\notin\lbrace x,z,d\rbrace$. When $F$ exists its apex may be $v$ or $s$. For apex $s$ the pages cannot meet. For apex $v$ they could meet only if the tips coincide. In this orientation $B$ must have the first form, since the second would require $F$ to have apex $s$. Its tip must then agree with that of $E$, so $B=v:xw[t]$. Instead remove $A,C,B,E,H$, leave $F$ in place and insert

$$
sap,\quad tvw,\quad stz,\quad xqt,\quad sdx,\quad vxz.
$$

These triangles use respectively the chosen page of $H$, the red edge $tw$ of the page of $B$, only blue edges, the page of $E$, and the red edges $xd,xz$. The page $sap$ avoids $x,t$, since $sx$ is packed and $a\ne x$. The other five triangles are pairwise edge-disjoint by the displayed owners. This gives the required augmentation.

For red $vs$ the remaining possible conflict is $p=v$. In that case insert $atv$ instead of $sap$. Its edges $at,tv$ are free legs of $H,A$, and $av$ is red and unused.

This completes the second switch. At either end the first form now means reciprocation with the original owner. In particular if both ends have this form, the tips coincide and must equal $z$.

## The fourth edge between the bases

Suppose $B=v:xw[z]$, so $A,B$ reciprocate at the leg $vz$ of the triangle under study. We claim that $tw$ cannot be red or a leg. The letters $v,z,t,x,w$ denote distinct vertices. Also $w\ne s,d$ since $xw$ is a base, $xs$ a leg and $xd$ red. If $tw$ is a leg, let $J=b:ca[p]$ own it, with $\lbrace b,c\rbrace=\lbrace t,w\rbrace$. This owner differs from $A,B,C$ and from $F$ when present. Its third vertex $a$ is not $v,z,x$ by the colors of the edges to $t,w$. Also $p\ne v,z,x$. Indeed $cv$ is blue, and $bp$ must be a leg, while $bz,bx$ are bases or red.

Remove $A,B,C$, and $F,J$ whenever present. Insert

$$
vzs,\quad vxt,\quad ztw,\quad xzd,
$$

and the chosen pages of $F,J$ when present. The four displayed triangles are edge-disjoint. The page of $J$ avoids $v,z,x$, so it misses the four triangles. When $F$ exists let $k$ denote its third vertex and $y$ its tip. Neither $k$ nor $y$ can belong to $\lbrace x,z,t,w\rbrace$. For $k$ this follows from the edges already packed at $v$. For $y$ it follows from the same fact when $v$ is on the base, and otherwise $vy$ as a chosen hinge would point into the reciprocal pair from outside. Thus that page misses the four triangles as well. The only possible obstruction is a common red edge of the pages of $F,J$.

Such an edge must be $ap$, since the page of $F$ omits $c$. It is $ky$ or, if $F=v:sk[y]$, possibly $sy$. The following exchanges exhaust these cases.

* Suppose $F=s:vk[y]$ and $ap=ky$. Since $cy$ cannot be red ($vy$ is red and $vc$ is a leg), we have $a=y,p=k$. Remove $A,B,J$ and insert $vby,cky,twz,vcx$. These are edge-disjoint. Here $by$ belongs to $J$, and $vy$ is red.
* Suppose $F=v:sk[y]$ and $ap=ky$. The edge $kc$ belongs to $J$ or is red. Remove $A,B,C,F,J$ and insert $vkc,sky,vzs,xzd,twz,vbx$. The first triangle uses the leg $vk$ of $F$ and $sky$ is its page. The triangle $vbx$ uses the two legs $vb,vx$ and the edge $bx$, which is red or the base $wx$. The six triangles are edge-disjoint. In particular $k\ne d$ because $sk$ and $sd$ belong to different owners.
* Suppose $F=v:sk[y]$ and $ap=sy$. We cannot have $p=s$. A red $sw$ would make $swz$ a page on $sz$, and a red $st$ would make $stx$ a page on $sx$. Thus $a=s,p=y$. Remove $A,B,C,J$ and insert $bsz,csy,vbx,vcz,xzd$. These are disjoint since $b,c$ are the distinct vertices $t,w$ and $y$ is outside the five-clique. The triangle $csy$ is the page of $J$ and $xzd$ is the page of $C$.

In every case we increase the packing size. This proves the claim about $tw$. In particular $vz$ is paid by our rule whenever the reciprocal choice is at $z$.

## Finishing the mixed case

Return to the escaping triangle. Both ends cannot have the first form because then the tips coincide at $z$, which we just showed forces payment. By symmetry the only possibility is

$$
B=x:vw[y],\qquad E=s:xq[d].
$$

Here $E,C$ reciprocate. Hence $vs$ cannot be red since then $y=s$ and $B$ would point at $E$. We have $F=s:vk[y]$.

Apply the common-head calculation again, this time to $xvs$. Its owners $B,F$ have common head $v$ and tip $y$, and the connector $xs$ is a leg of $E$. Let $J$ own $xy$ and $H$ own $sy$. On the side of $B$, the first form would require $B$ to reciprocate $J$, impossible with the outside arrow from $A$ (and $J\ne A$ since $A$ omits $x$). Thus the second form forces $J=y:xa[d]$ because the connector owner $E$ has chosen tip $d$. On the side of $F$ only the first form is possible since the second forms cannot occur together. Hence $H=s:yb[p]$ reciprocates $F$ with $p=v$ or $k$.

If $p=v$, the fourth-edge calculation applied to $xvs$ shows $sv$ is paid. This covers the original triangle. If $p=k$, remove $A,C,E,F,H,J$ and insert

$$
sbk,\quad sdq,\quad xzt,\quad vky,\quad xad,\quad vsz,\quad sxy.
$$

The first triangle uses $bk$ from the page of $H$. The second uses $dq$ from the page of $E$. The next three are the pages of $A,F,J$. The last two use only legs. Their blue edges all belong to the removed owners and are used once. The red edges $bk,dq,xz,xt,vy,ky,xd,ad$ are distinct. For example the five vertices $z,d,x,q,k$ are distinct neighbors of $s$ in $C,E,F$, and $y,b$ are two further distinct neighbors there in $H$. Also $a$ differs from $q$ since $E,J$ already share $x$. This is a final augmentation. No triangle can escape, as claimed.

The proof does not handle owners without a leg hinge or outside arrows into reciprocal pairs.

## Why the rule needs modification for outside arrows

The specific payments above can miss a triangle if outside arrows are permitted. Consider

$$
v:zt[x],\qquad s:zd[x],\qquad x:va[s],\qquad x:sb[v].
$$

Use eight distinct vertices. Include exactly the edges of the four owners and their indicated pages. The latter two owners form a reciprocal pair with $ab$ absent. The first two point into this pair. The distinct hinges are just $vx,sx$. Together with the bases they miss $vsz$ and no other triangle. Adding $vz$ costs one of the two spare payments, so the example still satisfies the desired bound.

[The small checker](outside.py) enumerates the sixteen actual triangles and verifies that the displayed pages are the only pages. The numbers of packings of sizes zero through five are respectively $1,16,70,100,38,0$. Thus the four owners form a maximum packing. This is a counterexample to retaining the payment rule without change. The full type-one inequality is still open.

## Reproducible checks

Both optional checks use only Python 3.10 or later and its standard library. Run from the folder containing this note.

1. Run `python3 verify_switches.py`. Compare the counts with [the recorded output](verify_switches.log). The program tests edge incidences in the displayed exchanges, allowing identifications of letters consistent with the specified owners and the local restrictions. It counts 117 cases in 34 groups. It does not verify that the proof finds all possible interference patterns.
2. Run `python3 outside.py`. It prints the packing counts and confirms the missed triangle as in [the output](outside.log).
