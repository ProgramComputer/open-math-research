# The remaining double marks for pure type 1 packings

24 December 2026. Reviewed partial result for [the type-one question](../switch/README.md). See the [independent review](../roles-review.md). There is no formal verification.

Let $P$ be a maximum packing of $p$ pairwise edge-disjoint triangles in a finite simple graph. Color its edges blue and all other edges red. Call a member of $P$ an owner. Assume each owner has at least one page (a triangle meeting the blue edges exactly in one edge of that owner), and all its pages use the same edge, the base. In $vzt$ with base $zt$ the apex is $v$, and the legs are $v\to z,v\to t$. Pay all the bases. Select a page $xzt$ for each owner. We impose the following hypothesis.

* For each owner, the edge joining the tip $x$ of the selected page to the apex $v$ is absent or a paid base. It suffices that one simultaneous selection has this property.

**Claim.** At most $p$ additional legs cover all remaining triangles provided the following configuration does not occur. Three owners $vzt,wzb,utb$ have the same chosen tip $x$ and pairwise distinct apices $v,w,u$. Both $v\to w$ and $v\to u$ are legs (possibly of the same owner). In particular the claim allows a common apex at two partners and allows common-tip triangles of bases in other orientations.

Here and below an edge written as a directed leg always has its prescribed packing orientation.

## Marks

Two distinct owners with common vertex $s$ have chosen pages sharing an edge exactly when $s$ belongs to both bases and their tips agree. For a shared edge it must be red, so both pages use their tip there. If their tips agree the other endpoint must be $s$. If the tips differ, the tip of each belongs to the base of the other. Neither owner then has $s$ in its base, since the red edge from $s$ to its tip would belong to the other owner. Thus both have apex $s$, and the first tip is joined to its apex by a leg of the second owner, contrary to hypothesis.

A remaining triangle has two or three blue legs of distinct owners. Maximality excludes all-red triangles, and a triangle with one blue edge would use a paid base. A chosen page at any of its leg owners avoids its edges. Indeed only a red edge could interfere. If the two legs are $sz,sw$ and $zw$ is red, the page of the first owner could use $zw$ only with tip $w$ and apex $s$, making $sw$ a forbidden leg. The same reasoning applies at the other leg.

Replacing the met owners by their chosen pages and adding the remaining triangle would enlarge the packing unless two chosen pages meet. Thus there is a pair of legs $v\to z,w\to z$ with a common head and equal tips. It is unique since there are at most three legs. Call $vw$ the connector. If it is red, mark both legs of the pair. If it is blue, name its ends so that it is $v\to w$ and mark only $v\to z$. The marked legs cover the remaining triangles. A mark takes the color of its connector. Every marked leg itself is blue.

## One witness per leg when both legs are marked

Consider an owner $vzt$ with marks at both legs, witnessed at $z$ by $wzb$ and at $t$ by $utd$. The partners and $vzt$ have the same chosen tip $x$. The connectors are red or point out of $v$. The apices $v,w,u$ are disjoint from $z,t,b,d$ because the latter have red edges to $x$ and the former do not. Also $b\ne t,d\ne z$ by uniqueness of the owner of $zt$.

If $w\ne u$ and $b\ne d$, replace the three owners by

$$
vzw,\quad vtu,\quad xzb,\quad xtd.
$$

Also remove every distinct owner of a blue connector and insert its chosen page. These owners have apex $v$ and differ from the named owners, since no connector is a leg of a named owner. Such a page omits $v$ and $x$. In fact its base contains a partner apex, which has no red edge to $x$, and neither base endpoint can be $x$ since $vx$ is no leg. The pages thus avoid the red connectors and the two partner pages. Distinct connector owners share apex $v$, so their chosen pages are disjoint in edges. The two displayed conflict triangles share only $v$. The partner pages use distinct bases and disjoint red sides. This enlarges the packing, which is impossible. Hence $w=u$ or $b=d$.

Now suppose the mark at $z$ has two witnesses, with partners $wzb,uzc$. We have $w\ne u$ and $b\ne c$. The witness at $t$ must share either the apex or the secondary base endpoint with each of these partners. Interchanging the two if necessary, the witness at $t$ is therefore $utb$. Replace

$$
vzt,\quad wzb,\quad uzc,\quad utb
$$

by

$$
vzw,\quad vtu,\quad uzb,\quad xtb,\quad xzc.
$$

Treat the connector owners as in the preceding exchange. The triangle $uzb$ uses the two unused $u$-legs and the base $zb$. All other displayed edges are disjoint, since $z,t,b,c$ are distinct and none is an apex. This is again an enlargement. Thus for any owner marked on both legs, each leg gets exactly one mark, counting witnesses.

## Accounting

While some owner has just one marked leg, pay it and erase every triangle hit, together with its marks. After this process the owners still bearing marks have exactly two marked legs with one witness each. Call them the remaining owners. Each surviving red connector pairs two marked legs. First set aside half a unit at each leg of every such pair, and select one leg of that pair for payment.

Consider a remaining owner $vzt$ with a blue mark at $z$ and a red mark at $t$. Use partner notation $wzb,utd$ as above. The two connectors $v\to w$ and $vu$ differ, so necessarily $b=d$. The red partner $utb$ is itself a remaining owner. Its mark at $b$ must have a partner that shares either the apex $v$ or the secondary base endpoint $z$ with $vzt$.

The first choice would require a leg $v\to b$. Its owner would receive a red mark there via $u$, hence be a remaining owner. But originally that leg also received a mark via $w$, since the triangle $vbw$ has legs $v\to b,w\to b,v\to w$. This contradicts uniqueness of the original mark for any owner still marked on both legs. Therefore the partner is $wzb$, by uniqueness of the base $zb$. The edge $uw$ cannot be red, since $uvw$ would then be a page on the leg $vw$. Thus $u\to w$ is a leg.

Consequently the two mixed owners $vzt,utb$ are paired via a red connector, and their other marks arise from triangles $vzw,ubw$. The residual triangle $vuw$ pairs the two connector legs $v\to w,u\to w$ by a red connector. Neither of these legs has been paid during the erasures, since that would erase one of $vzw,ubw$. Thus one of these connector legs has been selected for payment by the red-pair rule. At most one of $vzw,ubw$ still requires payment. Pay its marked leg if necessary, charging half a unit to each of the two mixed owners.

Owners with two red marks have already spent their unit. Owners with two blue marks and the same partner apex can pay their single shared connector, at cost one. Every remaining owner with two blue marks and distinct partner apices has the excluded configuration by the first exchange. This proves the claim.

Without the exclusion one can spend a further unit per such remaining owner by paying both marks. It therefore suffices to handle this remaining obstruction. It does not imply that any occurrence precludes a cover.
