# Chosen leg hinges without reciprocal pairs

Reviewed partial theorem for Tuza #343, 24 December 2026. This concerns the pure type-one question in [AI Math Experiments, TUZA-18](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). [Independent review](../switch-review.md). The [extension to isolated reciprocal pairs](isolated.md) uses a further exchange. There is no formal verification or priority claim.

Let $P$ be a maximum triangle packing in a finite simple graph. Color packed edges blue and all other edges red. Each packed triangle is an owner. A page is a triangle with just one blue edge. Suppose that each owner has pages on exactly one edge, its base. The other two edges are legs, directed from their common vertex, the apex, to the endpoints of the base. Write $v:zt[x]$ for the owner $vzt$ with base $zt$ and chosen page $xzt$. Its hinge is $vx$. The notation prescribes a page, without ruling out other pages on the same base.

**Claim.** Suppose each owner can choose a page so that each hinge is a leg of another owner, and no two owners choose each other's legs as hinges. Then the bases and the distinct chosen hinges cover all triangles. In particular this packing satisfies the bound of two edges per owner on average. Several owners may choose the same hinge.

## Two contact rules

If two owners share a vertex, they share no other vertex. Their chosen pages can share only a red edge. When the shared vertex is a base endpoint of the first owner, that owner's tip cannot be a vertex of the other owner, since the edge to that tip is red. Thus if both bases contain the shared vertex, the pages intersect in an edge exactly when the tips coincide. If only one base contains the vertex the pages cannot meet in an edge. If neither base contains it, both owners have their apex there. Their pages can meet in an edge only if each tip lies on the other's base. This would give a reciprocal pair, excluded by hypothesis.

A triangle avoiding the bases must have two or three legs. There is no red triangle by maximality, and a triangle with just one blue edge uses a base. Each leg belongs to a different owner since two edges determine their triangle. If a chosen page of one such owner uses a red edge of this triangle, the triangle has just two legs. Its red edge joins the two nonshared endpoints of the legs. The tip of the page must be the endpoint on the other owner. The shared vertex of the legs must be the apex of the owner of the page, because otherwise the edge from this vertex to its tip would have to be red. Thus the other leg is the chosen hinge, and the triangle is covered.

Suppose now that a triangle escapes the proposed cover. Replace its owners by their chosen pages and the triangle. No page uses an edge of the triangle, so two of the pages must conflict or we have increased the packing size. By the first rule the corresponding legs have common head and the same tip. Write the triangle as $vzs$ with owners

$$
A=v:zt[x],\qquad C=s:zd[x].
$$

The six named vertices are distinct. The connector $vs$ is red or is a leg of an owner $F$. Let $B,E$ own the leg hinges $vx,sx$, respectively. These owners are distinct from $A,C$ and from each other. Indeed an owner containing two sides of $vsx$ would be $vsx$ itself, which has no possible base. This argument also separates $F$ from $B,E$. If $F$ exists its page avoids $x$. A base endpoint $x$ would require the owner to be $vsx$, and a tip $x$ would give a red edge to $v$ or $s$.

## Switching the owner of a hinge

Remove $A,C,B$ and also $F$ when present. Try to insert

$$
vzs,\quad vxt,\quad xzd,\quad
\text{the chosen page of } B,\quad
\text{the chosen page of } F \text{ if present}.
$$

The first three triangles are edge-disjoint and use only the removed blue edges and red edges. The page of $F$ avoids them because all their red edges in the blue-connector case are incident with $x$. Thus the page of $B$ must interfere.

If $B$ has apex $v$, its page omits $v$ and cannot conflict with the page of $F$ by the first rule. It must use one of $xz,xt,xd$. All three edges are red, so the tip of $B$ is one of $z,t,d$. The first two choices reciprocate $A$. This leaves $B=v:xw[d]$.

If $B$ has apex $x$, its page omits $x$. For red $vs$ the page must use $vs$, so $B=x:vw[s]$. For blue $vs$ the pages of $B,F$ must conflict. Hence $B=x:vw[y]$ and $F=s:vk[y]$ for some $y,k$. In both cases write $B=x:vw[y]$, using $y=s$ in the red case.

The same alternatives apply to $E$ after exchanging $v,s$ and $t,d$. The first alternatives cannot hold at both ends. Otherwise $B=v:xw[d]$ and $E=s:xq[t]$ have different tips at their shared base endpoint $x$, and neither page uses $vs$. Neither conflicts with a page of $F$ by the first rule. Removing $B,E$ and $F$ when present, and inserting their pages together with $vsx$, would increase the packing. The second alternatives cannot hold at both ends either. They would prescribe two different apices for $F$ in the blue case and a reciprocal pair in the red case. Renaming the ends if needed, we have forced

$$
B=x:vw[y],\qquad E=s:xq[t],\qquad
y=s\text{ if }vs\text{ is red},\qquad F=s:vk[y]\text{ otherwise}.
$$

## Switching one step farther

The hinge $st$ of $E$ is a leg of some owner $H$. It is different from all the owners just named. In particular $F$ cannot have third vertex $t$, since $vt$ belongs to $A$. Write $a$ for the third vertex of $H$. We have $a\notin\lbrace v,z,d,x,q\rbrace$ since $sv$ is red or belongs to $F$, and $sz,sd,sx,sq$ are already packed. In the blue case $a\ne k$ since $sk$ is packed by $F$.

Suppose $H=s:ta[p]$. Remove $A,C,B,H$ and insert

$$
stz,\qquad xzd,\qquad vxt,\qquad vwy,\qquad tap.
$$

Here $vwy$ is the page of $B$. The first three triangles are edge-disjoint. Their red edges $xz,xd,xt$ avoid that page since $B$ has apex $x$. The page $tap$ can use one of these red edges only if $p=x$, which reciprocates $E$. The pages $tap$ and $vwy$ cannot share a red edge either. In the red case $y=s$ and $tap$ omits $s$. In the blue case $t$ is distinct from $v,w,y$ since $vt$ is packed by $A$, $xt$ is red and $vy$ is red. A shared red edge would have to be $ap=vy$ or $ap=wy$. The first would require $p=v$, impossible since $tv$ is blue. The second would require $p=y$ or $p=w$. If $ty$ is red then $tvy$ is a page on the leg $tv$. If $tw$ is red then $txw$ is a page on the leg $xw$. Both are impossible. This gives an augmentation.

Suppose $H=t:sa[p]$. Remove $A,C,E,H$, together with $F$ when present. Insert

$$
vzs,\qquad xzt,\qquad sdx,\qquad qst,\qquad sap,
$$

and the page $vky$ of $F$ when present. The first four triangles are edge-disjoint. Their red edges are $xz,xt,xd,qt$ and possibly $vs$. The page of $F$ avoids these since it omits $x$ and $t$ and is used only for blue $vs$. The page $sap$ omits $t$ and cannot use $xz,xd$ since $a\notin\lbrace x,z,d\rbrace$. In the blue case $a\ne y$ since $sa$ is a base and $sy$ is the chosen leg hinge of $F$. Thus $ap$ cannot be $vy$ or $ky$, and the two inserted pages do not conflict. In the red case the only remaining conflict occurs for $p=v$. Then use $atv$ in place of $sap$. Its edges $at,tv$ are free legs of $H,A$, and $av$ is red and unused. This also gives an augmentation.

Both cases contradict maximal cardinality, proving the claim. The argument uses the extra hinge at $E$ and, in one case, the hinge at $F$. It leaves mixed instances with missing leg hinges and reciprocal choices open.
