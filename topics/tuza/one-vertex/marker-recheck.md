# Independent recheck of the clique rank bound

**Editorial note.** The hashes refer to the drafts supplied for review. The [posted rank proof](marker-cliques.md) includes the changes to Sections 3 and 4, the endpoint clarifications and exposition changes from the [second report](marker-recheck.md). The [first report](marker-review.md) explains which original arguments failed. Only the covering lemma from the separate distant-edges draft is used and included here.

26 December 2026. Agent-assisted mathematical review. I read the proposed argument before consulting any review and did not use an earlier verdict. I checked `marker-cliques-revised.md` at SHA-256 `2c6790b49877abafb42d49c5c76f512e3f12af88dc606289ba4ae7e0d417b8d1`.

**Verdict.** Theorem 1, Lemma 2 in its stated case, and Corollary 3 follow. I found no gap in the four-clique, five-clique, or external-triangle cases. The conclusion is conditional on the link setup in a first failure of the joint assertion. It gives no resolution of Tuza's inequality or of the possibility of a pair meeting every maximum packing. I made no novelty assessment or Lean or Rocq check.

The inputs I needed are the [definition of first failure](https://github.com/ProgramComputer/open-math-research/blob/168b6b53d350fb30bf2783c3790db2d91e019755/topics/tuza/one-vertex/joint-local.md), Proposition 1 of [the triangle reduction](markers.md), and the elementary packing and covering arguments of [the covering argument](clique-cover.md). No part of the two-component argument or the distant-edges theorem is needed. I checked the cited observations against [Ruilin Shi's first-failure lemmas](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L135-L246) and [the proof for a triangle deletion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2493-L2574). Shi's residual is obtained by deleting a triangle's edges. The residuals in Corollary 3 are different.

## Scope and proof structure

Here is my independent derivation. It also gives a way to make the proof self-contained. Two observations shorten the case analysis. The same three triangles with a common tip occur twice. Also, a four-clique containing the anchor explains the only possible difficulty in prescribing a unit cover in the last case.

Write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the least number of edges meeting all triangles. A triangle component consists of the edges in a maximal connected family of triangles under adjacency by a shared edge. A graph is classified if every such component is a four-clique or a five-clique. The joint assertion is $\tau\le 2\nu$, with equality only for classified graphs. We use a finite simple first failure $G$, so $\tau(G)\ge 2\nu(G)$ and every proper subgraph satisfies the assertion.

In a four-clique the packings of maximum size are single faces and opposite edges form a minimum cover. In a five-clique deleting a four-cycle leaves two edge-disjoint triangles. Three triangles would leave one edge, impossible by parity of degrees. A minimum cover is the set of edges inside the parts of a partition into a triple and a pair, optimal by Mantel's theorem. Thus either type permits a specified cover edge and can avoid any two incident edges in a maximum packing. A five-clique can avoid any two edges because they extend to a four-cycle.

### What comes from the first failure

For clarity, here is a derivation of the exposure facts used in the reduction, following Shi. Call a clique edge exposed if it is in a triangle outside the clique. By additivity over triangle components and minimality, $G$ consists of one unclassified triangle component.

Put $n=\nu(G)$. For a triangle $abc$ let $J=G-E(abc)$. Then $2n-3\le\tau(J)\le 2\nu(J)\le 2n-2$. Equality at the upper end would make $J$ classified. At least two edges of $abc$ must have outside triangles, or one extra cover edge suffices. Outside triangles on different edges with different tips could be packed together with $n-1$ triangles of $J$. Each clique component contains at most one of $a,b,c$, so it need avoid at most two incident edges. Thus all tips coincide at $d$, which gives all three outside triangles. If any of $ad,bd,cd$ is on a triangle of $J$, pay it in its clique and add its opposite in $abcd$. Otherwise $abcd$ is an entire triangle component of $G$. Both cases contradict first failure. Thus $\tau(J)=2n-3$. In particular two edges $ab,ac$ of a four-clique $abcd$ cannot both be unexposed, since $bc,ad$ would cover all lost triangles.

In either clique type no minimum cover of the clique contains all its exposed edges. Indeed, deleting its edges would force equality in the remaining graph by combining covers and packings. An outside triangle on an exposed edge could then be appended to maximum packings of the clique and the classified remainder by avoiding one edge and two incident edges respectively. There is an exposure since $G$ is one unclassified component.

If $ab,ac$ in a five-clique $abcde$ are unexposed, delete the two edge-disjoint triangles $abc,ade$. The edges $bc,ad,ae,de$ cover every lost triangle, so the remainder is classified. Some retained edge between $\lbrace b,c\rbrace$ and $\lbrace d,e\rbrace$ is exposed by the preceding paragraph, say $bd$. Its clique component $K$ in the remainder meets the five-set precisely at $b,d$, since the retained four-cycle has no triangle. Only $bd$ can be exposed in $K$ on restoration. Indeed an outside triangle on $by$ with $y\in K-\lbrace b,d\rbrace$ would require $ya$ or $yc$. The former exposes $ab$ and the latter puts $c$ in $K$ via $ydc$. At $dy$ the corresponding alternatives are $ya$ and $ye$, with the same contradictions via $ab$ and $ybe$. This violates the preceding paragraph for $K$. Hence the unexposed edges form a matching in both clique types.

Now suppose $xz$ is an edge, $T=G[N_G(x)\setminus\lbrace z\rbrace]$ is bipartite and $M$ is a maximum matching in $T$ with $\alpha\beta\in M$ such that $z$ sees both ends. Put

$$
S=\alpha\beta z,\qquad F=G-x-(M\setminus\lbrace \alpha\beta\rbrace),\qquad h=\nu(G)-|M|.
$$

Call the edges of $S$ bases and an outside triangle at a base a page. For the rank proof we need the following facts.

1. At least two bases have pages in $F$, by exposure in the four-clique on $x$ and $S$. The deleted matching edges avoid the terminals.
2. For each base $e$, no clique triangle component of $F-e$ contains a remaining base $ij$. In such a component choose $p$ missing $x$, possible since only two neighbors of $x$ other than $z$ can occur in a clique by bipartiteness. No triangle on $ip,jp$ can be gained through $x$ or a deleted matching edge. If restoring $e$ created such a triangle, $p$ would see the third terminal, which already sees the other endpoint of $ij$. This puts the third terminal in the component before restoration, impossible. Thus $ip,jp$ would be adjacent unexposed edges in $G$.
3. A cover of $F$ extends by the deleted matching edges, $xz$, and the edges from $x$ to a minimum vertex cover of $T$, at cost $2|M|$ by König's theorem. A packing of $F-e$ extends by $|M|-1$ triangles at the deleted matching edges and the triangle on $x,e$. By 1 and 2 the graph $F-e$ is unclassified. Hence

$$
2h-1\le\tau(F)-1\le\tau(F-e)\le 2\nu(F-e)-1\le 2h-1.
$$

4. In every four- or five-clique $Q$ containing $S$ in $F$, each $d\in Q-S$ misses $x$, since otherwise $\alpha,\beta,d$ give a triangle in $T$. Every edge from $d$ to $S$ retains all its triangles. At least two have outside triangles by exposure in $G$. This also excludes a clique component containing $S$. Thus $F$ is unclassified, and 3 gives $b=\nu(F)=h+1$, $\tau(F)=2b-2$ and unavoidability of each base.

The numerical equalities alone do not supply 2 or 4. The example with three four-cliques around $S$ in the triangle reduction explains the role of 2.

### The covering argument

Take a collection of edge-disjoint four- and five-cliques of maximum rank $r$, with weights one and two. Call them units. Distinct units meet in at most one vertex. An external triangle lies in no unit, so it uses at most one edge, called a contact, of each unit. Other edges are free. Two external triangles conflict if they share an edge or use opposite contacts in a four-clique unit. Otherwise they are compatible. A single external triangle or a compatible pair extends by $r$ packed triangles chosen independently in the units.

For pairwise conflicting external triangles one can choose unit minimum covers plus at most one extra edge to cover the family. I checked the stronger prescriptions in Section 1 as follows.

* With at least two contacts in an anchor, pay all its edges. Opposite contacts are paid automatically. With three contacts the extra edge remains available.
* With a free anchor, all members share an edge with it. Opposite conflicts between them would put two vertices of the free anchor in one unit, impossible. Triangles sharing an edge pairwise have a common edge or are faces of a four-clique. Indeed for two triangles on a common edge a third avoiding that edge must join the tips to one common endpoint. This forces every other member onto the same four vertices. The four-clique has a contact by maximality. Pay that contact and add its opposite.
* With anchor $vxy$ having exactly one contact $xy$ in $P$, choose any minimum cover of $P$ containing $xy$. Unpaid triangles use $vx$ or $vy$. For unpaid $vxa,vyb$ with $a\ne b$, the only possible conflict is via $xa,yb$ opposite in $P$. The mixed pairs would put $vx$ or $vy$ in a unit. Thus $P$ is the four-clique $xyab$, and $v$ sees all four vertices. At least one of $va,vb$ belongs to a unit, since otherwise one could enlarge $P$ to a five-clique. For every such pair prescribe each of these edges that is in a unit. The choices are consistent because two distinct edges from $v$ to $P$ cannot lie in the same other unit. Each prescription uses an edge of a two-contact member having its other contact in $P$. Unpaid triangles now share a side or all use one edge to a common tip, so one extra edge suffices.

A useful consequence is that one may prescribe a minimum cover of a unit $Q$ if the family has an anchor meeting $Q$ in at most one vertex and **no four-clique containing the anchor has two vertices of $Q$**. Only the free and one-contact cases could require a choice in $Q$. The former would exhibit just such a four-clique. In the latter case an extra prescribed edge $va$ in $Q$ would give the four-clique $vxya$.

### Ranks and forcing

The rank cannot reach $b$ since a unit packing can avoid any single edge. When $r<b$ some external triangle exists. A triangle or compatible pair forces an edge if every extension by unit optima uses that edge. In extending one external triangle by unit optima, the only forced edges are its own and the opposites of its contacts in four-clique units. If $S$ is inside a unit this cannot force all three bases. If $S$ is external a different external triangle can force at most one base. A direct base and a contact opposite another base would put all three terminals in the latter unit. Two opposite contacts forcing different bases would make their units share both a terminal and the point where the contacts meet.

Thus $r=b-1$ would require $S$ alone to be external. Deleting one base then leaves any remaining base with a page in an intact clique component, contradicting 2 above. For $r=b-2$ there must be a compatible pair, or the covering argument contradicts $\tau(F)=2r+2$. Every compatible pair must force all bases in every extension.

One common observation handles two cases below. Suppose $A$ is a triangle whose edges are all free or all in a unit $Q$, and $t$ sees its three vertices from outside $A$ and outside $Q$ when present. An external triangle avoiding the edges of $A$ and of $Q$ when present cannot conflict with all three triangles formed by $t$ and an edge of $A$. It would have to use or oppose at least two distinct spokes from $t$. Two direct spokes yield an edge of $A$. A unit containing a spoke meets $A$ just at the spoke's endpoint there. Thus an opposite contact misses any different spoke. Opposites of distinct spokes also miss one another since their units are distinct and already share $t$.

### When a unit contains the bases

For a five-clique $Q$ with extra vertices $d,d'$, fact 4 gives outside triangles on $di,d'j$ with distinct terminals $i,j$. Their contacts are disjoint, so they share at most their outside tip. Opposite contacts in another unit would put two vertices of $Q$ in that unit. Hence the pair is compatible. The complement in $Q$ of the cycle $d,i,j,d',d$ avoids both contacts and $ij$, contradicting forcing.

Let $Q$ now be the four-clique on $i,j,k,d$ with $S=ijk$. Use $X_i,X_j,X_k$ for the outside tips on $di,dj,dk$. A spoke is active if its tip set is nonempty. At least two sets are nonempty. Any external triangle $Z$ avoiding all edges of $Q$ conflicts with every other external triangle. Otherwise one can choose a face other than $S$ avoiding the at most one contact in $Q$. The face and the pair then use at most two bases altogether. Each $Z$ has at most one contact or its own edges would pay for all conflicts within the budget.

If $ij$ has an outside page with tip $t$, at least one of $di,dj$ has a tip. It must be $t$. For instance with another tip on $di$, the pair is compatible and the face $djk$ misses $ik$ in the extension. Thus $dt$ exists and $X_i=X_j=\lbrace t\rbrace$. The common observation with $A=dij$ excludes every $Z$. A second base with an outside page forces the same tip and $X_k=\lbrace t\rbrace$. Then all external triangles have the same tip. Incident contacts give a shared edge to that tip, and disjoint contacts are opposite. Otherwise pay $dk,ij$ in $Q$ and add $dt$.

Suppose no base has an outside page. The tip sets are disjoint. If no $Z$ exists and just two spokes are active, pay one in $Q$ and add the other. With three active spokes choose one tip on each and pack the three triangles and $S$. Every other unit sees at most one contact or sees only contacts at $d$. A four-clique avoids all contacts at $d$ and a five-clique avoids any two. To prevent a packing of size $r+3$, every tip triple must therefore occur with $d$ in one five-clique unit. Fixing two tips and varying the third keeps that unit fixed by a retained edge to $d$. Thus all tips occupy at most four positions. Pay a singleton set's edge to $d$ in the five-clique, another spoke in $Q$, and the last spoke separately.

If a $Z$ exists, write $m=\sum |X_i|$ over the terminals. All $2m$ outside edges of the spoke triangles are different. Since $Z$ has at most one contact, it can have at most one opposite conflict. Thus $Z=quv$ with exactly one vertex $q$ in $Q$, and $2\le m\le3$. Any opposite contact must be $uv$, as the unit containing an outside edge meets $Q$ only at its endpoint there.

* If $q=d$, an opposite contact could only oppose a terminal edge $it$. Then $u,v\in X_i$ and every direct conflict is also on that spoke, missing a second active spoke. So all conflicts are direct, $m=2$, and $Z=duv$ is unique for the two tips on $di,dj$. Pay $di$ in $Q$ and add $dv$ for $v\in X_j$.
* If $q=i$ is a terminal, direct conflicts occur only at $i$. A different active spoke $dj$ must use the opposite of $uv$. This cannot be $jt$, since $u$ would see both $i,j$ outside $Q$. Hence it is $dt$, forcing $u,v\in X_i$ and $t\in X_j$. Now $m=3$ and every $Z$ must be this same $iuv$, since only $i$ has two tips. Pay $di$ in $Q$ and $dt,uv$ in the unit on $d,t,u,v$.

All these choices contradict the cover or packing number.

### When the bases form an external triangle

For this case use $a,b,c$ as vertex names. A compatible pair omitting $S$ must force some base $ab$ jointly, since each member forces at most one individually. Both triangles have contacts in the unit $Q$ of $ab$, and neither uses $ab$. To force $ac$, where $c$ is the third terminal, one triangle must contain $a$. Indeed the unit of $ac$, if present, meets $Q$ only at $a$, and every edge of either triangle touches $Q$. Likewise the other triangle must contain $b$. Write the contacts as $ad,bd'$. Now only the first can force $ac$, and it must contain $ac$ because an opposite contact in another unit would miss $Q$. Likewise the second contains $bc$. The triangles are $adc,bd'c$ with $d\ne d'$ by compatibility. In a four-clique the contacts are opposite. In a five-clique the cycle $d,a,b,d',d$ allows the unit packing to miss $ab$. Both outcomes contradict the requirements. This verifies Lemma 2.

So the external triangles other than $S$ form a pairwise conflicting family $\mathcal H$. An external page on a contact base would cover the family by the anchor argument with the base itself paid, also meeting $S$. Hence no such page exists.

If all bases are free, pages on distinct bases with different tips are compatible, since opposite contacts would put two terminals in one unit. Two books have pages, so all pages share one tip and all three pages occur. The common observation with $A=S$ excludes any further member of $\mathcal H$. At least one spoke is a contact by maximality. Pay it in its unit and add the opposite base.

With at least two contact bases, their units are distinct. A free anchor needs at most one unit prescription, leaving another for $S$. A three-contact anchor allows an extra payment for $S$. A two-contact anchor missing a base unit also suffices. For a one-contact anchor in a base unit $P$ on $ab$, the only possible further prescriptions would require its remaining vertex to see all of $P$. That vertex would have to be $c$ to avoid an external page on $ab$. Then a second contact base, say $ac$, has an external page through any $w\in P-\lbrace a,b\rbrace$ because its unit meets $P$ only at $a$. For a one-contact anchor outside the base units any further prescription would give a two-contact member missing some base unit. Thus in either one-contact case a base can be paid independently. What remains is a family of triangles with two contacts each in the same two base units. The contacts all meet at the common terminal, so no opposite conflicts occur. The pairs of other vertices are pairwise intersecting edges of a bipartite graph, hence form a star. One edge covers the family and a unit pays for $S$.

Finally let $ab$ in $Q$ be the sole contact base. A free base has a page, say $acv$. If all such tips are outside $Q$, no four-clique containing this page has a second vertex $w$ of $Q$. For $w=b$ the triangle $abv$ is an external page on a contact base, and otherwise $acw$ gives a tip inside $Q$. The prescribed-cover observation above therefore allows $ab$ to be paid in $Q$.

If instead $v\in Q$, both $acv,bcv$ are pages. Pay $cv$ in its unit with its opposite when applicable, or as one extra edge. Unpaid members must use $ac$ or $bc$ because a single contact in $Q$ cannot agree with or oppose both incident edges $av,bv$. Any other tip $w$ on $ac$ forces $aw,bv$ opposite in $Q$ by conflict with $bcv$. The other potential opposite pairs would put a free base in a unit or share $c$. The same holds with $a,b$ exchanged. Hence if there is another tip, $Q$ is the four-clique on $a,b,v,w$. At least one of $cv,cw$ is in a unit or $Q$ could be enlarged. They cannot belong to the same unit since $vw$ is in $Q$. Thus we can pay both, with at most one extra edge, and pay $ab$ in $Q$. This exhausts the cases and proves the rank bound.

### Corollary and exposition

For $R=F-e$, $\nu(R)=h$ and $\tau(R)=2h-1$. Deleting one or two more edges leaves cover number at least $2h-3$, hence packing number at least $h-1=b-2$. Classification would give a clique collection of that rank, now excluded. With one edge deleted the better cover lower bound $2h-2$ and strict inequality force the packing number to stay $h$. If a pair meets every maximum packing it drops to $h-1$, so strict inequality forces cover number $2h-3$. These are precisely the claims of Corollary 3.

For readability I recommend stating the four inputs to the rank argument separately, defining individual forcing as quantification over all choices of unit optima, and using the common-tip and prescribed-cover observations above. In Section 3 the two branches headed “There is a page” and “No base has an outside page” should explicitly start as conditional cases. Avoid using $b$ for both a terminal and a packing number. In Section 4 make explicit that the spare payment after a three-contact anchor can be spent on any base, even in a unit with an already specified minimum cover. These are expository suggestions. None changes the verdict.
