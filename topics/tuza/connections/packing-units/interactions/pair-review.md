# Independent review of the matching lemma

Agent-assisted mathematical review, 24 December 2026. **Pass.** I checked the proposed matching lemma in `marks.md`, including the case in which the two pairs of tips share a vertex. This is a statement about the exceptional owners of one maximum packing. It requires no forest hypothesis and survives any initial unit payments. It does not bound all the remaining demands in Tuza's conjecture. I used no Lean or Rocq verification.

## Applicability of the outside-tip argument

I checked the use of `forest/deficit.md` against the unit properties in `../units.md`. Here a page uses two edges of $R$, which may themselves be packed by units. This distinction matters for the exchange.

* If units through $a$ and units through $b$ never share an edge, the two required incident edges on each side can be freed independently. On one side a unit containing both can avoid both. Otherwise repack the unit of each packed edge, with one unit also avoiding any edge shared by the two. That extra edge meets the prescribed edge at the common vertex. The four- and five-clique packings in the forest argument handle precisely these prohibitions.
* If two units on opposite sides share an edge, its ends are tips. There are at most two tips in any unit through $a$ or $b$. Each edge between tips there is shared with a unit on the other side, by containment of each triangle of $R$ in a unit. Three tips would therefore make an unused triangle. At least one endpoint of the shared edge lies outside the two exceptional owners, since the second exceptional base is missing from $R$.
* Use that endpoint for the new page. Unless two units containing the prescribed cross edges share an edge, one of the two units through the new tip can avoid the shared edge as well as its page edge. An extra unit for a packed cross edge cannot meet the opposite tip unit in an edge. Such an edge would have to join the same two tips, giving three common vertices with the unit on its own side. The two extra units cannot share an edge by the supposition. This confirms the repacking argument.
* When units on the two cross edges share $pq$, both tips are exterior. A five-clique on $a,c,p,q,h$ could avoid $ac,ap,pq$ with $aqh,cph$, while the other unit avoids $bd,bp$. This would augment the packing. Thus the forced units are four-cliques. The subsequent exclusions of $ad,bc$ use only triangles of $R$. No assertion about these edges in $G$ is required.

## Two marks at one owner

Both pairs must use the vertex opposite the unique active base of the common owner. Any tip on that base is exterior to at least one pair. After applying the outside-tip argument there, the two tips obtained cannot be both endpoints of the other exceptional base, since their joining edge lies in $R$. This licenses the second application. The cross-edge exclusions keep all four tips away from all six base endpoints. The two tip pairs cannot coincide, since the two units through $a$ would then share three vertices.

I expanded all eight proposed triangles into unordered pairs, both with four distinct tips and after identifying $r$ with $p$. In the latter case the four unit faces use the following edges.

| Face | Edges |
| --- | --- |
| $apq$ | $ap,aq,pq$ |
| $bdq$ | $bd,bq,dq$ |
| $aes$ | $ae,as,es$ |
| $bps$ | $bp,bs,ps$ |

The remaining triangles need the unit edges $ac,bf,cp,dp,ep,fp$ and the exceptional edges $va,vc,vb,vf,cd,ef$. All 24 edges are distinct. Splitting the common tip back into $p,r$ preserves distinctness, with $bp,ps,ep,fp$ becoming $br,rs,er,fr$. The four units have different owners, and every edge used belongs to a removed owner or was unused. This gives eight triangles in place of seven in either case. I found no gap requiring a correction.
