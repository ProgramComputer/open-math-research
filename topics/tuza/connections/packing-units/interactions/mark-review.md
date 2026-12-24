# Independent check of the marking argument

24 December 2026. Agent-assisted mathematical review of the shorter finish in `active-review.md` and its inputs in `active/argument.md`. I did not develop either argument. I read the earlier review, so this is a separate check with the earlier verdict visible. No Lean or Rocq proof was claimed or checked. I make no priority claim.

**Verdict.** The marking argument and the additional saving for owners with several pages pass. The original draft gives the weaker bound $3k-a$. The shorter proof constructs a cover of all triangles using only packed edges. Its size is at most

$$
3k-a-r,
$$

where $P$ is **any fixed maximum** triangle packing in a finite simple $K_4$-free graph, $k=|P|$, $a$ counts its owners with a page and $r$ counts its owners with at least two distinct pages. A page meets the union of all packed edges in exactly one edge, on its owner. Pages chosen for different owners may intersect.

[Tuza's 1990 paper](https://doi.org/10.1007/BF01787705), [abstract reproduced here](https://www.researchgate.net/publication/226919344_A_conjecture_on_triangles_of_graphs), asks for an edge set meeting every triangle, of size at most twice an upper bound on the number of edge-disjoint triangles. I checked the reproduced abstract. The publisher's page was inaccessible during this review. Taking the upper bound to be the maximum packing size gives the strongest version. The new bound proves it when **some** maximum packing has $r\ge k-a$, and gives strict inequality for $r>k-a$. This includes packings with inactive owners. It leaves open the general problem, including the case of $K_4$-free graphs where every maximum packing has $r<k-a$.

## Reconstruction

1. **Inactive owners.** Select their $3(k-a)$ edges, then delete exactly those edges. Any packing of the remaining graph extends by all deleted owners. Hence the surviving packing is maximum. Each surviving page from the original graph persists. Every triangle of the remaining graph has the same packed edges as before, so the original counts $a,r$ remain valid. Equivalently, do all subsequent work on triangles avoiding the initial selection.

2. **The directed legs.** Use blue for packed edges and red for other edges. Pages on different edges of one owner with distinct exterior tips are edge-disjoint and would replace one triangle by two. A common tip on two bases makes a four-clique. Thus each active owner has one base, and every page tip is nonadjacent to the opposite vertex, called the apex. Select the bases. Direct both legs from apex to base. For two owners meeting at $s$, neither owner's tip belongs to the other owner. For either owner, if $s$ is its apex this follows from nonadjacency. If $s$ is a base endpoint, the tip is joined to $s$ by red, whereas both edges of the other owner at $s$ are blue. The two pages therefore share an edge exactly when their tips agree and both bases contain $s$.

3. **A forced pair and a forced page.** Each uncovered triangle has at least two blue legs. Zero blue edges would extend the packing, and one would be the selected base of a page. Two legs from one owner would force its selected base. Take any page of each of the two or three owners involved. They miss the legs. If there is a red edge, using it would require the tip of one owner to lie on the other, already excluded. Thus, unless two pages share an edge, the pages and this triangle would enlarge the packing. The collision forces two legs directed to the same head. There is just one possible such pair since the total indegree is at most three. **Fix one of their pages and vary the other**, keeping the uncovered triangle fixed. The colliding pair must remain the same and its tips must coincide for every choice. Each of the two owners therefore has exactly one page. This argument needs no uniqueness for the owner of the third leg.

4. **The marks.** For the pair $v\to z,w\to z$, call $vw$ the connector. When it is red mark both legs of the pair. When it is blue mark just the leg of the pair starting at the connector's tail. This rule marks a common-head leg in every uncovered triangle. Step 3 excludes every owner counted by $r$ from receiving a mark.

5. **Marks on both legs of one owner would augment.** Write this owner as $vzt$, with witnesses $vzw,vtu$ for the marks on $vz,vt$. Then $w\ne u$ by exclusion of the clique on $v,z,t,w$, and $w\ne t$, $u\ne z$ since the partner legs cannot reuse $zt$. Thus the witness triangles share just $v$. The partner owners $wzb,utd$ have distinct apices. Their pages are $xzb,xtd$, where $x$ is the common tip forced by step 3. The two base endpoint sets are disjoint. A cross identification would reuse $zt$, and $b=d$ would create a clique on $z,t,b,x$. These pages meet only in $x$.

   The three named owners each contain exactly one vertex of $\lbrace v,w,u\rbrace$, since $x$ is adjacent to $z,t,b,d$ and nonadjacent to $v,w,u$. Every blue connector is therefore owned by an additional owner. By the mark rule it points out of $v$. Let $D$ be the set of **distinct** such owners. Their pages omit $v$, so they avoid all red connectors. Each such page also omits $x$. Its base contains $w$ or $u$, to which $x$ is nonadjacent. It cannot share a red side with a partner page because those red sides use $x$. Distinct connector owners have common apex $v$, so their pages share no edge by step 2. If both connectors have one owner, a single page suffices and avoids both legs.

   Remove the three named owners and $D$. Add $vzw,vtu,xzb,xtd$ and one page per owner in $D$. These avoid the retained packing since each blue edge used belongs to a removed owner. Their blue legs and bases are distinct, and the red edges are disjoint by the preceding checks. This gains one triangle even when $D$ has zero or one member. It contradicts maximal cardinality.

6. **Cost.** The selected edges comprise $3(k-a)$ inactive edges, $a$ bases and at most $a-r$ legs. This proves the stronger bound without the conflict-graph degree argument. The mixed case with an incoming blue connector causes no gap. That triangle does not mark the leg at its incoming endpoint.

## Reproducible checks

I implemented the construction in [construction-review.cpp](construction-review.cpp) and checked each resulting edge set against the full triangle list, its containment in the packing, the unique forced tips and the stated cost. The program enumerates edge-disjoint triangle subsets in increasing triangle order, determines the maximum size, and traverses every subset of that size. Counts are over the given graph representatives without quotienting their packings by automorphisms.

Use a C++17 compiler with Clang or GCC bit-count builtins and assertions enabled. Obtain the [order-eight](https://users.cecs.anu.edu.au/~bdm/data/graph8.g6) and [order-nine](https://users.cecs.anu.edu.au/~bdm/data/graph9.g6) simple graphs from [Brendan McKay's collections](https://users.cecs.anu.edu.au/~bdm/data/graphs.html). From the directory containing the checker, run the following with the two input paths adjusted as needed.

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -pedantic construction-review.cpp -o construction-test
./construction-test activecheck/graph8.g6 activecheck/graph9.g6
```

Apple Clang 21.0.0 completed without assertion failures. See the [output](construction-review.log). The last two lines concern a separate ten-vertex test of a different theorem.

| Order | $K_4$-free graphs | Maximum packings in them | Packings with $r>0$ | Packings with $a<k\le a+r$ | Red connectors | Blue connectors |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 6,431 | 16,762 | 3,086 | 661 | 275 | 9 |
| 9 | 103,164 | 360,443 | 76,206 | 23,059 | 6,215 | 574 |

These tests check finite instances. The exchange proves the arbitrary-order claim. In an integrated proof, give $r$ in the statement, distinguish the connector from the marked leg, and retain the explicit set $D$ to ensure an owner with two outgoing connectors is charged once.
