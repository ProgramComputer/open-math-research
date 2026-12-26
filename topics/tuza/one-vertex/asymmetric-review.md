# Independent review of the asymmetric link condition

26 December 2026. Agent-assisted mathematical and readability review of [Sections 1–7](asymmetric.md) and [the example check](asymmetric-test.py). The reviewed SHA-256 prefixes are `3bc06bdf251f` and `d54cbfb51bcd`, respectively. I also reviewed [the two-endpoint argument](activation.md). For [the marking argument](marking.md) I used commit `08712a56daf4d1b94322a2f28294a87980b458b1`.

**Verdict.** Pass for Theorem 1 and the Section 7 separations. I found no gap under the two stated hypotheses. The choice of endpoint may depend on the deleted common neighbor. The bound of two common neighbors applies only to edges whose endpoints both have initially nonbipartite links. This proves a special case of [Tuza’s conjecture, restated in §1.3, Conjecture 1, p. 6](https://arxiv.org/pdf/1410.8807v3#page=6). The unrestricted conjecture remains open. There is no Lean or Rocq verification or priority assessment here.

## First failure and missing spokes

The proof of Lemma A in the two-endpoint note uses only one fixed endpoint, so the implication in Section 1 holds. Both new hypotheses pass to subgraphs of the base. If a first failure omits $z$, every link is nonbipartite by the ordinary matching reduction. Each link vertex then has degree exactly two by the common-neighbor bound and the two-triangle minimum. On a cycle of length $2q+1$, the $q+1$ unmatched edges include a consecutive pair covered by one vertex. This gives a cover of size $q$. Even cycles give the same bound with a perfect matching.

If $t$ misses $z$ and $tu$ is bad, deleting any common neighbor leaves $u$ of degree at most one in the reduced link at $t$. The earlier local matching observation rules out bipartiteness there. Thus the link at $u$ becomes bipartite on each such deletion. The same degree argument forces its spoke to exist. Initially active neighbors of $t$ already have both properties. If none existed the link at $t$ would consist of cycles. Starting from any such active neighbor, the descent of marking Lemmas 2–3 uses only spokes of the successive centers and partners of $t$. They all exist. Each partner becomes available after deleting the current center. No assumption of universality enters this descent.

Once $z$ is universal, absence of initially active vertices would leave only paths and cycles in every base link. Choosing one odd cycle for the match to $z$ works as stated. Paying $z$ in the full link covers all its edges to the other components. On each remaining path start the alternating matching at an end edge, so at most as many edges remain as were matched.

## The two stopping rules

In Lemma A restoration produces exactly one triangle. The missing spoke excludes $z$ and the previously deleted common neighbor accounts for one of the two permitted common neighbors. Availability of $t$ makes both links there bipartite, including the augmented one. If the matching number stays fixed, the cover extension to $R+yt$ contradicts (1). Otherwise removing the new edge $yv$ from a maximum matching of the augmented link leaves a maximum matching of the original link missing $v$.

Both $yv$ and $yz$ belong to $D$ since $y$ was absent from the original link and its spoke exists. The packing extension in $R+yt-yz$ needs $yv$ and cannot use $yz$. Deleting both therefore lowers the packing number of $D$. Tightness and the bound on the smaller graph force a cover loss of two. A minimum cover containing $yv$ extends at cost $2r$ and meets even the unique restored triangle. This contradiction uses no availability of $y$.

In Lemma B the switch to $yuz$ requires the spoke of $u$ alone in the remainder. The new instance still lacks exactly the target spoke. If $u$ is unavailable after deleting $y$, both $u,t$ are initially inactive and $y$ was their common neighbor. The hypothesis now supplies availability at $t$, as required by Lemma A. Otherwise the descent continues on fewer vertices.

## Comparing the two links

**Initialization and marking Lemmas 5–6.** The initial matching is nonempty since $xz$ belongs to at least two triangles. An unmatched base neighbor gives the additional triangle used in the earlier proof. The second triangle at an initially active $y$ follows from the degree observation. At an initially inactive $y$ an odd cycle leaves an edge after deletion of $x$. The opposite edge cannot be a matching payment because that would give a triangle in the link of $x$. The minimization and endpoint argument therefore apply. In marking Lemma 5 every link edge still has an endpoint available after deleting $y$. The perfectness, spoke avoidance and matching-only arguments remain valid. Marking Lemma 6 applies through the existence of an unavailable exposable vertex. This yields availability of $t$ after deleting $y$. Its actual link in $R$ is then bipartite since $yt$ is absent. The proof correctly avoids assuming that its augmented link is bipartite.

**Disjoint exposable sets.** The two packing extensions use only $zw,uw$ and $zu$, respectively, in $D$. When $t$ is initially active, the common neighbors lie on one side of the appropriate bipartitions and marking Lemma 7 applies. If $W_y$ is a singleton, the cover at $y$ pays for all other restored base triangles, and $T_t-w$ has matching number $s-1$ because all maximum matchings cover $w$.

In the remaining case the second exposable $w'$ is initially inactive and has degree exactly one in $T_t$. Its forced edge survives the removal of $uw$ from the chosen matching. Indeed $w'\ne u$, since otherwise $ww'$ would be an edge of both links. Thus $N$ contains a forced edge, and König’s theorem gives a cover of $T_t-N$ of size at most $s-1$. The four extra payments include $yt$, so there is no need to control which side contains the other common neighbors. The total is at most $2p$. These estimates give (1) with only $zw$ missing. If $u$ is unavailable after both deletions, it was unavailable already upon deleting $t$ alone. Hence $w$ is available after deleting $t$ and remains so, satisfying Lemma A. Otherwise Lemma B applies.

**Common exposable vertex.** In the equality argument the two actual links suffice. Each matching payment in $N$ can be tested separately, since the center triangles are covered independently of those payments. The switch to $taz$ is compatible with $ytw$. For an edge $bv$ outside $N$ missing $w$, the edge remains in $D$ by disjointness of the links. Its available endpoint $b$ is unmatched. Maximality forces $v$ to be matched, and the endpoint argument makes $v$ unavailable. Its partner $a$ is therefore available. Replacing $av$ by $bv$ preserves the exposure of $w$ and the vertex set used to test availability. The new remainder differs only by restoring $av$ and deleting $bv$. Thus $v$ is the only base neighbor of $b$ in $D$. Packing $bvz$ forces a minimum cover containing $vz$, contradicting the endpoint argument for $av$.

**Last cases.** One payment $tw$ replaces at least two for $s\ge2$. At $s=1$ the absence of extra edges also saves a payment. The only possible extra edge is $wv$, which survives in $D$. A minimum cover containing it would save the vertex cover payment at $t$, so $wv,wz$ can be avoided simultaneously by tightness. No triangle in $D$ uses $az$. The three added triangles are pairwise edge-disjoint, avoid the matching triangles at $y$, and give $(k-p)+r+3=k+1$. At $s=0$ a second base neighbor permits the single-spoke avoidance extension. In its absence $yz,wt$ cover all triangles at $t$, yielding the last saving.

## Independent separation check

I ran the two documented commands with Python 3.13.5. They returned 376,949 nonempty profiles in the original example and 1,384,659 nonempty weighted profiles for the five shared center classes. The second program tests 52 vertices, eight bad edges and 45 permitted ordered pairs of deletions. The split classes in the code preserve all adjacencies between the identified vertices. In the weighted argument every shared vertex contributes once in each copy and every private vertex twice in one copy. A globally eligible vertex remains eligible upon restriction to either copy containing it. Summing therefore compares twice the global eligible count with twice the global cover size. A nonempty cover restricts nontrivially to at least one copy. The criterion agrees with [Eriksson’s Definition 2.3](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=4) and [Shi’s Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269).

I independently built the two tripartite constructions on labeled vertices, then identified the two $U$ vertices, $z$ and one vertex in each of $V',L_V,R_V$. The result has 52 vertices and 352 edges. The only nonbipartite base links are those of the two members of $U$ and the four members of the two copies of $V$. On each bad edge either common-neighbor deletion repairs exactly the $V$ endpoint. For every alternative exception all remaining links are initially nonbipartite, and an edge from $z$ to a surviving member of $U$ has more than two common neighbors. Thus no alternative exception recovers the earlier two-endpoint condition. I recomputed every marking closure and obtained the same 45 eligible pairs, all with complete closure.

For an independent endpoint test, grow subsets $X$ of each link by adding vertices in order, pruning if any induced degree exceeds one. For each nonempty surviving subset compare the weight of its external neighborhood with its own weight. The eligible vertices for any cover induce maximum degree at most one and all their external neighbors must lie in that cover. Positive difference for every such subset suffices. I checked all 46 private links directly with unit weights and the six individual shared centers in one old copy with the stated weights. The private checks gave 20,012 subsets and least difference one. The shared checks were as follows.

| Center | Number of centers | Subsets per center | Least weighted difference |
| --- | ---: | ---: | ---: |
| Member of $U$ | 2 | 313 | 1 |
| Shared member of $V'$ | 1 | 106 | 1 |
| Shared member of $L_V$ or $R_V$ | 2 | 98 | 1 |
| $z$ | 1 | 13,716 | 10 |

These checks establish the stated distinctions between the tests. The theorem does not depend on them.

## A small illustration of why the endpoint may vary

For exposition, the following example from this review isolates the quantifier in Theorem 1. Take two disjoint wheels with rims of length five and hubs $u,v$. Choose a rim vertex $a$ at $u$ and a rim vertex $b$ at $v$. Add exactly $uv,va,ub$ to get $H$, then add a universal $z$ to get $G$. Every rim link in $H$ is a star. The link at $u$ is a five-cycle with the path $a,v,b$ attached at $a$. The link at $v$ has the analogous path attached at $b$. The only bad edge is $uv$, with common neighbors $a,b$. Deleting $a$ repairs only the link at $u$, and deleting $b$ repairs only the link at $v$. Deleting a different exceptional vertex from $G$ leaves one wheel intact with $z$ adjacent to all of it. The edge from $z$ to its hub is then bad with at least five common neighbors. Thus no choice of exception permits a fixed endpoint on each bad edge. This small illustration addresses the quantifier alone. Section 7 supplies the separate matching obstruction.

## Readability

The opening explains both obstacles and Sections 3, 5 and 6 address them separately. The most useful addition would be the sentence in Section 5 explaining why $w'\ne u$ before concluding that its forced edge lies in $N$. In Section 2 state that on an odd cycle the unmatched edges consist of a consecutive pair and otherwise disjoint edges. These are explanatory suggestions. The existing proof supplies the necessary hypotheses.

**Response.** Sections 2 and 5 now include the suggested explanations.
