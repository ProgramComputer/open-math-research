# Independent review of the paired remainder and the two elimination theorems

Agent-assisted mathematical review, 26 December 2026, for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Verdict.** I found no gap in [Theorems 1 and 6 on the paired remainder](paired-remainders.md), [Theorem 1 on successive bipartite links](near-elimination.md), or [Theorem 1 on an initial pair of vertices](pair-elimination.md). I checked their supporting lemmas, the order of the implications and the hypotheses of the earlier results used. These are partial results on Tuza’s conjecture. The last theorem establishes the inequality and its equality cases for the stated class. The second theorem describes the case one below equality for a different class. None of the three results requires a bound on the rank of a clique collection in the remainder. This review makes no priority claim and gives no Lean or Rocq verification.

## Inputs and thresholds

I checked Ruilin Shi’s working paper of 12 December 2026 at commit `1a37944d654785dbfb68e5c51976d264e706f6dd`. A [first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L141-L175) is a failure of the joint assertion, without isolated vertices, that satisfies the assertion on each subgraph with fewer edges. In particular $\tau(G)=2\nu(G)$, $G$ is unclassified and each edge lies in at least two triangles. Triangle components use adjacency by shared edges. I used the earlier [simultaneous matching result](simultaneous.md), including its restriction on covering $T$, and [the classified packing comparison](paired-links.md) as lemmas. Shi’s density theorems and computer-assisted estimates are unnecessary here.

Write $s=|M|+|N|$ and $h=\nu(G)-s$. I obtain the following bounds by extending a packing and a cover of each remainder separately.

| Remainder | Triangles appended | Extra cover cost | Bounds |
| --- | ---: | ---: | --- |
| $R$ | $s$ | $2s+1$ | $2h-1\le\tau(R)\le 2\nu(R)\le 2h$ |
| $R_t$ | $s-1$ | $2s-1$ | $2h+1\le\tau(R_t)\le 2\nu(R_t)\le 2h+2$ |

The bipartite sides pay for all triangles at one center, and $xz$ pays for the triangles using both. The matching edges paid separately number $s$ or $s-2$. In the second packing the two removed triangles release both spokes needed for $xzt$. Thus the packing numbers are $h,h+1$ by integrality. Classification of $R_t$ would let a maximum packing avoid its two incident restored edges. That would exceed $h$ in $R$. Only after excluding classification of $R$ as well can one conclude that the cover cost rises by exactly two.

## Excluding a classified smaller remainder

I checked [Shi’s endpoint condition](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L257-L261) and the [exposure argument for cliques in a first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2500-L2517). Both are applied in $G$. For example, for a clique component of $R$ the exposures under consideration are the new triangles in $G$ outside that clique.

* A matching edge away from $t$ cannot join two of its neighbors, since $t$ belongs to both bipartite links. Thus deleting $x,z,u,v$ in the full link at $t$ gives exactly the smaller link. A five-clique through $t$ would have at least two vertices outside both links. Edges among them cannot gain exposures. Three such vertices already violate the exposure condition. In the two-vertex case the two required exposures at the vertex exclusive to $L$ must use its same matching edge. The other endpoint then forms an old outside triangle with those two vertices.
* The two old paths of pages with distinct tips $p,q$ have four distinct edges. Neither tip can equal either partner, since the two bases are missing. Each clique sees at most one old edge of a page. Opposite contacts can only be $up,vq$, and their clique would contain $pq$. The old triangle $tpq$ forces $t$ into this clique, a contradiction. Thus classification permits a maximum packing avoiding all four edges. This argument works again after deleting a triangle whenever all four old edges survive.
* With just one common tip $w$, a clique containing $tw$ could be paid there. If $uv$ exists it remains in $R$ since the two matchings already use $tu,tv$. Then $uvw$ lies in a different clique, where $uv$ can be paid. These choices meet all new triangles at the old cost, even including $tuv$. Thus $tw$ lies on no old triangle.

I checked the remaining link cases directly. Two nonadjacent vertices having the same two neighbors violate the endpoint condition by matching both to those neighbors. If $uv$ exists, both partners are exclusive. With $tu$ having no tip, $u$ has neighborhood $\lbrace x,v\rbrace$, ruling out that neighborhood for any isolate of the smaller link. The pair $z,v$ is forbidden there by bipartiteness. If both bases have tips, only $w$ touches either partner among the isolates. In either case the only additional possible isolate $q$ has neighborhood $\lbrace x,z\rbrace$.

If $uv$ is absent and $tu$ has no tip, $u$ has exactly the neighbors $x,z$. To increase the cover cost, some path $twv$ must have both edges outside all clique components. Otherwise choose a cover edge per affected component. Two paths using different edges of the same clique would force both $t,v$ into that clique. Thus $w$ is isolated in the smaller link and has neighbors $x,v$ in the full link. This forces $v$ to miss $x$ and leaves no other isolate. The cases with the partners interchanged follow by exchanging $x,z$ as well.

Here is my check of the matching and cover choices. In the table “both” in the second column means that both bases have tips, and $q$ may be absent unless specified. The partner seeing both centers is named $u$ when exactly one does.

| $uv$ | Tips | Other condition | Matching | Cover |
| --- | --- | --- | --- | --- |
| present | none at $tu$ | | $xu$ and $zq$ if possible, otherwise $xu,zv$ | $x,v$ |
| present | both | | $uw$ and $zq$ if possible, otherwise $uw,zv$ | $x,v$ |
| absent | none at $tu$ | | $zu,xw$ | $x,v$ |
| absent | both | $q$ present, $u$ sees $z$ | $xq,zu,vw$ | $x,z,w$ |
| absent | both | neither partner sees both centers | $uw$ and $zq$ if possible, otherwise $uw,zv$ | $x,v$ |
| absent | both | $q$ absent, only $u$ sees both centers | $xu,zv$ | $z,w$ |

In each row the listed edges are disjoint. Every edge on the small vertex set outside the matching has a listed endpoint in the cover. The only further partner contacts possible are at a paid vertex. The unpaid center, if any, touches at most one vertex per remaining three-clique. Paying that vertex, or any vertex when there is no contact, and matching the opposite edge covers the rest at equal cost. This contradicts the endpoint condition for a nonempty matching. The surviving case has both partners common, $uv$ absent and a unique common tip. On a cycle of the two matchings the tip propagates along every edge. It has no matching edge itself. Hence at each cycle vertex the only triangles through the edge to the tip use its two matching partners. This makes the whole even cycle a component of the link at the tip. A perfect matching there and one side of the cycle now violate the same condition. This also rules out $h=0$, since a triangle-free $R$ would be classified.

## The four labels and triangle deletion

A missing label yields two minimum side covers whose union meets $T$. The simultaneous matching theorem excludes this for every choice of the bipartitions. Given a minimum cover of $R$, the cost increase of two requires missed pages on each single base. If only one tip can be used between them, paying $tw$ meets both pages, and $uv$ is already paid whenever it exists because $uvw$ is old. Hence distinct tips can be chosen.

I checked that the label count in Theorem 6 applies to every possible use of an old edge of $B$. A common endpoint can contribute only its label or the complementary one. Two common endpoints are adjacent, and the third vertex must lie in neither link. An exclusive endpoint contributes at most its unique partner’s label. In the borderline case of one common endpoint $a$ and two exclusive ones, the latter are in different links. An exclusive endpoint can use only the edge between the exclusive vertices, because the edge to $a$ has both ends in its link. The page then forces its common vertex to have the label of $a$ in both coordinates. At most three labels occur in every case.

For a missing label the four old edges survive. If $B$ belongs to a maximum packing then $\nu(R-E(B))=h-1$ by removing or appending $B$. Under classification one could avoid those edges, append both pages and $B$, and reach $h+2$ in $R_t$. Finally [Shi’s one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2378-L2413) requires the joint assertion on all subgraphs of the near-tight graph, which holds by first failure. Its free two-edge path with the unavoidable edge gives a packed triangle whose deletion would leave all classified components intact. This proves single-edge avoidance.

## Successive bipartite links

The order restricts to every subgraph, and the first vertex of a four-clique could never be deleted. The hypothesis of [Aparna Lakshmanan, Bujtás and Tuza, Theorem 3, §2, p. 384](https://doi.org/10.1007/s00373-011-1048-8) ensures every link is bipartite. The proof here requires only the successive order. I checked the following steps without the first-failure machinery.

1. A pairwise edge-intersecting triangle family in a four-clique-free graph has a common edge. If the packing number is two and a packed pair is vertex-disjoint, all triangles split into two such families by which packed triangle they meet in an edge. Otherwise any triangle missing the common vertex of a packed pair must contain an opposite edge of one member and a vertex of the other. This gives a four-clique. At cover cost at least three, every triangle therefore runs through one vertex. Its link has matching number two and vertex cover number at least three. An odd cycle must be a five-cycle. A chord makes a triangle and any further edge permits a matching of size three. Isolated vertices in this link are immaterial to triangle support.
2. Discarding edges off the support keeps the order and both invariants. If the first link has matching number $m=h=\nu(G)$, each chosen outside triangle on a used base has tip outside the link. Distinct matching bases keep these triangles edge-disjoint even with coincident tips. Combining them with a matching on the remaining link gives the same number as the constructed cover by König’s theorem. This contradicts $\tau\ge 2h-1$ for $h\ge3$.
3. If $m<h$, the remainder has positive cover cost at least $2(h-m)-1$. Induction and $\nu(R_M)\le h-m$ force both bounds to be attained. Every maximum matching edge must occur off the center, and using spokes only for the link minus the paid matching forces a disjoint matching of the same size. An outside triangle using edges from both matchings would be inside the bipartite link. The two remainder covers plus $m$ spokes thus cost at most $m+2$ when $h-m=1$, strictly too little for $m\ge2$.
4. When $h-m=2$, each matching lies in the opposite wheel. If a spoke belongs to it, the center and the other matched vertices must see the deleted vertex. The rim neighbors seeing that vertex are independent and number at most two, so the matching has size one. Otherwise its size is at most two. At least three wheel faces survive in both remainders. Their common vertex determines the center. The distinct rim cycles share exactly three edges, since a four-edge path has only one completion.
5. At $m=2$ the shared edges form a path of length two and a disjoint edge. The two completions join each end of the path to both ends of that edge in their union, creating a forbidden triangle in the center’s link. At $m=1$ each removed edge is a spoke. The shared path has length three and each completion has a single extra vertex. On the path $a,b,d,e$ the vertices $a,b,e$ meet all edges of both cycles. The first link has matching number one and two different edges at the shared center $c$, so bipartiteness forces every edge there to contain $c$. The three spokes and $yc$ cost four instead of the required five.

## An initial pair

A first failure inside the proposed class must retain $x,z$ and $xz$. Without both centers, the restricted order works after any remaining center is deleted first. Without their edge the same applies, since the first center then has bipartite link. Triangle-free subgraphs satisfy the joint assertion vacuously. Every four-clique in the original graph must contain both centers, and five-cliques are impossible. Consequently classification gives precisely the claimed equality cases. The [four-label construction](parity-obstruction.md) satisfies the order requirement because, after deleting both centers, the original base graph is triangle-free and the added vertices are independent.

The smaller paired remainder inherits the order. Its packing number is positive and it has no unavoidable edge, leaving only a five-wheel as support. Any bipartite subset of the wheel of size at least four consists of four rim vertices and is connected. Extra edges in $G[T]$ cannot destroy connectivity. By [Corollary 2](simultaneous.md), some $t\in T$ lies outside the wheel.

Restoring one edge increases the cover number by at most one. Restoring both costs two, so each alone costs one. If a page on one base has both marks outside the wheel, a different tip on the second base allows an extension by two pages because at most one other mark needs avoidance. Thus the second base has a unique tip. A different tip on the first base exists by Lemma 5. The same extension forces the sole page of the second base to have a wheel mark. Each such mark belongs to a minimum wheel cover by choosing one rim edge and the two alternating internal vertices of the remaining rim path as spoke endpoints, with rotations. This contradicts the single restoration cost.

All pages therefore use a wheel edge at the partner. The wheel neighbors of $t$ in $R$ are independent because $t$ is off the support. Each partner needs at least two distinct marks, forcing the same two neighbors for both partners. A center partner is impossible since any two spokes can be paid in a minimum cover by omitting two nonadjacent rim vertices among the other three. Distinct rim partners cannot share a pair of rim neighbors. This completes the check independently of any stronger bound on the remainder.

## Reproducible finite check

I used Python 3.13.5 and the standard library. Run the following block with Python 3.9 or later, with assertions enabled. It visits all $2^{21}$ labeled graphs on seven vertices, identifying graphs with the same set of triangles. Isolated vertices include the smaller orders. It suffices to inspect nonempty triangle families. The program tests the larger finite range where every four-clique contains both designated vertices $0,1$. Equality with nonempty support in this range requires just the four faces of one four-clique, since any two such cliques share the designated edge. It tests the one-below-equality description throughout the four-clique-free subrange. These tests supplement the arguments above and do not assume the general conjecture.

For each triangle family the packing recursion skips or takes the first triangle. The cover recursion tries each edge of the first triangle, deleting all triangles it meets. The wheel test counts incidences. Five triangles through one vertex with five other vertices each occurring twice give a simple 2-regular link on five nonisolated vertices, necessarily a cycle.

```sh
python3 -B - <<'PY'
from itertools import combinations
from functools import cache
from collections import Counter

V = range(7)
def edges(S):
    return list(combinations(S, 2))
B = {e: 1 << i for i, e in enumerate(edges(V))}
def mask(S):
    return sum(B[e] for e in edges(S))
triangles = {mask(T): T for T in combinations(V, 3)}
four = [mask(Q) for Q in combinations(V, 4)]
@cache
def solve(F):
    if not F:
        return 0, 0
    t = F[0]
    def skip(e):
        return solve(tuple(s for s in F if not s & e))
    return (max(solve(F[1:])[0], 1 + skip(t)[0]),
            1 + min(skip(e)[1] for e in B.values() if e & t))
seen = set()
counts = Counter()
for graph in range(1 << len(B)):
    F = tuple(t for t in triangles if graph & t == t)
    if not F or F in seen:
        continue
    seen.add(F)
    K = [q for q in four if graph & q == q]
    if any(not q & B[0,1] for q in K):
        continue
    h, cost = solve(F)
    assert cost <= 2*h
    assert (cost == 2*h) == (len(K) == 1 and len(F) == 4)
    if K:
        counts['paired'] += 1
        continue
    counts[h] += 1
    common = any(all(t & e for t in F) for e in B.values())
    wheel = (len(F) == 5 and
             sorted(Counter(v for t in F for v in triangles[t]).values())
             == [2,2,2,2,2,5])
    assert (cost == 2*h-1) == (common or wheel)
    if cost == 2*h-1:
        counts['book' if common else 'wheel'] += 1
print(counts)
PY
```

The program completed without an assertion failure. Among the 151,672 distinct nonempty four-clique-free families, the counts for packing numbers one through four were 581, 30,289, 105,220 and 15,582. The near-tight cases consisted of the 581 common-edge families and 504 five-wheels. A further 40,987 families had at least one four-clique and all such cliques contained the designated edge.
