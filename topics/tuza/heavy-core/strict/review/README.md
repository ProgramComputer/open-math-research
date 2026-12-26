# Independent review of the strict heavy-edge criterion

26 December 2026 UTC. Agent-assisted mathematical and computational review by a separate OpenAI Codex agent. This was an open review of a partial theorem. No Lean or Rocq proof was claimed or checked.

**Verdict.** I find no remaining gap in [Theorem 1, Proposition 4 and Corollaries 2, 3 and 5](../strict.md) after the corrections below. In a finite simple graph containing a triangle and no four-clique, seven-degeneracy of the spanning graph of edges in at least three triangles suffices for $\tau\le 2\nu-1$. The local classification applies to all link orders under the two specified minimality hypotheses. Its two exceptional links obstruct the matching reduction. This gives no existence claim about a minimal failure. The unrestricted [Tuza question](https://github.com/ProgramComputer/open-math-research/issues/343) remains open.

## Statement and scope

I checked the definitions and the original author's restatement in S. Aparna Lakshmanan, Cs. Bujtás and Zs. Tuza, [*Small Edge Sets Meeting all Triangles of a Graph*](https://doi.org/10.1007/s00373-011-1048-8), [§1, p. 382, unnumbered conjecture and reference 16](https://www.academia.edu/54638779/Small_Edge_Sets_Meeting_all_Triangles_of_a_Graph). Set the upper bound on packing size to the maximum number of **edge**-disjoint triangles. This gives precisely the target $\tau\le2\nu$ for an **edge** transversal. I confirmed [Tuza's 1990 citation](https://doi.org/10.1007/BF01787705) via [Crossref](https://api.crossref.org/works/10.1007/BF01787705). The publisher did not serve the abstract to this reviewer. I did not retrieve the 1984 proceedings page.

* [Puleo, v3, §4, pp. 9–10](https://arxiv.org/pdf/1308.2211v3#page=9), Definitions 4.1–4.2 and Lemmas 4.3–4.4, gives the matching and cover rule on a union of link components and the general edge reduction. [Eriksson, v1, 8 December 2026, Theorems 1.1–1.3, pp. 2–3](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=3), states the endpoint version for a minimal violation and classifies the nine-vertex obstructions. In his notation the first short link is $B_9-P_3$. I compared these statements without relying on Eriksson's computational or formal verification.
* The [working manuscript shared by Ruilin Shi, 12 December 2026](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1465-L1493) already gives the strict four-clique-free argument that leaves a triangle after deleting the matching and selected spokes. This is more directly applicable than its [Lemma 2.3 on a joint minimal failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269). Its [enumeration through order eleven](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1550-L1584) contains **both** short links. I rebuilt that enumeration below. The paper also [reports an order-twelve extension](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2029-L2039) and [strictness for maximum average degree at most 399/37](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2295-L2298). Neither external claim was needed or independently checked here.
* [The earlier heavy-edge criterion](../../heavy.md) supplies the path accounting and the theorem about deleting degree-five vertices. The additional result here is a restriction across **arbitrarily many degree-two link vertices**, grouped by at most eight vertices of higher degree. It yields the strict seven-degeneracy theorem, the component obstruction under deletions and the mixed ordering criterion. This comparison does not establish priority. I supplemented [the source screen](../sources.md) on 26 December 2026 with indexed searches for Tuza, heavy degeneracy, codegree, strict four-clique-free bounds and the named authors, GitHub repository searches for "tuza conjecture" and "Tuza triangle heavy", and a GitHub issue search for "Tuza heavy K4-free". The indexed query "Tuza heavy packing degenerate triangle site:x.com" returned no relevant result. Direct X access was outside this review, so that check is incomplete.

For example, take $K_{n,n}$ with parts $A,B$, where $n\ge14$ is divisible by seven. Add seven independent vertices $z_i$ indexed modulo seven, each adjacent to every vertex of $A$. Partition $B$ into seven equal blocks. Each vertex of block $i$ also sees $z_i,z_{i+1}$. This tripartite graph has minimum degree $n+2$. Each edge between $A$ and $B$ is in two triangles, and each edge at a $z_i$ is in either $n$ or $2n/7$ triangles. Removing $B$ from the heavy graph therefore peels vertices of degree two and leaves $K_{n,7}$. The heavy degeneracy is exactly seven. This illustrates the difference from heavy five-degeneracy and ordinary density bounds. It makes no novelty claim for this family.

## Mathematical checks

1. For setting 2 a four-clique would be a proper edge restriction with $\tau=2$ and $\nu=1$, since the distinguished nonisolated vertex belongs to none. An edge in only one triangle can be handled by deleting that triangle, appending it to the residual packing and buying its other two edges. If no triangle survives, three edges suffice for packing number at least two. With packing number one, two triangles sharing an edge and a third avoiding it force a four-clique. This proves the claimed minimum multiplicity. In either setting a nonmatching edge of the link exists by minimum degree two. A second triangle on that edge has third vertex outside the link and survives the reduction. This supplies the strictness needed in setting 2.
2. On a cycle containing terminals, each even segment uses its initial endpoint in cyclic order and each odd segment uses neither. The matching covers all internal vertices. The number of remaining internal edges is one less than the number of matched edges on each segment. The saved unit per segment buys every terminal spoke, even when both ends represent a single terminal. Only terminal vertices may have link edges leaving the cycle. A terminal-free cycle is a whole component and two consecutive unmatched edges share one cover vertex in the odd case. Consequently the edges touching degree-two vertices form a forest. Every maximal chain ends at terminals since no degree-two vertex can be a leaf. A loop or parallel pair after suppression would lift to a cycle. No terminals at all would force a cycle.
3. A terminal may be used by a matching and still require payment at another incidence. The sets $W,R$ correctly allow overlap. With every spoke selected for deletion, $I$ lists the omitted **payments** only. Avoiding $R$ covers the boundary edges of all paths, and the direct edges between omitted payments must themselves be matched. There are $h-|I|$ terminal payments and $r+|M_0|$ available units. This proves (1). A nonempty link under consideration always yields a nonempty deletion.
4. With one tree one leaf can be spared. With two trees a nonadjacent cross pair suffices. If all cross pairs are edges, one such edge and an omission suffice. A singleton may be matched and omitted at once. An even leaf can be spared by rooting at another leaf used in the cross match. If all leaf edges are odd in a tree of at least three vertices, the spared leaf, its parent and the other matched leaf lie in three distinct even-edge components. Root those components there and all others arbitrarily. This frees both endpoints of the spared leaf edge for its own matching and keeps the matched leaf free for the direct edge. Two odd two-vertex trees permit two cross matches.
5. The length-four witnesses cover the whole link minus the matching. Further even extensions preserve this property by the corrected subdivision argument below. The permutation exchanging the two outer paths preserves the set of direct edges. The independent code also checks both outer paths separately.
6. Heavy status persists in supergraphs. Therefore a minimal failure of Theorem 1 satisfies setting 2, contradicting the local bound. In Corollary 2 the case of a single packed triangle and a four-clique is valid because every face meets the other faces, while a triangle outside that clique would miss at least one face in edges. For Corollary 3 let $s$ count the strict components. Their supports are edge-disjoint and every residual triangle lies in a unique component. Hence $\tau(G)\le |D|+2\nu(G-D)-s$ and $\nu(G)\ge\nu(G-D)+\nu(D)$. A strict violation gives $s\le |D|-2\nu(D)-1$. This is zero for a single edge or a triangle.
7. For Corollary 5 use the earliest vertex outside the original degree-five set of a minimal violation with isolates discarded. [The earlier heavy-edge theorem](../../heavy.md) gives six later heavy neighbors, so this vertex lies on no four-clique in the ambient graph. Every vertex in a five-vertex link missing at most one edge belongs to a triangle of that link, hence every neighbor of a degree-five vertex lies on a four-clique. The earliest vertex has no degree-five neighbor, so Proposition 4 gives eight **later** heavy neighbors. I read the [earlier review and its dependency checks](../../heavy-review.md) and reran both earlier scripts. The counts were 169,366 normalized cases and 6,280,682 labeled cases. The present argument uses that reviewed theorem as a premise.

## Independent computation

The supplied C++ code adds every independent neighborhood, so deleting the last vertex proves completeness up to relabeling. Its pruning bound is necessary since each added path can meet at most two degree deficits. The search allows direct edges parallel to paths. A new omission has at most one earlier omitted neighbor because their induced edges must form a matching. The forced edges must use distinct available endpoints. Branching on the first free vertex covers every completion. I found no skipped case in this implementation.

[The independent program](independent.cpp) instead generates labeled graphs by deciding individual edges and rejecting any addition that closes a triangle. It marks the entire permutation orbit of each fresh graph. For each resulting representative it enumerates all direct edge subsets, retaining matchings $M_0$, and all subsets $I$ independent after removing $M_0$. It stores $|M_0|+|I|$ by the two exact masks of matching endpoints and omissions. Repeated writes to the same cell give the same score. Maximizing over submasks in each bit position yields the best possible score for any allowed pair of masks. A lookup on the complements of $W,R$ thus tests precisely (1).

The program separately tries all sets of $r$ pairs and accepts forests by repeatedly peeling leaves. Each removal makes one endpoint isolated, so the edge can never be removed twice. For each forest it tries all four endpoint choices per path, discards repeated uses, and groups the rest by the parities they realize. Each combination of direct graph and forest is tested at full degree, without partial degree pruning. A simultaneous permutation identifies each exception using the five-cycle blowup description of the direct graph.

| Terminals | Labeled direct graphs | Direct orbits | Labeled forests with at least three components | Patterns after degree and parity tests | Exceptions |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 2 | 2 | 0 | 0 | 0 |
| 3 | 7 | 3 | 1 | 0 | 0 |
| 4 | 41 | 7 | 7 | 0 | 0 |
| 5 | 388 | 14 | 56 | 36 | 0 |
| 6 | 5,789 | 38 | 556 | 8,845 | 0 |
| 7 | 133,501 | 107 | 6,777 | 778,021 | 0 |
| 8 | 4,682,270 | 410 | 99,100 | 146,547,850 | 2 |

[The independent link check](links.py) enumerates sets of $m$ edges with $2m$ endpoints and tries all $m$-vertex sets as covers. Smaller covers can be padded. For the short links the required edges are the unmatched edges touching the matched vertices. The numbers of failures by positive matching size were $(14,60,88,36)$ and $(18,108,260,240,64)$, totaling 198 and 690. For each expanded link the test requires **all** unmatched edges to be covered. It found a witness for each of the four length profiles $(4)$, $(4,2,2)$, $(2,4,2)$ and $(2,2,4)$.

## Reproduction

Use a C++17 compiler with the bit-count and trailing-zero builtins and Python 3.10 or later, with assertions enabled. I used Apple Clang 21.0.0 and Python 3.13.5. Start in the directory containing the proof, one level above this review. Both comparisons should be silent. The two independent programs should give the counts above and print the expanded-link witnesses.

```sh
x=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -pedantic compressed.cpp -o "$x/test"
"$x/test" > "$x/compressed.log"
diff -u compressed.log "$x/compressed.log"
python3 -B exceptions.py > "$x/exceptions.log"
diff -u exceptions.log "$x/exceptions.log"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic review/independent.cpp -o "$x/audit"
"$x/audit"
python3 -B review/links.py
(cd .. && python3 -B heavy-check.py | diff -u heavy-check.log -)
(cd .. && python3 -B heavy-review.py)
```

For the separate attribution check I inspected [the pinned source](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse_Certificates/reduce_jointgen.cpp) and ran the commands below using curl and the same compiler. The generator returned 4, 2 and 210 survivors at orders 9, 10 and 11. A relabeling sends the short links in the proof to the masks below, with bit $j(j-1)/2+i$ representing $ij$ for $i<j$. The independent Python script verifies both identities.

```sh
url=https://raw.githubusercontent.com/shiruilin2026/tuza-conjecture/1a37944d654785dbfb68e5c51976d264e706f6dd
curl -sSfL "$url/Tuza_Sparse_Certificates/reduce_jointgen.cpp" > "$x/reduce_jointgen.cpp"
c++ -O3 -std=c++17 "$x/reduce_jointgen.cpp" -o "$x/reduce_jointgen"
"$x/reduce_jointgen" 11 > "$x/shi.log"
awk '$3 ~ /^222/ || $3 ~ /^2/ && $1==9' "$x/shi.log"
```

| Order | Mask | Images of vertices in order starting at zero |
| ---: | ---: | --- |
| 9 | 27632108976 | 1 2 5 6 3 4 8 7 0 |
| 11 | 14700557038805280 | 9 10 3 4 7 8 5 6 0 2 1 |

## Corrections and readability

The initial subdivision argument for an unmatched edge $uv$ with $u$ paid added $bv$ on the new path $u,a,b,v$. This could match $v$ twice. I raised this objection and verified the repair. Match $ab$ and pay $b$. The two outer edges are covered by $u,b$, and the new matching edge uses only fresh vertices. If $uv$ was matched, replacing it by $ua,bv$ and paying $a$ also works. In each case the matching and cover sizes increase by one.

The revised proof also handles an initially triangle-free graph explicitly in Corollary 2, states the whole-link hypothesis for subdivision, requires Python assertions, and credits the earlier strict reduction and link census. I checked these changes. The exposition explains the accounting before the enumeration. The main distinction for readers is between deleting a spoke and paying for it, especially when its terminal is used on a matched path. The explanation above makes this explicit. No unresolved mathematical or computational objection remains.

Reviewed SHA-256 prefixes were 3b1d307bcdde for the proof, 4c6f1f84fcb4 for the source comparison, c76477b65b27 and 6b4f9859e5e8 for the two supplied checkers, and c2e20e641c1c for the external generator.
