# Independent review of edge deletion and the two-center obstruction

Agent-assisted review, 26 December 2026, for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Verdict.** I found no gap in [Theorem 1, Proposition 2 and Corollary 3 on edge deletion](peeling.md) or [Theorem 1 and Lemma 2 on the obstruction](parity-obstruction.md). I took the earlier structural results as lemmas and checked how the proofs apply them. Both results are partial. The obstruction concerns a packing at two specified vertices with a separate cover of the triangles it destroys. The constructed graphs satisfy Tuza’s inequality. No Lean or Rocq verification is claimed.

## Reproducing the finite checks

Use Python 3.9 or later with assertions enabled. From this directory run

```sh
python3 -B check_peeling.py
python3 -B audit_peeling.py
```

The first command prints the three rows in the deletion note. The [independent enumeration](audit_peeling.py) uses only the standard library and checks the counts below. Its last line reports 204 paired choices leaving a lost triangle unpaid. I ran both commands with Python 3.13.5.

## Hypotheses and deletion order

I compared the statements with Ruilin Shi’s working paper of 12 December 2026 at commit `1a37944d654785dbfb68e5c51976d264e706f6dd`. Its [triangle components](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L59-L66) use shared edges. The [joint assertion and first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L141-L151) agree with the deletion proof. An inclusion-minimal failure has no isolates, since removing an isolate changes neither invariant nor any triangle component. Every subgraph with fewer edges is proper. This is enough to apply the first-failure hypotheses without a density assumption.

* For an edge surviving in a subgraph, both reduced links shrink. The union tested in [Corollary 2 of the simultaneous matching result](simultaneous.md) has exactly the edges in those links. Thus a successful edge test cannot remove an edge of a first failure.
* A surviving triangle meets a restricted group in exactly the same vertices as before. The link condition persists after the same exception, or with no exception if that vertex disappeared. In the latter case retain one group member and temporarily omit any other vertex of the failure. Such a vertex exists since a failure contains a triangle. The remaining group stays outside the closure of the marks, contrary to [the marking theorem](joint-local.md#1-marking-at-equality).
* A successful sequence restricts after any legal initial deletion. Each restricted edge or nonempty group is still legal, and an empty step can be skipped. Induction gives success for every maximal sequence in the same system of rules. For a fixed exception, a legal group avoids all marks by induction. The unmarked complement at closure is itself legal if nonempty. Trying each exception and the no-exception case therefore suffices. The number of moves is bounded by the initial number of vertices plus edges.

A surviving $K_5$ prevents the first move that would damage it. Even after a temporary omission, each remaining clique vertex has a triangle in its link. Thus in Corollary 3 equality after the extra deletion permits only $K_4$ triangle components. In [the restoration argument](equality.md#6-the-extra-deletion), a maximum packing can avoid the old edges of any one restored page by taking the face opposite their common endpoint in each affected component. For two pages on distinct restored edges with different outside tips, each component contains at most one vertex of the restored triangle. All edges to avoid in that component meet this vertex. The two pages themselves share no edge. If at most one restored edge has pages, a single restored edge covers the restored triangle and all pages. If two distinct restored edges have pages but no such pair exists, all pages have the same tip and opposite edges cover the resulting $K_4$. The strict case has the required unit saving. No common apex for the components is needed.

## Separation and finite checks

For $m\ge2$ and $m<r<2m$ the matched pairs in $W$ can be deleted before all cross edges. The tripartite triangles are connected by single-coordinate changes, and each other triangle shares an edge with one of them. With a vertex omitted from $W$ its mate is the sole possible unmarked vertex. A triangle using one vertex from each of $A,B$ forces its mark. With any other omission or none every link already contains a triangle.

[Shi’s Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L261) excludes a vertex cover of cost at most the size of a nonempty link matching after removing the matching edges and ignoring edges disjoint from its endpoints. This is exactly Proposition 2’s test. In the link at a vertex of $W$, the two selected sets of size $s$ have all vertices matched on at least one side. The cyclic shift avoids the deleted edges when $s\ge2$, and $r\ge3$ supplies an alternative edge for $s=1$. In the other link, $2s\le 2m+r<4m$. Omitting a matched vertex in $I$ would use the whole budget on $2m-1$ vertices of $W$. Two different partners would force all of $W$, while at most one cross edge gives $s\le m$. Once all matched vertices in $I$ are included, an omitted matched vertex of $W$ forces the rest of $I$. The internal pairs incident to the $a$ cross edges cost at least $\lceil a/2\rceil$ more. This proves the strict bound in both links.

I inspected [the checker](check_peeling.py). Its ordered edge choices visit each matching once. At each uncovered edge every cover must choose at least one endpoint, justifying the two recursive branches. The link at a vertex of $B$ is isomorphic to the one at a vertex of $A$.

For an independent check I generated faces from triples in $W\times A\times B$ and from each matched pair of $W$ with a vertex in $A\cup B$. I reconstructed the edges and checked all vertex triples against this list. I grew the component across shared edges, enumerated possible groups among vertices with bipartite links for each exception, and checked the sequence starting with the pairs of $W$. For each link type I branched on leaving the first vertex unmatched or pairing it with each remaining neighbor. I minimized over vertex subsets using the set of edges hit by each subset. The last two columns list the link at a vertex of $W$ first and the link at a vertex of $A$ or $B$ second. A unit surplus means the minimum cover cost is exactly one more than the matching size. All other surpluses were larger.

| $(m,r)$ | Triangles | Deleted edges | Nonempty matchings | Unit surpluses |
| --- | ---: | ---: | ---: | ---: |
| $(2,3)$ | 48 | 35 | 111, 99 | 57, 51 |
| $(3,4)$ | 120 | 67 | 792, 1735 | 240, 136 |
| $(3,5)$ | 180 | 88 | 6555, 5647 | 1355, 1113 |

## Why the local payments fail

The two reduced links share no edge because $T$ is independent. Their perfect matchings are edge-disjoint even though they share the vertices of $T$. A triangle in the union cannot contain exclusive vertices of both links, since these are nonadjacent. The triangle list in the proof follows. Using different added vertices for different bases makes their triangles edge-disjoint, and a triangle on $xz$ uses no edge of that packing. This confirms the global equality $\tau=\nu=b+1$.

For Lemma 2, $r+a\le m$ because the additional distinguished vertex, when present, is unmatched. An omitted member of $D$ on each side forces at least $2(m-3)>m$ vertices into the cover. If all left members of $D$ are paid and $r>0$, some right member must be omitted at cost at most $r+a$. Any omitted left vertex lies outside $D$, so its pairs with all omitted right members of $D$ must be original nonedges. The missing two-by-two block bounds both omission counts by two in this case. Thus $m-2\le r+a$ and $r-a\le2$, impossible. The entire left side must be paid. For $r=0$ the empty and single-vertex cases give exactly $C=D$. In particular the only minimum covers of a whole reduced link are its two sides, by applying the lemma to a perfect matching.

Each packed base lies on $b>4m$ triangles through added vertices whose other edges are pairwise disjoint. Hence under the proposed budget the base itself must be paid. An unpacked base belongs to just one center triangle, so replacing a payment on that base by a spoke preserves the necessary coverage at the centers. The lower bounds from the two links then exhaust the budget. A packed triangle on $xz$ loses all four common-neighbor triangles. Without such a triangle, equality forces at least one perfect matching, with the same consequence. A row and a column cover only three of the four positions in $T$, and an empty matching contributes at most one position. The extra payment on $xz$ in the sharp example suffices because all lost triangles away from the centers use a packed base.

### Independent check at $m=7$

I constructed the graph directly and tested all vertex triples. It has 116 vertices, 2,279 edges and 8,194 triangles. The global packing and cover each have size 91. The two perfect matchings give 14 packed triangles. I checked that the stated 29 edges meet all 1,354 triangles sharing an edge with them.

I also enumerated matchings in one reduced link by assigning each successive left vertex either no partner or an unused right neighbor. I checked 80,706 matchings including the empty matching for $a=0$, and 118,124 choices of a matching and a missed distinguished vertex for $a=1$. For each case I tried all 128 subsets of the left side as the omitted vertices. The necessary right payments are precisely their neighbors among the edges under test. Taking only these right vertices gives the least cost for that choice on the left. I found no smaller cost than $r+a$. The following counts include every cover attaining that bound.

| $a$ | Matching size | Cases attaining the bound, counted with their covers |
| ---: | ---: | ---: |
| 0 | 0 | 1 |
| 0 | 7 | 4,800 |
| 1 | 0 | 4 |
| 1 | 6 | 28,800 |

For each fixed additional vertex or its absence, I kept the matching size and the two subsets of $T$ that are matched and paid. These determine all remaining common-neighbor requirements. There were three distinct choices without the additional vertex, and seven for each fixed vertex with it. Transposing the indices for the second link gives $3^2-1+4\cdot7^2=204$ nonempty paired choices. Every one left a lost triangle unpaid. These finite checks supplement the proofs for the full parameter ranges.
