# Independent review of the octahedral-link reduction

**Verdict, 2026-12-02:** the stated local lemma passes independent, agent-assisted mathematical review and exact computational replay. No gap was found. This is a supporting local lemma, not a proof of the degree-eleven case of Tuza's conjecture. **Lean/Rocq status: none.**

The reviewer took no part in developing the submitted search or its certificates. This was not a blind review: the assignment disclosed the intended result and earlier counts. The reviewer wrote [a separate checker](octahedral-independent-check.py), importing no submitted code. Its [machine-readable results](octahedral-independent-results.json) record input and checker hashes; [the run log](octahedral-independent-run.log) records progress and the final report.

## Exact statement checked

Let $G$ be a finite simple graph in which every edge belongs to at most four triangles. Suppose $d(x)=6$, the induced link $G[N(x)]$ is $K_{2,2,2}$, $u\in N(x)$ has degree eleven, and $G[N(u)]$ is connected. Then either $U=\{u\}$ or $U=\{x,u\}$ admits a triangle packing $S$ and an edge set $X$ such that:

1. $|X|\leq 2|S|$;
2. every triangle meeting $U$ contains an edge of $X$;
3. every packed edge with both endpoints outside $U$ belongs to $X$.

These are exactly the local reducibility conditions used in the submitted argument. For $G'=(G-X)-U$, a packing in $G'$ extends by $S$, while a triangle cover in $G'$ extends by $X$. Hence Tuza's inequality for $G'$ implies it for $G$. No maximum-degree condition on vertices other than $x,u$ is needed for this local statement.

## Reconstruction of all admissible local graphs

Use $x=0$, $u=1$, and its opposite $w=2$ in the octahedral link. The remaining neighbors $C=\{3,4,5,6\}$ induce $K_{2,2}$ with parts $\{3,4\},\{5,6\}$. The six private neighbors of $u$ are $B=\{7,\ldots,12\}$.

The link at $u$ has vertex set $\{x\}\cup C\cup B$. Its fixed edges are the four $xC$ edges and the four edges in $G[C]$. Each $c\in C$ already has degree three in this link, so it has at most one contact in $B$. Each $b\in B$ has its degree in $G[B]$ plus its contact multiplicity at most four. Connectivity is equivalent to every component of $G[B]$ having a contact in $C$, since the fixed five-vertex core is connected.

These are exhaustive necessary conditions. The screen may include configurations violating other ambient codegree constraints; including this larger family is harmless. No admissible ambient graph is omitted.

The only unspecified edges within these thirteen vertices are $wB$ edges. Since neither $uw$ nor any $xB$ edge exists, a $wB$ edge lies in no triangle through $x$ or $u$. Additional vertices have no edge to either marked vertex, because both full neighborhoods have been specified. Therefore checking the displayed local graph suffices in every ambient extension. Additional edges can preserve all chosen packing triangles, and cannot create a new marked triangle.

## Analytic branches

Take

$$
S_0=\{035,046,136,145\},\qquad X_0=E(G[C])\cup\{01,02\}.
$$

These four triangles are edge-disjoint. The four selected $C$ edges are all their spent edges outside $\{0,1\}$; $X_0$ covers every core triangle through either center.

If $G[B]$ has a perfect matching $M$, append the three triangles $1ab$ for $ab\in M$. At most four of the six private vertices have contacts, so choose a noncontact vertex $b$. Append $M$ and the five spokes other than $1b$ to $X_0$. This gives seven triangles and fourteen cover edges. A private-edge triangle cannot have both spokes omitted; a contact triangle has its private spoke selected. Every spent edge outside the centers lies in $X_0\cup M$. The independent checker explicitly verifies this construction for every one of the 71,896 admissible contact patterns on the 73 perfect-matching private graph classes.

If the private matching number is two and a size-two matching leaves two noncontact vertices unmatched, omit both their spokes. Those vertices are nonadjacent, since their edge would extend the size-two matching to size three. The same construction gives six triangles and twelve cover edges. The checker explicitly verifies it for all 14,636 patterns assigned to this branch.

For a WKE link at $u$, take a matching $M$ and a vertex set $Q$ with $|Q|\leq |M|$ and $E(G[N(u)]-Q)\subseteq M$. The triangles $uab$ for $ab\in M$ and the edge set $M\cup\{uq:q\in Q\}$ give the singleton reduction. The independent checker enumerates matchings first and searches for a vertex cover of the link with the matching edges removed. This differs from the submitted search over $Q$. Both branches at an uncovered edge are exhaustive for vertex covers; all matchings are enumerated by the fate of the least available vertex. All 24,200 assigned patterns receive an independently checked singleton certificate after symmetry transport.

## Exhaustive finite screen

The independent checker generates all $2^{15}=32,768$ labelled simple graphs on six vertices and identifies all 27,449 with maximum degree at most four. For each graph6 record from `geng -q -D4 6`, it computes the set of edge masks obtained under all 720 permutations. It checks that these sets are disjoint and their union is exactly the labelled bounded-degree universe. Thus the 122 generated classes have independently checked exhaustive coverage; nauty completeness is not an unchecked assumption at this order.

Private matching numbers zero, one, two, three occur in respectively 1, 5, 43, 73 graph classes. For every class, the checker enumerates all $7^4$ contact choices, filters by the private-vertex degree conditions and the component-contact connectivity test, and obtains 111,448 admissible patterns. The perfect-matching branch covers 71,896. On the 39,552 remaining patterns it reproduces the submitted partition exactly:

| Branch, applied in this order | Patterns |
|---|---:|
| Size-two matching leaves two noncontacts | 14,636 |
| WKE neighbor link | 24,200 |
| Residual pair-certificate cases | 716 |

WKE decisions were independently computed on 1,530 symmetry classes, including 1,474 positives and 56 negatives. Repeated decisions are transported by actual private-graph automorphisms and four-cycle symmetries.

## Orbit quotient and residual certificates

The residual rows involve sixteen private graph types. The checker independently enumerates their automorphism groups and all eight automorphisms of the common four-cycle. It compares the resulting canonical contact keys, multiplicities, private edges, and full residual-row set with the submitted files. All 716 rows partition into exactly the submitted 56 orbits.

For every submitted certificate, the checker reconstructs the local edge set from the private graph and contact list and compares it with the stored edges. It checks distinct cover edges, cover membership in the graph, $|X|\leq2|S|$, triangle validity, pairwise edge-disjointness of $S$, containment of every spent edge outside the marked pair in $X$, and coverage of every triangle through either center. Packings may include triangles avoiding the centers; the definition allows these, provided their edges are selected in $X$.

All 56 certificates pass. The checker then uses the explicit inverse permutation for each residual row, transports its orbit certificate, and rechecks every condition on that row's reconstructed graph. All 716 transported certificates pass. Packing and cover sizes among the 56 representatives are:

| $|S|$ | $|X|$ | Orbits |
|---:|---:|---:|
| 7 | 14 | 4 |
| 8 | 15 | 2 |
| 8 | 16 | 18 |
| 9 | 17 | 3 |
| 9 | 18 | 26 |
| 10 | 19 | 1 |
| 10 | 20 | 2 |

Together with the analytic and WKE branches, this explicitly replays a valid reduction for every one of the 111,448 admissible patterns. The local lemma follows by relabelling any six-vertex private graph into its independently covered class.

## Reproduction and dependencies

Run from the topic's repository root:

```sh
python3 topics/tuza/review/octahedral-independent-check.py \
  --geng /absolute/path/to/geng \
  > topics/tuza/review/octahedral-independent-run.log
```

The check uses only the Python standard library; Python 3.13.5 was used. The submitted search programs are hashed for identification but are not imported or executed. Only the three submitted result files supply the candidate residual partition and certificates, and their contents are independently compared with reconstruction.

The existing repository verification record identifies the generator source as the [lonnen/nauty mirror](https://github.com/lonnen/nauty), revision `30199e042566a365834ae8979cd71ea1d74f0e2d`, built with `./configure --enable-tls` followed by `make -j2 geng`. This review did not rebuild nauty or independently establish the source checkout's revision: the local source directory has no Git metadata. It checked the local `config.log` configuration and `nauty.h` version (`NAUTYVERSIONID 26040+HAVE_TLS`) and records these observed SHA-256 hashes:

```text
geng.c  0713ad87d9088681d27b76cd2aa09ba5ffd341c7efe3cba106db1b06371db92e
nauty.h 3eddae7b70080374be0dbbb2f78d2b227053bdce046d64dd4a9befd6c40e5bdf
geng    e7e456bdc721d54f68d1e47a920fe3c791481e6d3d7be7fd7590cb10a331c642
```

The independent complete labelled-graph coverage check makes the mathematical conclusion independent of trusting that source provenance or generator implementation. The remaining computational trust is ordinary execution of the separately supplied Python checker, its exact integer and finite-set operations, and its Python runtime. This is not a Lean/Rocq proof or independent proof-assistant kernel replay.

## Scope and remaining work

The review confirms the exact local reducibility lemma above. It does not independently verify a full minimal-counterexample structural argument, other link types, codegree values greater than four, all degree-eleven graphs, or the original Tuza conjecture. It does not establish novelty of this local lemma. Integration, attribution, any stronger theorem, and publication remain the orchestrator's responsibility.
