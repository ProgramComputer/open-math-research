# Independent agent-assisted review of the four-cycle reduction

Date: 2 December 2026. This review checks the local certificate construction and its finite enumeration. It does not claim a full resolution of Tuza's conjecture, a formal Lean/Rocq proof, or novelty of the resulting mathematical lemma.

## Verdict

The finite certificate claim passes independent replication. Under the stated prerequisites (maximum degree at most 11, maximum triangle codegree four, and no edge reduction), the four-cycle common-neighborhood case has an edge reduction. The written statement must use an **edge reduction** if the endpoint links have other components; the local construction alone does not establish a vertex-pair reduction deleting both endpoints.

The exclusion of four common neighbors inducing more than four edges depends on the separately reviewed diamond/clique reduction. That prerequisite is assumed here, rather than reproved.

## Mathematical interface

For an edge $uv$ with four common neighbors inducing a four-cycle, retain at each endpoint the link component containing the other endpoint and these four common vertices. It has five prescribed vertices and at most six private vertices, since the maximum degree is 11. Every common vertex already has three neighbors in that endpoint link, so the codegree bound permits at most one private contact per common vertex. Each private vertex has private degree plus common contacts at most four.

The local pruning rules are safe:

- A locally exhibited codegree greater than four remains a violation in every completion.
- Four locally exhibited common neighbors with more than four induced edges are the entire common neighborhood if the codegree bound holds. The prerequisite diamond/clique reduction therefore applies.
- A spoke from the modeled endpoint has its exact codegree determined in its retained link component. In a graph with no edge reduction its codegree is at least two: an edge in no triangles is reducible with an empty packing and cover; an edge in one triangle is reducible by packing that triangle and selecting its other two edges.
- Connectivity is imposed only on the retained link component. Other components are not assumed absent.

A side certificate uses an endpoint matching and an edge-disjoint packing of private triangles. Every packed private triangle contributes all three of its edges to the cover, hence net cost one. Every endpoint matching edge contributes its corresponding endpoint triangle, with the link edge selected. Private spokes indexed by a set $Q$ are selected as well. The condition that the remaining private link edges belong to the endpoint matching guarantees coverage of private endpoint triangles. A remaining contact triangle is covered either by its private spoke, its selected matching contact, or a common spoke covered by the core certificate.

Boundary state $(F,C)$ records common spokes already spent in the core packing and common spokes selected by the core cover. Side matching contacts avoid $F$; every otherwise uncovered contact requires membership in $C$. The complement and subset-minimum operations in `viable.cpp` implement these two monotonic conditions in the correct directions.

Let $F_0$ consist of the endpoint spokes belonging to the retained components, including $uv$. All triangles using an edge of $F_0$ lie in the modeled neighborhoods. Every packed edge outside $F_0$ is selected by the certificate. Consequently a combined certificate with $|X|\leq2|S|$ proves an edge reduction on $F_0$, even when other endpoint link components exist. Core and side packing conflicts are exactly the spent-common-spoke constraints; the two private sides have disjoint edges.

## Independent computations

`canonical.py` visits every labeled private graph on zero through six vertices and canonicalizes it by permutations within degree classes. This differs from the primary enumeration by adjacent-transposition orbits. It generates 175 isomorphism classes with private degree at most four, with order counts

```
1, 1, 2, 4, 11, 34, 122.
```

`side-enumerator.cpp` uses these independently labeled representatives. It directly enumerates endpoint matchings and edge-disjoint private triangle packings, rather than using the primary maximum-matching recurrence. It applies the exact local pruning rules and independently constructs the maximal-profile frontier using **all 256 boundary coordinates**, without the production checker's eleven-coordinate compression. It finds:

```
private classes: 175
admissible sides: 62246
singleton certificates: 50692
remaining sides: 11554
full-coordinate maximal profiles: 157
```

`verify-independent.py` separately checks the six concrete core packing/cover witnesses in the production `core-packings.json` against the original graph edges and triangles. It derives these boundary states and net costs:

```
(212, 116, -1), (240, 240, -3), (74, 69, 2),
(187, 140, 2), (70, 221, 2), (119, 220, 1).
```

The checker replays those six templates on all **24,649 ordered pairs** of its independently reconstructed 157 full-coordinate maximal profiles. It finds no uncovered pair and a worst combined deficit of zero. Ordered pairs are checked explicitly because the selected six-template list need not be symmetric. The 114 singleton boundary costs are independently regenerated by enumerating core-link matchings and spoke deletion sets.

Reproduction from this directory:

```sh
python3 verify-independent.py --output results.json
```

The command needs Python 3 and a C++17 compiler; set `CXX` to choose the compiler. It reads only the checked-in production `../core-packings.json`, generates its own graph representatives, singleton costs and full-coordinate side frontier, and compiles into a temporary directory. It has no scratch-file inputs. [results.json](results.json) records the independent replay. No proof-assistant kernel has checked this mathematical bridge or the finite enumeration.
