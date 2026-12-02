# Independent review of the paw-core reduction

**Verdict:** accepted as a computationally checked local supporting lemma, with the exact hypotheses in [paw/proof.md](../paw/proof.md). No substantive gap was found in the ambient argument, the contact-triangle interface, or the finite positive certificates. This does not resolve Tuza's conjecture or the full maximum-degree-eleven case.

**Reviewer and independence:** independent agent-assisted, non-blind review, 2 December 2026. The reviewer did not produce the paw argument or its certificate package. The reviewer read the submitted code, then wrote new C++ and Python checkers without importing any submitted module or other review module. This is not a blind review of a full conjecture resolution.

## Ambient hypotheses and exclusions

The theorem assumes edge triangle-codegree at most four, exactly four common neighbors of $u,v$, a paw induced on those neighbors, and at most six private vertices in each endpoint link component containing the opposite endpoint. It allows arbitrary other link components and arbitrary other vertex degrees. The proof respects those quantifiers.

With the submitted labels, common vertex $2$ has its four link neighbors already supplied by the core, so it cannot contact private vertices. The remaining tips $3,4,5$ have contact capacities $1,1,2$ at either endpoint. The side degree bound of four follows from the codegree of an endpoint-private edge. A private component without a tip contact would lie outside the designated link component, so rejecting it is correct. Every actual designated component occurs in the screened family, up to relabelling its private vertices.

The two private sets are disjoint because any vertex adjacent to both endpoints would be another common neighbor. Edges between the private sets cannot make a triangle through an endpoint. A triangle using an included endpoint spoke cannot escape the specified link component: its third vertex would otherwise connect two link components. These observations justify retaining all other endpoint link components without paying to cover their triangles.

## Contact-triangle interface

A shared private contact $b$ of tips $3,4$ gives the triangle $34b$. The core edge $34$ must be selected in the cover and unused in the core packing; the two private edges $3b,4b$ must be selected and removed before computing the side matching. The new independent replay checks these requirements directly. The two added cover edges and one packed triangle contribute deficit zero; edge $34$ is paid for exactly once in the core cover.

Sharing private vertices between this triangle and another packed triangle is permitted. Removing the two contact edges, and reserving $34$ in the core, prevents shared edges, which is the required packing condition.

The excluded pair type with two contact sides is impossible. Edge $34$ already has common neighbors $u,v,2$. A private contact on each of the disjoint private sides would add two distinct common neighbors, violating codegree at most four. Thus the two necessary pair classes are exactly the noncontact/noncontact class and the noncontact/contact class, allowing an endpoint swap.

## Independent enumeration and graph coverage

The new [matching-first C++ checker](paw-matching-enumerator.cpp) computes every raw side profile independently of the producer's fixed-$Q$ matching recurrence. It enumerates all matchings $M$. For fixed covered-tip mask and $M$, each remaining uncovered contact edge forces its private endpoint into $Q$; the remaining private edges require a vertex cover. It enumerates the private vertex subsets and takes exact superset minima for their cardinalities. It then minimizes $|Q|-|M|$ over matchings avoiding the spent tips. The contact profile applies the same procedure after deleting the two reserved contact edges.

The [independent Python driver](paw-independent-check.py) verifies the input graph classes against every labelled simple graph on each order $0,\ldots,6$: it enumerates all edge masks, retains the maximum-degree-four universe, and checks that the disjoint relabelling orbits of the generated classes cover it exactly. At order six this covers all 27,449 labelled graphs of maximum degree at most four using 122 classes. Consequently, the needed small-order completeness does not rely on nauty's implementation being correct.

The fresh matching-first enumeration finds all 63,873 admissible side patterns and 8,207 joint profiles. The counts split into 58,452 noncontact patterns and 5,421 contact patterns. Every independently computed raw profile is dominated by a recorded frontier profile in its own class. This independently checks the raw nonfrontier profile calculation needed by the proof, extending beyond the producer package's stated independent-check scope.

The generator intentionally includes patterns that might violate additional ambient conditions. That overinclusion is harmless: it proves reductions for a larger family, while the paper argument checks the one excluded pair type explicitly.

## Frontier coverage and positive certificates

Fresh Python code independently recomputes all 54 frontier profiles by enumerating matchings and branching on uncovered edges for a private-only vertex cover. The resulting costs agree with every stored profile entry. The dominance direction is correct: a coordinatewise larger profile represents at least as much side cost, so a successful boundary choice for a dominating profile also succeeds on the actual side.

The checker verifies that the pair-rule list contains every required pair exactly once: $49\cdot50/2=1,225$ noncontact pairs and $49\cdot5=245$ mixed pairs, for 1,470 in total. It reconstructs the local graph from the two side rows, checks the stored core boundary coordinates, supplies its own matching and cover witnesses, and directly checks every resulting packing and cover. All triangles are present, packed edges are disjoint, every spent nonspoke edge is selected, all endpoint triangles are covered, and the actual set cardinalities satisfy the claimed nonpositive deficit. All 1,470 rules pass; seven use a contact triangle.

The new witnesses can differ from the producer's when several minimizers have equal deficit. Their packing/cover size histogram therefore need not be identical. Each rule's deficit and required inequalities are checked directly. The review needs positive certificates, not a claim of optimality among unrestricted reductions.

## Ambient edge reduction and final scope

Let $X$ be the assembled cover, and let $F$ be $X$ together with the two sets of endpoint spokes into the designated components. Every packed nonspoke edge lies in $X$, and every packed spoke belongs to the designated component, so $E(S)\subseteq F$. A triangle using an edge of $X$ is already covered; a triangle using any remaining edge of $F$ is one of the component triangles checked above. Thus every $F$-triangle meets $X$, $uv\in F$, and $|X|\leq2|S|$. A packing in $G-F$ is disjoint from $S$, and a cover of $G-F$ together with $X$ covers $G$. This proves the stated implication from Tuza's inequality for $G-F$ to the inequality for $G$.

The exact computation and the ambient paper proof establish the stated local lemma. No Lean theorem, Rocq theorem, or independent-kernel verification is claimed. The review does not establish priority, audit the literature search, or prove a full conjecture resolution.

Reproduce the independent check from the repository root with:

```sh
python3 topics/tuza/review/paw-independent-check.py --geng /absolute/path/to/geng
```

It requires Python 3.10 or later and a C++17 compiler. All build intermediates use a temporary directory. The checked counts, certificate hash, checker hashes and outcome are in [paw-independent-results.json](paw-independent-results.json). The run recorded there completed successfully in approximately 2.2 seconds.
