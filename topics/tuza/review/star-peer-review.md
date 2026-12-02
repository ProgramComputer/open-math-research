# Independent review of the three-leaf-star reduction

**Verdict:** accepted as a computationally checked local supporting theorem, under the hypotheses in [star/README.md](../star/README.md). If a finite simple graph has maximum degree at most eleven, maximum edge triangle-codegree at most four, and an edge whose four common neighbors induce $K_{1,3}$, the proposed argument gives a nonempty edge reduction. No substantive gap was found.

**Review type:** independent agent-assisted, non-blind mathematical and computational review, 2 December 2026. The reviewer did not produce the star argument. The reviewer wrote a new matching-first C++ screen and fresh Python checks, importing no producer modules. This is a local method theorem, not a full degree-eleven result or a resolution of Tuza's conjecture. No Lean/Rocq verification or priority conclusion is claimed.

## Central saturation and the missing-contact certificate

The central vertices $0,1,2$ form a triangle, all joined to the independent leaves $3,4,5$. Each central edge already has four common neighbors in the core. The global codegree bound therefore forbids an exterior vertex adjacent to two central vertices. The three private sides are consequently disjoint, and contacts to the other centers are impossible.

If $03$ has no exterior common neighbor, every triangle using an edge of

$$
F=\{01,02,12,03\}
$$

is internal to the core: the first three edges are saturated, and the last has no additional common neighbor by assumption. The stated packing $015,023,124$ is edge-disjoint. The six selected edges $01,05,14,15,23,24$ cover every core triangle using $F$ and contain every packed edge outside $F$. Thus $|X|=2|S|$. The independent checker verifies these conditions directly. Overlap between $F$ and $X$, here at $01$, causes no problem in the reduction argument.

By symmetry this handles every missing contact on any of the nine center-leaf spokes. Therefore the subsequent enumeration is correct to require a nonempty contact set at every leaf on every side. The codegree bound gives at most two contacts per leaf. Every such contact belongs to the retained core-containing link component.

## Structural screen and ambient quantifiers

In the absence of an earlier edge reduction, every edge has codegree at least two, and the previously reviewed dense-neighborhood results exclude four common neighbors spanning at least four edges. The star screen rejects only necessary local violations of these conditions and of the codegree-four bound.

For an observed edge with four common neighbors, the upper bound makes that common set complete; observing at least four induced edges is therefore a valid ambient rejection. For an endpoint spoke, all its common neighbors lie in the modeled link component, so the lower bound of two can also be applied there. No lower-bound rejection is made for partially modeled other edges. The private component/contact condition is necessary by the definition of the retained component.

Each retained component has at most six private vertices because its center already has five core neighbors and degree at most eleven. Other link components can be ignored. The screen may admit additional patterns impossible in an ambient graph, which only enlarges the family for which certificates are supplied.

## Independent raw-profile computation

The new [C++ checker](star-matching-enumerator.cpp) enumerates all matchings on a side and computes their minimum possible private vertex covers, after discarding contact edges covered by selected leaf spokes. Uncovered contact edges force their private endpoints into the cover. Exact subset enumeration and superset minima then give the required private cover cardinality. This differs from the producer's fixed-$Q$ forced matching followed by maximum matching extension.

The checker also enumerates every used-edge set of an edge-disjoint triangle packing wholly within the private graph, removes it, and adds its packing cardinality to the side deficit. It applies no contact-triangle move. For each spent/selected leaf-spoke state it obtains the exact minimum within this stated interface.

The [fresh Python driver](star-independent-check.py) independently generates the private graphs from the full labelled universe at each order zero through six, taking complete permutation orbits. At order six, all 27,449 degree-at-most-four labelled graphs are covered by 122 classes. Thus the check needs neither the producer's graph generator nor nauty.

The independent matching-first screen reproduces all counts:

| Category | Count |
|---|---:|
| Admissible side patterns | 183,641 |
| Single-center certificates without private triangles | 169,410 |
| Further single-center certificates using private triangles | 6,315 |
| Remaining side patterns | 7,916 |
| Coordinatewise maximal full profiles | 189 |
| Expanded pair boundary rules | 30 |
| Expanded triple boundary rules | 9 |
| Uncovered unordered maximal pairs | 36 |
| Triples whose three pairs all fail, allowing repetition | 36 |
| Triples left uncovered | 0 |

The single-center table is independently generated by checking all subsets of core triangles for edge-disjointness, and every core cover satisfying the marked-star and spent-edge conditions. Every relabeling of the three pair families and the one triple family is validated directly. Their cost and boundary coordinates are reconstructed from their actual edges.

## Positive certificates and composition

Beyond checking profile inequalities, fresh Python code reconstructs actual side witnesses for the needed frontier coordinates. It finds 1,289 such witnesses independently, including their private triangle packings, side matchings, and private covers. It assembles and directly checks 17,919 successful maximal-pair certificates and all 36 remaining maximal-triple certificates.

For each assembled certificate it verifies triangle validity, edge-disjointness, cover-edge validity and distinctness, all triangles through the marked centers, every packed edge outside the marked stars, and the actual bound $|X|\leq2|S|$. The 36 unsuccessful pair cases are not claimed to lack arbitrary reductions; they only require the supplied triple construction in this interface.

The core family expansion includes the endpoint swap, so the unordered pair check covers either orientation. The triple expansion includes all central permutations, so sorting profile indices loses no physical assignment of the three centers. Repeated profile indices are checked and are valid for distinct physical sides with the same cost vector.

Coordinatewise domination has the correct direction: an actual smaller profile can use any boundary choice that pays for a larger maximal profile. Any actual triple either has a pair handled by a pair rule, or its three dominating profiles form one of the checked pairwise-uncovered triples. Only the selected boundary coordinate on each side needs a simultaneous witness.

## Ambient safety and scope

For the chosen marked centers, delete the spokes into their specified components. Every triangle using one of those spokes lies in that center's component and is covered by the core and side constructions. Cross edges between private sides cannot appear in such a triangle, since a private vertex cannot be adjacent to another center. A triangle involving a packed edge outside the marked stars is covered because that edge is selected; in particular, an unmarked third side creates no extra obligation for a pair certificate.

Every packed edge is deleted when the marked spokes and selected cover edges are removed. A packing in the smaller graph can thus be augmented by $S$, and its cover augmented by $X$. The deleted spoke set is nonempty because it contains a central edge. This proves the asserted ambient edge reduction using the checked finite construction and the earlier dense-neighborhood dependencies.

The mathematical ambient argument is reviewed on paper. The finite verification uses exact integer arithmetic and separately written programs. Neither part is a Lean or Rocq proof. This report does not audit priority or the completeness of a literature search.

Reproduce the independent check from the repository root:

```sh
python3 topics/tuza/review/star-independent-check.py
```

It requires Python 3.10 or later and a C++20 compiler. It uses temporary build files and imports no producer code. The [independent result record](star-independent-results.json) contains counts, the missing-contact certificate, source hashes, direct-replay totals, and the successful outcome; its recorded run took approximately 5.8 seconds.
