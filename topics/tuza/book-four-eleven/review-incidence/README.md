# Independent incidence and triangle-bridge review

**Verdict, 2026-12-02: accepted; no substantive gap found in these gates.** This independently implemented calculation verifies the two-edge matching incidence closure, the subsequent one-edge closure, and the conservative mixed-wedge closure. It also closes the previously unreviewed starting-catalogue prerequisite by regenerating that domain from all bounded connected link graphs.

**Lean/Rocq verification: none.** This is an agent-assisted, nonblind review of supporting steps. It does not review the separate four-center positive witnesses, does not alone prove the final theorem, and makes no priority claim.

From the repository root:

```sh
python3 topics/tuza/book-four-eleven/review-incidence/check.py --geng /absolute/path/to/geng
```

Requirements are Python 3.10 or later, a C++17 compiler named `c++`, and nauty `geng`. The default replay writes only to a temporary directory and prints its report. Add `--work-dir /absolute/path/to/scratch` to retain every regenerated catalogue, profile, glue relation, and log. The computation imports no exploratory producer code and reads no producer catalogue, profile, core table, support relation, or pruning record.

The [recorded result](results.json) includes versions and hashes. The exact [77-type endpoint](final77-links.g6) is an assertion checked against the regenerated fixed point, not an input used to delete types.

## Assumptions and actual-graph preservation

Work in a finite simple graph $G$ of maximum degree at most eleven and maximum edge triangle-codegree at most four, with no nonempty edge reduction. Assume the previously proved structural bound that the four common neighbors of **every** codegree-four edge induce a matching. This review does not replace the independent reviews establishing that bound.

An edge in zero triangles can be deleted; on an edge in exactly one triangle, pack that triangle and select its other two edges. Hence every endpoint link has minimum degree at least two and maximum degree at most four. A degree-four link vertex has a matching neighborhood by the stated structural bound. A link edge cannot have three common link neighbors: in $G$ those three vertices and the link center would be four common neighbors whose induced graph contains a three-edge star. These are the two local necessary filters used below.

All connected link components of orders three through eleven are generated. Every ordinary or augmented singleton removal is backed by a checked packing/matching/cover witness. No component of order at most eight survives. Therefore every component in an irreducible graph has at least nine vertices, and degree at most eleven makes each endpoint link connected. This derives the connected-link input without assuming the old exploratory catalogue complete.

For a retained link $L$, a root means a link vertex representing the opposite endpoint of an actual graph edge. If the induced graph on its four neighbors has two disjoint edges or one edge, both actual endpoint roots have that same common graph. The enumeration includes every automorphism of that common graph. A found positive certificate rules out that gluing; a gluing not removed by these certificates remains a conservative possibility. If any literal root of a type has no possible partner among current types, that type cannot occur. Iterating this implication preserves every actual irreducible graph.

## Gate 1: the complete link-domain prerequisite

`geng -cq -d2 -D4 n`, for $3\leq n\leq11$, produces 404,515 connected graphs. The order counts are $1,3,11,38,163,884,5621,41971,355823$.

The independent [census](census.cpp) first applies the necessary matching-neighborhood and link-edge-common-neighbor filters. It then enumerates every link triangle packing $R$ and every vertex set $Q$. After removing $E(R)$ and $Q$, all remaining edges must form a matching forced into $M$; an exact matching recurrence optimally extends it off its endpoints. A successful witness has

$$
|R|+|Q|\leq |M|,\qquad E((L-E(R))-Q)\subseteq M.
$$

It is checked directly before the graph is discarded. Packing $R$ and the center triangles on $M$, and selecting $E(R)$, $M$, and the spokes to $Q$, gives the singleton edge reduction. All packed edges outside the deleted component spokes are selected.

Exactly 1,113 types remain: twenty-seven of order nine, seven of order ten, and 1,079 of order eleven. This agrees with the producer's filtered domain, but the portable replay does not use it. Graph-generation completeness at these orders relies on nauty; it is not verified in Lean/Rocq or by a second graph generator. The recorded executable hash identifies the tested dependency.

## Gates 2 and 3: two-edge and one-edge incidence

The 1,113-type domain contains 367 types with 613 literal $2K_2$ roots. Independently checking all of them finds no private vertex adjacent to both endpoints of a common rim edge. After the first closure, the 751-type domain has 3,259 one-edge roots in 663 types. The same no-shared-rim property is independently verified there. This observation is required: it excludes triangles with two common vertices and a private vertex that would otherwise escape the side-packing decomposition.

The independently written [boundary optimizer](profiles.cpp) enumerates all side triangle packings and then all matchings, followed by every private spoke cover. This differs from the producer's matching-extension calculation. Each of all 991,232 boundary coordinates is supplied with a directly checked witness: the side triangle packing is valid, the matching is edge-disjoint from it, spent common spokes are avoided, every side edge is covered as required, and the stated defect is $|R|+|Q|-|M|$.

The Python [core enumeration](stage_incidence.py) independently enumerates every core packing-edge state and every core cover, selecting every packed edge outside the endpoint spokes. It finds twenty-one packing states and 5,376 boundary-cost states for $2K_2$, and eleven packing states and 2,816 boundary-cost states for the one-edge core.

The independently written [support scan](supports.cpp) tests all root pairs with all common-graph automorphisms. Positive core and side states compose: their private sets are disjoint, their spent spokes are respected, and all spent nonspoke edges are selected. Edges between private sets create no endpoint triangle. Thus a positive numerical budget is an actual ambient-safe certificate, not merely an optimization score.

| Gate | Roots | Rooted bijections | Unremoved bijections | Type closure |
|---|---:|---:|---:|---|
| $2K_2$ | 613 | 1,505,528 | 28, in seven unordered root pairs | 367 to five |
| One edge | 3,259 | 21,248,680 | 7,177, in 2,416 unordered root pairs | 751 to 93 total |

The first five are `H?zVf_{`, `J?BeeOwM@k?`, `J?Bcv@WNED?`, ``J?`fBpwfCk?``, and ``J?`eeg{MfO?``. Their $2K_2$ root constraints are retained in the second closure. All five disappear there. The result is eighty-eight types with no constrained root and these five one-edge-positive types:

```text
HCrfbo{
J?B@eJGK`p?
J?B@vC{uEo?
J?BF@w{u@s?
J?Bcv@[MVC?
```

There is no surviving $2K_2$ type. In the original scratch review, every profile value, both core tables, every unremoved bijection, and both fixed points were compared with the producer and matched exactly. The portable code derives them afresh without those comparison inputs.

## Gate 4: the conservative 93-to-77 wedge closure

The independent [partial empty-root optimizer](empty_profiles.cpp) recomputes all 553 empty four-common roots. It checks 35,392 partial boundary witnesses and 4,194 active zero states. The [empty support scan](empty_supports.cpp) tests all 3,676,344 bijections and retains 177,110. These values and zero states matched the producer exactly in the original review.

The partial states are positive edge-reduction constructions. For a side triangle packing $R$, matching $M$, and spoke set $Q$, only unselected spent spokes need coverage. Every residual edge incident to $V(M)\setminus Q$ must be matched or meet $Q$. If a core book triangle uses common tip $c$, $M$ avoids $c$ and that additional unselected spoke has the same coverage obligation. The cost is $|R|+|Q\cap P|-|M|$, with the common spoke cost counted separately. The code checks these obligations directly.

The empty pair scan recognizes one packed book triangle with the central edge selected or unselected, and a conservative family of two active zero states when no book triangle is packed. It need not recognize every possible reduction. Any extra unremoved gluing only enlarges the domain and cannot invalidate the pruning argument.

For degree-two and degree-three roots the next stage deliberately retains **all** isomorphisms of the common graphs. No unreviewed low-codegree reducer is assumed. Together with the one-edge and empty degree-four maps, this gives 93 types, 1,008 roots, 3,560 ordered wedges, and 550,848 glues: 1,724 at codegree two, 371,378 at codegree three, and 177,746 at codegree four.

An ordered wedge $(L,r,c)$ denotes a graph triangle as seen at one center: the opposite endpoint is represented by $r$ and the third center by $c$. Reversal is $(L,c,r)$. Let $E$ be the relation between wedges supplied by current glues. A paired wedge $(a,b)$ can occur only if some wedge $z$ at the third center satisfies

$$
E(\mathrm{rev}(a),z),\qquad E(\mathrm{rev}(b),\mathrm{rev}(z)).
$$

This is necessary for every actual triangle, regardless of whether the remaining local maps globally extend. The independent [closure](wedge_closure.cpp) checks this directly, removes a glue if any of its common vertices has no such third-center witness, and removes an entire type if any root has no remaining glue. It retains unconstrained low-codegree maps, so this remains a conservative consistency test.

The exact sequence is

$$
550848\longrightarrow375481\longrightarrow348249\longrightarrow348021,
$$

with type counts $93\to82\to77\to77$. The final 348,021 glue relation and all seventy-seven types exactly matched the producer after translating its different root numbering. The portable replay independently reconstructs that relation and checks the final type set against [the saved list](final77-links.g6).

## Gate 5: the bridge to the separate four-center step

Of all seventy-seven final link types, exactly three contain a triangle:

```text
HCrfbo{       three triangles
J?BF@w{u@s?   one triangle
J?Bcv@[MVC?   three triangles
```

The other seventy-four are triangle-free. All twenty-one vertex occurrences in the seven listed triangles have link degree four, and each of those vertices has exactly one edge in its induced neighbor graph.

Therefore, if an irreducible $G$ contains a $K_4$, every one of its four center links is one of these three positive types: at each center the other three clique vertices form a link triangle. Every clique edge has codegree four, and its four common neighbors induce just one edge. The clique's other two vertices supply that edge. This is the precise input needed by the separately reviewed four-center positive models.

The incidence review stops here. The existence and ambient safety of the four-center certificates are a separate obligation; they are not inferred merely from this classification.

## Independence and trust boundary

The reviewer took no part in developing these incidence producers or the final four-center argument. The review is nonblind and used the intended counts for regression assertions. Its implementations are separate: complete positive-removal census, matching-first boundary witness enumeration, independently generated core tables, independent pair scans, and independent directed-wedge closure. The original exploratory input files are not required by the portable replay.

The remaining computational trust is ordinary Python/C++ execution and nauty's bounded graph generation. The mathematical connection between necessary local constraints, positively checked removals, arc consistency, and an actual irreducible graph is the paper argument above. No Lean/Rocq or independent proof-assistant kernel coverage is claimed. The antecedent reduction definitions are Puleo's, and the endpoint/edge-selection framework is credited to [Kandasamy, arXiv:2610.15269v1, §§2–3](https://arxiv.org/html/2610.15269v1#S2).
