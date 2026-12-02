# Independent review of the three-center composition

**Verdict, 2026-12-02: the three-center certificate step passes.** All claimed labelled cases have independently reconstructed positive certificates, including every extra edge that preserves the three center links. This verdict is conditional on the separate pruning result reducing to the four stated link types and separating their two support families. That pruning is not silently assumed to follow from the templates. **Lean/Rocq verification: none.**

This is an agent-assisted, nonblind review. The reviewer did not develop the proposed three-center argument or side-profile producer. The checker imports neither of them: its only supplied inputs are the four graph6 strings and the seven positive core templates copied into [core-templates.json](core-templates.json). The claimed coverage multiplicities stored with those templates are ignored.

## Exact conditional input

The surviving complete center links are the following order-eleven graphs:

```text
graph6          reciprocal P3 roots   spike-edge flag
J?`adgymC[?     0,4                   0
J?b@bTYlDg?    0,5                   0
JCOf?zofBW?    0,3                   0
JCOfBfKNCw?    6,7                   1
```

A P3 root is a degree-four link vertex whose neighbors induce a three-vertex path and an isolated vertex. Independently decoding each graph, the checker finds exactly two such roots. They are adjacent, and each is the middle of the other's induced path. Their two common neighbors are the two universal leaves; their other neighbors are distinct pair-specific spikes. The first three graph types have nonadjacent incident spikes, and the fourth has adjacent incident spikes.

The separate residual pair-support result must exclude every pairing of the fourth type with any of the first three. Since each edge of the central triangle is itself a supported P3-root edge, that separation forces either all three flags to be zero or all three to be one.

I also explored all mixed flag assignments. The supplied template list does not cover them. This is not a gap in the stated composition after support separation, but confirms that the separation is an essential premise. The mixed-case failures are not claims of irreducibility or impossibility of other certificates.

## Three-center geometry and disjointness

Label the centers $0,1,2$, the universal leaves $3,4$, and the spikes for center pairs $01,02,12$ by $5,6,7$ respectively. The centers form a triangle. Each universal leaf joins every center. A spike joins exactly its corresponding pair of centers, and its edges to the two universal leaves are absent. The three flag bits specify the three possible edges between spikes incident with a common center.

For example the exact common set of $01$ is $\{2,3,4,5\}$, inducing the path with middle $2$, leaves $3,4$, and isolate $5$. The corresponding exact sets for $02$ and $12$ follow from the reciprocal-root geometry. These equalities imply that the three spikes are distinct and that no vertex outside the core can belong to two center neighborhoods. A private vertex for one side also cannot equal the spike opposite that center. Thus the three side-specific private sets are disjoint.

Each center has six other core vertices in its link and five private vertices. Its full degree is eleven. This completely specifies every triangle through a center; an ambient extension cannot add a further center neighbor while preserving these links.

The checker independently chooses both root orders and both leaf orders for each type, giving four labelled options per type and sixteen in total. In the gluing, other-center labels are assigned in increasing order and the two leaves are assigned consistently to the global labels $3,4$. All local orientations are tried independently, so no unproved automorphism alignment is required.

## Independent side optimization

For each labelled option, form the graph $D$ of private-private and private-tip edges, excluding the fixed core. A side extension chooses:

- an edge-disjoint packing $R$ of triangles in $D$;
- a matching $M$ in $D-E(R)$, avoiding tip spokes spent by the core packing;
- a private vertex set $Q$ covering every side edge not in $E(R)$ or $M$ or incident with a tip whose spoke the core cover selects.

Append $R$, append the endpoint triangles on $M$, and select $E(R)\cup M$ and the spokes to $Q$. Its additional deficit is $|R|+|Q|-|M|$.

The independent checker enumerates every used-edge state of a side triangle packing. For each remaining side graph it enumerates matchings first. For any spent/covered tip masks, it then computes the cheapest private vertex cover of the uncovered edges by exhaustive branching on an edge. It stores the actual $R,M,Q$ witnessing the minimum. This differs from the supplied cover-first side optimizer.

The sixteen labelled options give thirteen distinct labelled side graphs. Recomputing all 256 boundary coordinates produces exactly five distinct profiles with flag zero and two with flag one. Every side graph has four distinct packing-edge states. These reproduce the claimed $5^3=125$ and $2^3=8$ profile triples, without relying on a submitted numerical profile file.

## Positive core and full-graph replay

For every core template the checker independently tests triangle validity, edge-disjointness, coverage of all core triangles through a center, and selection of every spent edge avoiding the centers. It derives the spent and selected tip masks from the actual edge sets, rather than trusting supplied masks. It then appends the independently found side witnesses.

All $12^3=1,728$ labelled flag-zero triples pass, and all $4^3=64$ labelled flag-one triples pass. The total is 1,792. Each assembled certificate has cover size exactly twice packing size. The checker directly validates every triangle and cover edge, pairwise edge-disjointness, coverage of every center triangle, and containment in the cover of every spent edge outside the center set.

The [reconstructed certificates](reconstructed-certificates.json) save all 1,792 complete packings and covers on their assembled 23-vertex graphs, together with the sixteen side encodings. The graphs are determined from those encodings and the flags; no optimization is required to interpret a saved certificate.

## Arbitrary compatible extra edges

There are precisely ninety unspecified edges among the displayed vertices that are invisible to all three center links: seventy-five edges between distinct private sets, and fifteen edges from a private set to its opposite spike. Every other nonedge has endpoints in the same center neighborhood or is incident with a center, so adding it would alter one of the complete link inputs.

For each of the 1,792 certificates the checker adds **all ninety** invisible edges simultaneously and replays the full packing/cover checks. All pass. This upper graph may violate other ambient restrictions, which makes the coverage check stronger: every compatible subset is included. Edges to vertices outside the displayed union cannot create a center triangle, because all center neighborhoods are complete. Existing packing triangles remain present under edge addition.

Therefore the certificate yields a vertex reduction for $U=\{0,1,2\}$ in every compatible ambient graph. The cover meets every triangle through $U$, and every packed edge with both endpoints outside $U$ is selected. A packing and cover from $(G-X)-U$ extend by the checked packing and cover with the factor-two budget.

## Reproduction and review limits

From the repository root:

```sh
python3 topics/tuza/path-isolate/review-triple/check_triple.py
```

Python's standard library is sufficient. The [saved report](results.json) records counts, geometry, full profile counts, source hashes, and extra-edge checks. The checker regenerates the reconstructed certificate file; use `--report topics/tuza/path-isolate/review-triple/results.json` to replace the saved report after an intentional change.

The check establishes the positive three-center composition from the precise four-type, separated-support premise above. It does not independently verify the earlier rooted-link census, two-center optimizer, or support fixed point; those are assigned to a separate reviewer. It does not establish a full Tuza result, priority, or Lean/Rocq coverage.
