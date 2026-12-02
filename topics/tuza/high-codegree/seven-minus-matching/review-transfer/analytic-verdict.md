# Verdict on the elementary three-role inequality

**Accepted, 2026-12-02.** I independently checked the small-graph inequalities,
all $r=2,3,4$ constructions against the actual full/partial rules, and the
exceptional component matching. No substantive gap or missing case was found.
This is an agent-assisted paper review, with no Lean/Rocq coverage.

The proof establishes the stronger scope now stated in the parent theorem:
only the three center degrees need be at most eleven, and only the fifteen
center-incident **block edges** need have triangle codegree at most five.
There is no upper codegree hypothesis on a center–exterior spoke. The older
1295 numerical exercise types imposed such an upper bound and are accurately
reported as additional checks of that smaller domain.

To justify this strengthening, saturation on block edges gives disjoint
private groups and at most one contact per tip. Thus the local graph has at
most five active vertices and at most four contacts. For an active exterior
vertex, codegree zero or one gives an immediate reduction; otherwise only
$d_P(v)+m(v)\geq2$ is used. The analytic case argument never uses the upper
bound $d_P(v)+m(v)\leq5$. In particular the site $P=K_5$ with all four tips
at one parent has an exterior-spoke codegree of eight; the replay separately
checks its costs $(0,1,0)$ and its assembled global reduction.

## Checks of the paper steps

- **The quantity $q(H)$.** If matching number is at most one, all edges form
  a star or a triangle, with isolates allowed. The stated cover or packed
  triangle has cost at most one. At matching number two, a missing edge gives
  a cover of size two on four vertices or three on five. In the complete
  cases, one packed triangle leaves a star in $K_4$, or leaves all edges
  meeting the other two vertices in $K_5$. Hence $q\leq\mu$ through order
  four and $q\leq\mu+1$ through order five. The separate zero-cost WKE fact
  through order four is also valid.
- **$r=1$.** Use the simpler partial completion: role $b$ selects the one
  parent spoke and marks no exterior spokes. This costs one regardless of
  the private graph or contact multiplicity. The universal partial choices
  give $a,c\leq0$. No component classification is needed. The longer original
  argument is unnecessary.
- **$r=2$.** The private remainder has order at most three. The empty/one-edge
  choices cover everything outside $T$; in a three-vertex path a leaf must
  contact $T$ by its active noncontact degree bound, giving the stated
  disjoint two-edge matching. In a triangle, an edge touching $T$ can be
  combined with an opposite triangle edge, or an edge inside $T$ with any
  triangle edge. With $Q=T\cup\{w\}$ all remaining edges are covered. The
  only failure is precisely the isolated-parent case.
- **$r=3$, at most four vertices.** $Q=T$ covers the private graph because
  its complement has at most one vertex. The contact matching spends $T$;
  the $q(P)$ construction uses no further private matching and its triangles
  use no center spokes. Adding $T_2$ to the cover is therefore legal, giving
  $b+c\leq q(P)-\mu(P)+s\leq1$.
- **$r=3$, five vertices.** If the two noncontact vertices are nonadjacent,
  each has at least two distinct neighbors among three parents; Hall's
  two-vertex condition gives the claimed cross matching. If they form edge
  $uv$, role $b$ may combine it with a matching inside $T$. In role $c$ the
  three contact-spent spokes lie at $T$, while $uv$ lies in its complement,
  so these packings are disjoint. Selecting both spokes to $u,v$ is allowed
  even though their matching spends those spokes. They cover every cross
  edge; the triangle packing/cover lies inside $T$ and may include the
  already contact-spent parent vertices. The costs $2-h$ and $-2+h+s$ are
  correct, and sum to at most one.
- **$r=4$.** Every contact has a different parent and $T_2$ is empty. Again
  $Q=T$ covers the private graph. The contact matching and the private
  triangle packing share no edge, although they may share a parent vertex.
  The bounds sum to $q(P)-\mu(P)\leq1$.

All uses of $q$ pay for selected private-triangle edges at effective cost
one per triangle. They therefore agree with the actual packing/cover
definition, not merely with a vertex-cover relaxation. None requires an
unavailable center spoke or an unmarked spent edge to be left unselected.

## Isolated parents

Both isolated parents need at least two contacts. Four contacts total force
exactly two each; other active private vertices are absent or form a detached
triangle. In the eight-vertex link component choose $Q$ as all four tips.
Match the other two centers, match each parent to a tip so the two chosen tips
lie in opposite missing-edge parts, and match the two remaining tips. Such
choices exist for all three labelled partitions into parent pairs. The
matching has size four, $Q$ has size four, and the only link edge left after
removing $Q$ is the matched center–center edge. The detached private triangle
has no edge to this component, so its spokes remain unmarked. This is a valid
eight-edge selection for four triangles. No full-star claim is needed.

[check-small-graphs.py](check-small-graphs.py) independently checks the two
$q$ inequalities on all1100 graphs of orders zero through five, the WKE fact
on all76 graphs through order four, and the exception construction on all
three labelled parent pairings with and without a detached triangle.
[Recorded checks](small-graph-results.json). These bounded checks supplement
the paper argument; they are not a proof-assistant formalization.
