# Independent review of the diamond-core spoke reduction

**Verdict, 2026-12-02: passes, as a local edge reduction.** This agent-assisted review independently checks the stronger version including all side graphs, without a WKE hypothesis or singleton alternative. It does not prove the full degree-eleven case of Tuza's conjecture. **Lean/Rocq status: none.**

The standalone [checker](diamond-independent-check.py) imports no submitted code. It computes side profiles by enumerating matchings first, unlike the submitted private-cover-first procedure. [Results and certificates](diamond-independent-results.json) and the [run log](diamond-independent-run.log) record the exact replay. This review was not blind: the assignment disclosed the claimed counts and intended conclusion.

## Precise local statement

Suppose every edge of a finite simple graph $G$ belongs to at most four triangles. Let $uv$ have exactly four common neighbors, inducing a diamond $K_4-e$. Let $L_u$ be the connected component of $G[N(u)]$ containing $v$, and define $L_v$ symmetrically. Suppose each component contains at most six vertices outside the six-vertex core $\{u,v\}\cup(N(u)\cap N(v))$.

Then there are a nonempty edge set $F$, a triangle packing $S$ with $E(S)\subseteq F$, and an edge set $X\subseteq F$ such that $|X|\leq2|S|$ and every triangle using an edge of $F$ meets $X$. Consequently

$$
\nu(G)\geq\nu(G-F)+|S|,\qquad
\tau(G)\leq\tau(G-F)+|X|.
$$

Thus Tuza's inequality for the strictly smaller graph $G-F$ implies it for $G$. Other connected components of either endpoint link may be arbitrary and remain untouched. The statement needs a bound on the private vertices in the two core-containing components, not on all private neighbors. Maximum endpoint degree eleven is a sufficient bound, because each endpoint has five neighbors in the core.

## Structural check, including retained components

Label $u=0,v=1$, the two degree-three vertices of the common diamond $2,3$, and its nonadjacent tips $4,5$. The core is $K_6-45$. In the endpoint link, the other endpoint and vertices $2,3$ already have degree four, so no private vertex can contact them. Each tip already has degree three, so it has at most one private contact. A private vertex has degree at most four in the side link, counting its tip contacts. Every component of the private induced graph must meet a tip; otherwise it would not belong to $L_u$ or $L_v$. These conditions are exhaustive necessary conditions for each included side.

The two private sets are disjoint: a vertex adjacent to both endpoints would be an additional common neighbor. Edges between the two private sets can create no triangle through either endpoint, since the opposite private set is not in its neighborhood. Other unspecified ambient edges also cannot change triangles through an included endpoint spoke: those triangles are precisely edges within its connected link component.

Write $A_u=V(L_u)$ and $A_v=V(L_v)$. The constructed packing and cover are supported on the core and the two included sides. Define

$$
F=X\cup\{uz:z\in A_u\}\cup\{vz:z\in A_v\}.
$$

Every packed edge outside the two endpoint stars lies in $X$; its other edges are included spokes. Hence $E(S)\subseteq F$. Every triangle using an edge of $X$ is covered immediately. A triangle using any remaining deleted spoke stays in the corresponding connected link component, where the construction covers every triangle. This proves the required extension property. The edge $uv$ belongs to $F$, so the reduction is nonempty. The endpoint vertices themselves are retained, as are all spokes to disconnected link components.

## Side-profile calculation

For each side, let $s,c\in\{0,1,2,3\}$ denote the masks of tip spokes spent in the core packing and selected in the core cover. A side matching $M$ may use private-private or private-tip edges, and avoids tips marked by $s$. A private set $Q$ must meet every side edge except those in $M$ or incident to a tip marked by $c$. Add triangles $uab$ for $ab\in M$, cover edges $M$, and private spokes $uq$ for $q\in Q$. The added deficit is exactly $|Q|-|M|$.

The checker enumerates every matching of the side graph. For each covered-tip mask, it finds a minimum private vertex cover of the remaining edges by branching on an uncovered edge; a contact edge has only its private endpoint available. It stores and checks a witness for all sixteen profile entries, including matching disjointness, avoidance of spent tips, and coverage of all side edges.

For each order $n=0,\ldots,6$, the checker independently verifies the generated isomorphism classes against every labelled graph on $n$ vertices: all permutation orbits must be disjoint and their union must equal the complete maximum-degree-four labelled universe. It then enumerates all $(n+1)^2$ ordered contact choices and applies the degree and component-contact constraints. The resulting admissible side counts are:

| Private order | Admissible patterns |
|---:|---:|
| 0 | 1 |
| 1 | 3 |
| 2 | 10 |
| 3 | 34 |
| 4 | 156 |
| 5 | 598 |
| 6 | 2,818 |
| **Total** | **3,620** |

These give exactly 162 distinct profiles, matching the submitted all-side profile file including every multiplicity. Exactly five are coordinatewise maximal. Every other profile is coordinatewise at most one of these; replacing an actual side by such a maximal profile can only increase the budget required in each boundary state. Hence it suffices to check pairs of maximal profiles.

For comparison, the separate matching-first WKE decision reproduces the original 772 non-WKE patterns of orders two through six and their 25 profiles. Order zero adds one non-WKE zero profile, already among those 25 profiles. WKE recognition is not needed for the stronger all-side conclusion.

## Fixed-pair core calculation and certificate assembly

The checker independently enumerates all 128 distinct used-edge states of triangle packings in $K_6-e$ and all $2^{14}$ core edge subsets. It retains covers of all core triangles through the fixed pair $\{0,1\}$ and requires every packed core edge outside those endpoints to belong to the cover. For each of the $16^2$ pairs of boundary coordinates, it stores the least core deficit and a packing/cover witness. No alternative marked core vertex or singleton reduction is used.

Every one of the 25 ordered pairs of the five maximal profiles has a feasible boundary choice with nonpositive combined deficit; the worst optimum is zero. For each ordered pair, the checker takes private graph representatives of those exact profiles, appends the stored side matching and private-cover witnesses, and directly checks the assembled graph:

- all packed triples are triangles and are pairwise edge-disjoint;
- every selected cover edge exists and the cover has size at most twice the packing;
- every packed edge outside the two endpoint stars lies in the cover;
- every triangle through either endpoint in the included graph meets the cover.

All 25 assembled certificates pass and are saved in the result file. For arbitrary actual side profiles, coordinatewise domination and the independently witnessed profile entries give the same assembly with no greater deficit. The structural argument above then extends it to the full ambient graph with disconnected components retained.

## Reproduction and limits

From the repository root:

```sh
python3 topics/tuza/review/diamond-independent-check.py \
  --geng /absolute/path/to/geng \
  > topics/tuza/review/diamond-independent-run.log
```

The checker uses only the Python standard library and the local `geng` executable. The source/build provenance and observed binary hash are documented in the [octahedral review](octahedral-independent-review.md). This review does not rebuild nauty. Its explicit labelled-universe coverage check at every order removes the need to trust nauty's enumeration completeness for this lemma. Optionally add `--scratch /absolute/path/to/work` to compare both submitted scratch profile JSON files and record their hashes, as was done in this review's recorded replay. These files are not needed to reproduce the mathematical computation.

The conclusion is an independently checked finite local edge reduction, with a paper argument connecting the finite computation to the ambient graph. It is not Lean/Rocq verification, does not establish novelty, and does not verify any full structural classification of minimal counterexamples. No remote action was taken.
