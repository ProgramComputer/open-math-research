# A four-cycle of common neighbors forces an edge reduction

Let $G$ be a finite simple graph of maximum degree at most eleven in which each edge is in at most four triangles. If the common neighbors of an edge induce a four-cycle on four vertices, then $G$ has a nonempty edge reduction in the sense of Puleo. Consequently this configuration cannot occur in a minimal counterexample within this class.

**Independent agent-assisted review passed. Formal verification is ⬜ None.** The proof uses an exact finite calculation and an argument connecting it to the ambient graph. The reduction may occur on another edge if the local graph already contains a denser common neighborhood. [Independent verification](review/README.md)

## Structural conditions

Assume $G$ has no edge reduction. An edge in zero triangles can be deleted. For an edge in a unique triangle, pack that triangle, delete the edge, and select the other two edges. Thus every edge belongs to at least two triangles. Four common neighbors cannot induce five or six edges by the [diamond and clique reductions](../diamond-neighborhood.md). These exclusions use the global maximum-degree bound in the diamond case.

Label the chosen edge $01$, and label the common neighbors $2,3,4,5$ in cyclic order. The core contains $01$, its eight spokes to the common set, and the four cycle edges. For each endpoint $v$, use the component of $G[N(v)]$ containing the opposite endpoint. It includes the other five core vertices and at most six private vertices. The private sets of the two endpoints are disjoint.

A common vertex has link degree three in the core at either endpoint. It can therefore contact at most one private vertex on each side. A private vertex has link degree at most four counting these contacts. Every private component retained on a side meets a common vertex. A triangle using one of the retained spokes lies wholly in its endpoint and its specified link component.

The check constructs each side with its core. A locally observed codegree greater than four is impossible. If a locally observed codegree is four, all its common vertices are known; five or six observed edges among them give one of the earlier reductions. For a spoke at the modeled endpoint, the local codegree is exact because the model includes its whole link component. Only for such spokes may the check also reject an observed codegree below two.

## The cost of a side

Fix the common spokes already spent by the core packing and those already selected by the core cover. These two sets may overlap. Let $D$ consist of the private edges and the contacts. A side construction chooses

- a packing $A$ of triangles wholly inside the private graph,
- a matching $M$ in $D-E(A)$ avoiding the common vertices whose spokes are spent,
- a private set $Q$ such that each edge of $D-E(A)$ outside $M$ meets $Q$ or a common vertex whose spoke is selected.

Extend the packing by $A$ and all endpoint triangles on $M$. Extend the cover by $E(A)$, $M$, and the private spokes to $Q$. These additions cover all endpoint triangles using private vertices. The added cover size minus twice the added packing size equals

$$
|A|+|Q|-|M|.
$$

The minimum of this quantity is the side cost for the specified pair of boundary sets. The minimum is taken separately at each boundary choice; only one choice is used per side of any assembled certificate.

The checker enumerates the possible sets $E(A)$ by adding disjoint private triangles. For fixed $A,Q$, private edges of $D-E(A)$ disjoint from $Q$ are forced into $M$. They must be a matching. Enumerate the contact edges also used in $M$, checking that their private endpoints are distinct and free. A maximum matching on the remaining private vertices completes $M$. It remains to select exactly the common spokes needed by the contacts still uncovered, or any superset. This procedure gives the stated minimum using integer arithmetic.

## Combining two sides

A reduction at one endpoint can suffice. In the five-vertex link core take a matching and a vertex cover of its remaining edges. Match its edges to triangles at the endpoint and select those edges and the spokes to the cover. The induced boundary sets allow the side construction to attach. A nonpositive total cost reduces the spokes in that link component.

For the other patterns, use one of [six explicit core packings and covers](core-packings.json). The verifier checks disjointness of the triangles, coverage of every core triangle at the pair and selection of every spent edge outside the pair. For a core choice $(S_0,X_0)$, add the two side costs to $|X_0|-2|S_0|$. A nonpositive sum gives the required packing and cover.

The count includes all $62{,}246$ admissible patterns after the structural tests. An endpoint matching handles $46{,}098$ directly, and private triangles permit $4{,}594$ further single-endpoint reductions. The remaining $11{,}554$ sides need only eleven boundary coordinates for the six core choices. Their coordinatewise maximal vectors number eleven. All $121$ ordered pairs of maximal vectors have a nonpositive total cost; the worst minimum is zero. A vector dominated coordinatewise by one of these representatives can use the same core choice at no greater cost. [Recorded result](results.json)

Finally, take $F$ to consist of the spokes into each marked link component. In the pair case $uv\in F$, and a singleton case also marks a nonempty component. Every packed edge outside $F$ belongs to the cover $X$. Every triangle using $F$ meets $X$. Hence a packing and cover of $G-(F\cup X)$ extend with increments $|S|$ and at most $|X|\le2|S|$. Unspecified edges between the private sets cannot occur in a triangle on a marked spoke. This proves the assertion for the original graph.

## Reproduction

From the repository root, run the following with Python 3.10 or later and a C++20 compiler:

```sh
python3 topics/tuza/four-cycle/verify.py
```

The [driver](verify.py) enumerates private graphs from all labelled masks at orders zero through six using adjacent-transposition orbits, checks the six core certificates, and compiles the [side checker](side-profiles.cpp) in a temporary directory. The initial unrestricted computation used every core template and 256 boundary coordinates. The six supplied templates suffice to reproduce the theorem. The underlying triangle packing–covering framework and the prior degree-ten computation are due to Puleo and Kandasamy. [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006) · [Kandasamy, §§2–5](https://arxiv.org/html/2610.15269v1)
