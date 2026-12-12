# Independent review of the saturated pages in the three-vertex part

Let $G$ be a finite simple edge-minimal counterexample to Tuza’s conjecture, with maximum degree at most eleven and at most five triangles per edge. Call $xy$ tight if it belongs to six four-cliques. Its five common neighbors induce $K_{2,3}$ by the predecessor theorem. A common neighbor $z$ is saturated if $xz$ and $yz$ each belong to five triangles. **At least two of the three vertices in the size-three part are saturated.**

## Rooted graph reconstruction

The verifier uses the independently checked 100,119-pair catalogue. It reapplies the tight-edge matching and endpoint-degree theorems and checks the four earlier Hall literals and the 82,232 two-center literals. This leaves 16,085 possible full endpoint-star pairs. It recovers the parts of the common graph from the degrees induced there and tests saturation directly by intersecting the endpoints’ neighborhoods with the page’s neighborhood.

The local reductions use a page $z$ in the *other* part, the part with two vertices. Let $D$ be the three vertices opposite $z$ and $O$ its partner in the two-vertex part. In signatures 83 through 89, each of $xz,yz$ has one further common neighbor, respectively $p,q$, besides the other endpoint and $D$. The signatures specify the contacts of $p$ and $q$ with $D$. The edges $Op,Oq$ are fixed by the full endpoint stars while $pq$ has two possible states. The root program reads the public signature dictionary and tests both endpoint orders and all six orders of $D$. The four private vertices at each endpoint may be relabeled independently. Each code is the minimum over their 24 orders with the anchors fixed. Equal codes yield isomorphic wing problems.

## Ambient validity and exact prices

Take the nine-vertex core on $x,y,z,D,O,p,q$. The seven known neighbors of $z$ leave at most four additional neighbors. Any such new neighbor is outside both endpoint neighborhoods because those stars specify all their vertices’ adjacencies to $z$. Each private vertex of any of the three wings is adjacent to exactly its own center among $x,y,z$. A centered triangle is therefore on the core or has a unique wing, with a private vertex and a rim joining it to a private vertex or one of the five anchors of that wing. Possible edges between different wings lie in no centered triangle.

The core program constructs every packing of centered core triangles by successively including or skipping each triangle. It builds the inclusion-minimal covers of those same triangles by adding their three-element edge sets one at a time. For each earlier cover missing the next triangle, it adds each possible side, then takes the inclusion-minimal resulting sets. Induction shows that all minimal covers survive. For every packing and cover, it also buys every packed core edge avoiding the centers. It stores the best current deficit $|X|-2|P|$ for identical triples of occupied and selected anchor-spoke masks. Every stored value comes from an actual packing and cover.

At each wing one may buy further spokes and pack a matching of rims avoiding occupied spokes. A rim whose two spokes are unpaid must itself belong to this matching. The review checker branches on the unpaid graph. An unpaid edge hitting an occupied spoke requires buying one endpoint. A pair of incident unpaid edges requires buying at least one of its three endpoints. When the unpaid edges form an allowed matching, extend them by a maximum matching on the remaining available vertices. Buying one more spoke now releases at most one forced edge and increases the largest possible matching by at most one. Indeed a released edge can be restored by replacing at most two conflicting edges with it. Thus further purchases cannot improve the price. This proves that the recurrence finds the minimum of the additional spoke count minus the matched rim count. The price is between $-4$ and $4$ since every rim uses a private vertex and buying every private spoke is feasible.

Distinct wings never reuse an edge in their added triangles. Core-occupied spokes are forbidden and every added packing rim is selected. A nonpositive total of the core deficit and three wing prices gives an edge-disjoint packing and a cover of every triangle touching a packed edge. The covered triangle $xyz$ ensures the full packing is nonempty. Delete the packed edges and apply minimality in the remaining proper subgraph. This proves that the tested case cannot occur.

## Exhaustiveness of the third star

For each distinct pair of endpoint wings and actual $Op,Oq$, the verifier combines all core and endpoint prices into a table on the third center’s occupied and selected spoke masks. It separately visits both possible values of $pq$. It then enumerates each possible number of real private vertices from zero through four, their sorted five-anchor attachment masks and all internal labeled graphs. Reordering these private vertices preserves the existence of a reduction. Tied attachment masks still allow every internal graph. Every present spoke must have link degree at least two and at most five, by minimality and the book bound. This includes private vertices with no anchor contacts but at least two private neighbors. A root passes a given pivot graph only when some table entry plus the matching pivot price is nonpositive. Bit sets implement unions of successful root tests and retain the first failed graph for any other root. Success at a rooted occurrence requires both cross-edge states to pass on every pivot.

The replay checks all seven signatures by the same recurrence. In particular, its conclusions for 85 and 89 on the residual catalogue do not depend on importing those separate three-center theorems. No ordinary-link or matched-observer restriction is imposed.

| Signature | Rooted occurrences | Universally reducible occurrences |
|---|---:|---:|
| 83 | 15,574 | 15,330 |
| 84 | 13,369 | 13,211 |
| 85 | 515 | 515 |
| 86 | 925 | 917 |
| 87 | 880 | 872 |
| 88 | 50 | 50 |
| 89 | 28 | 28 |

The union across all rootings excludes 15,899 endpoint pairs. Of the remaining 186, fourteen have exactly two saturated pages in the size-three part and 172 have all three. These are catalogue counts. Each surviving graph configuration still requires its own ambient realizability and Tuza analysis. This is a non-blind, agent-assisted review of a partial theorem with no Lean or Rocq coverage.

## Reproduction

Use Python 3.10 or later and a C++20 compiler. Pass the absolute path to the checked high-codegree directory in `high` and its exported ordered 100,119-pair JSON in `catalogue`.

```sh
python3 -B check.py --high "$high" --survivors "$catalogue" --compare remaining.json
```

The replay compiles its own core, price and comparison code. Use `--residual output.json` to export the surviving original pair IDs. Each of the 31,341 rooted decisions was also compared with the producer’s handoff. They agreed for all seven signatures. [Recorded run](replay.txt)
