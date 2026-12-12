# Independent audit of the two-route and saturated-incidence bounds

This agent-assisted review checked the graph definitions, the local certificates, the finite inequalities and the passage to the global graph. It confirms the two routes and the saturated-incidence cut for edge-minimal counterexamples with maximum degree eleven and book number at most five. The finite replay uses exact integers. There is no Lean or Rocq verification.

## Matched endpoints

The predecessor tight-edge catalogue has 100,119 rows. The checker constructs the two endpoint stars on a single labelled graph. The known matching theorem excludes the 712 rows with a second edge in six four-cliques at an endpoint. Degree eleven at both endpoints leaves 98,321 rows. We verified four predecessor Hall reductions and each of the new 82,232 packing–cover certificates against its exact input orientation. For each literal, the packed triangles have disjoint edges, all selected edges exist, and their count is at most twice the packing size. Each unselected packed edge is incident to an original center, and every triangle on it is hit. The remaining domain consists of 16,085 pairs.

Independently encoding the five pages in each pair gives 71 possible demand signatures. The signature uses the same permutation of the common vertices in both arms and permits an independent permutation within each private set and an exchange of arms. The discarded edges between private sets cannot change a recorded quantity. For incoming weights we inspect actual edges in the two known endpoint links. They must avoid the endpoints by the matching theorem. An edge on two common pages would be opposite the root in a four-clique, which cannot contain two tight edges by the predecessor. Thus each incoming edge is represented once. Its signature can be read in the complete observing link. We maximize the total incoming weight over a single matching across both endpoint links. Comparing with the weight directed to the five pages gives the following exact minima.

| Potential | Maximum incidence weight | Minimum outgoing minus incoming | Pairs attaining minimum |
|---|---:|---:|---:|
| Two routes | 24 | 48 | 26 |
| Saturated pages | 5 | 6 | 45 |

Exactly fourteen signatures have positive saturated weight. In each, both private sets have size $4-|C|$, so each endpoint has $1+|C|+(4-|C|)=5$ neighbors in the observing link. The corresponding two spokes lie in five triangles apiece.

## Unmatched observers

At most five tight edges can be visible at an unmatched vertex, since they form a matching on at most eleven neighbors. Four or fewer have weight at most 96. Five marks require a link of order ten or eleven. We enumerate all graphs of these sizes with minimum degree at least two and maximum degree at most five, including disconnected graphs. The upper bound follows from the book bound and the lower bound from edge-minimality. A vertex incident to at least six triangles in the link is impossible, since its spoke then lies in at least six four-cliques while the observer is unmatched. A five-matching of actual tight edges in such an ordinary link must consist entirely of the 71 signatures derived above.

The raw enumeration gives **6,024 graphs with at least one supported matching, 9,800 five-edge markings, and 4,882 distinct signature multisets**. The maximum weight across all these markings is exactly 96. This raw result suffices. As a separate check on the optimization input, classifying the elementary cone reductions leaves 5,642 graphs, 9,406 markings and precisely the original 4,751 multisets. Their maximum is again 96. All counts precede any joint exterior gluing and any use of the family-89 exclusion.

## Global consequences

Contract each member of the tight matching $T$ to a node. A directed incidence starts at a tight edge and ends at the node containing its page, or at the page if it is unmatched. For any $S\subseteq T$ the total outgoing weight minus all incoming weight at its ends is at least $48|S|$. Summing cancels every internal incidence exactly once. The remaining expression subtracts nonnegative weight entering from outside $S$, so the actual weight leaving $S$ is at least $48|S|$.

Give each incidence capacity one, each source arc to a tight edge capacity two, and each sink arc from an unmatched vertex capacity four. For a source-side cut with tight nodes $S$ and unmatched nodes $W$, incidences leaving $S$ and landing in $W$ carry at most $96|W|$ weight. Each remaining incidence carries at most 24. Hence crossing incidence arcs contribute at least $2|S|-4|W|$ to the cut. Source and sink arcs contribute $2|T\setminus S|+4|W|$. Every cut has capacity at least $2|T|$. Flow integrality gives two incidence-disjoint routes starting per tight edge, with at most four routes ending per unmatched vertex. Flow cycles can be removed. The disjointness concerns the directed incidence arcs of the contracted network.

Writing $U=V(G)\setminus V(T)$, terminal capacities give $2|T|\le4|U|$, and $|V(G)|=2|T|+|U|$ gives $5|T|\le2|V(G)|$. Each final incidence at $z\in U$ uses two neighbors of $z$ that form a tight edge, and the tight edges visible there are vertex-disjoint. Thus $\sum_{z\in U}d(z)\ge4|T|$. The $2|T|$ matched vertices each have degree eleven, giving $2|E(G)|\ge26|T|$.

For the saturated potential the same internal cancellation gives at least $6|S|$ weight leaving $S$. Each of these incidences weighs at most five, hence at least $\lceil 6|S|/5\rceil$ distinct positive incidences leave. When $S=T$ every page reached is unmatched. If $T$ is nonempty, more than $|T|$ such incidences leave, so some tight edge has two distinct unmatched pages with both spokes saturated. In fact at least $\lceil |T|/20\rceil$ tight edges have two or more, since each edge has only five pages.

## Portable reproduction

Provide the paths to the predecessor catalogue, the public signature order, the two potential tables, the four predecessor Hall literals and the 82,232 new literals. The optional comparison reads the original list of 4,751 multisets. The verifier uses the Python standard library, a C++20 compiler, and nauty's graph generator. The recorded check used the nauty 2.6r4 generator.

```sh
python3 -B verify.py --survivors "$catalogue" --signatures "$signatures" \
  --routes "$routes24" --saturated "$saturated5" --four "$four" \
  --literals "$mixed" --comparison "$multisets" --geng "$geng"
```

[Recorded run](replay.txt) · [Independent verifier](verify.py) · [Graph and signature definitions](geometry.py) · [Ordinary link census](census.cpp)
