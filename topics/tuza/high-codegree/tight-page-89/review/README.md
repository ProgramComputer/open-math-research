# Independent review of the signature-89 exclusion

Let $G$ be an edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five. Let $xy$ be an edge in six four-cliques. Its five common neighbors induce $K_{2,3}$. Write $D$ for the part of size three, and let $z$ be in the part of size two. The following configuration is excluded. Among the private neighbors of $x$, exactly one vertex $p$ sees $z$. Among the private neighbors of $y$, exactly one vertex $q$ sees $z$. The sets $N(p)\cap D$ and $N(q)\cap D$ partition $D$ and have sizes one and two in either order. This is signature 89 in the tight-page expansion’s zero-based ordering. The conclusion applies whether or not $z$ is an endpoint of a tight edge.

The result passed this non-blind, agent-assisted audit. It uses the earlier tight-edge matching, endpoint-degree and sorted two-center catalogue results. The four existing Hall reductions in the two-center archive were replayed as literal certificates. No Lean or Rocq verification is claimed.

## Catalogue and old neighborhoods

The [review driver](review.py) reconstructs the original endpoint links and their forced union from each pair in the 100,119-row predecessor catalogue. It tests all five original common neighbors as potential observers. At $z$ it takes the actual common link set of $x,y$, checks that it has three independent vertices, and identifies each endpoint’s remaining private neighbor in the observer link. It tests the two actual contact sets for cardinalities and disjointness. A separate link-triangle count detects a further tight spoke at an endpoint.

Exactly 4,176 full-degree pairs satisfy the contact condition. Six contradict the tight-edge matching theorem. Of the 4,170 remaining pairs, 4,059 have one qualifying $z$ and 111 have two. The audit verifies 4,142 literal packings and edge selections directly on the original pair. Four are the earlier Hall exclusions. Equivalently, starting after those four exclusions leaves 4,166 pairs with 4,138 direct literals. In each direct reduction the spent unselected edges are spokes of $x$ or $y$ and all triangles through them meet the selection. Other unspecified edges cannot change either original induced link. Each of the 28 remaining pairs has a unique qualifying $z$.

## Separation of the third center

Every original vertex belongs to at least one of the two specified closed endpoint neighborhoods. Since $z$ belongs to both, its adjacency to every original vertex is already determined. Its seven old neighbors are $x,y$, the three vertices of $D$, and $p,q$. The old graph induced on those seven vertices is known except for $pq$, whose ends are private at opposite endpoints. The two alternatives for $pq$ give precisely 56 chambers.

At most four further vertices can be adjacent to $z$. They lie outside both closed endpoint neighborhoods, because every vertex inside either has already had its adjacency to $z$ fixed. In particular they are nonadjacent to $x$ and $y$. Within the link of $z$ they may see any of the five old anchors $D\cup\lbrace p,q\rbrace$ and any of the other new vertices. An additional edge to an old vertex outside this anchor set and outside the link of $z$ does not change any of the three center links. This accounts for all possible ambient identifications and unconstrained edges needed by the reduction.

## Matching extension and budget

For each old certificate the auditor checks that the listed triangles $P$ form a nonempty edge-disjoint packing, that the selection $X$ consists of distinct old edges, and that all unselected packed edges are incident to $x,y$ or $z$. Every known triangle on these marks meets $X$. The auditor separately checks every old triangle at $z$. This includes triangles on an anchor spoke that is first packed in the extension.

Let $B$ record the occupied old anchor spokes in $P$, $F$ the anchor spokes selected by $X$, and $d=|X|-2|P|$. The auditor derives these values from the literal edge sets. In a completed pivot link let $Q$ be a subset of the fresh vertices whose $z$-spokes are bought. Every new rim edge with no end in $F\cup Q$ must be in a matching $M$ of new link edges which avoids $B$. The extension packs $z$ on $M$, selects the matching’s rims, and selects the spokes from $z$ to $Q$. Its total deficit is

$$
d+|Q|-|M|.
$$

The new packing is disjoint from the old packing because its only possible old shared edges are the $z$-spokes at the five anchors, and the occupied ones are forbidden. Every new triangle at $z$ meets a selected spoke or its selected rim. All other newly packed but unselected edges are $z$-spokes. By the old checks and the exact links at the three centers, the combined $X$ meets all ambient triangles on every spent unselected edge. A nonpositive deficit therefore gives a valid reduction by edge-minimality.

The [independent completion checker](extend.cpp) tests each $Q$. For a fixed choice it first verifies that the new edges missed by the selected spokes form a matching avoiding $B$. These mandatory matching edges occupy their endpoints. A deletion recursion on the remaining vertices tests whether enough disjoint edges can be added to reach $|M|\ge d+|Q|$. Optional extra rim purchases outside the matching are unnecessary: selecting a fresh spoke at one end of any such rim covers its triangle at the same cost.

## Complete finite check

The checker enumerates the actual number of fresh neighbors from zero through four. It sorts their five-bit contact masks, including a zero mask for an actual vertex with no old anchor contact. It tries every internal graph on that number of fresh vertices. An actual fresh vertex and each anchor must have completed link degree between two and five. The upper bound is the ambient book limit and the lower bound follows by reducing any ambient edge in zero or one triangle. Vertices and edges elsewhere remain unrestricted. Any case missed by all templates is joined directly to the concrete old graph and tested for a sixth page on an actual edge.

All 1,152 old templates in the 56 chambers checked. Each of the 28 chambers without $pq$ has 363,987 active-slot encodings, and each of the 28 chambers with $pq$ has 124,228. Of the resulting 13,670,020 encodings, 13,670,008 admit an extension and 12 already violate the book bound. There are zero residual cases. The producer’s count of 13,712,020 includes extra equivalent placements of unused zero-contact slots among active zero-contact slots. Removing vacant slots preserves the completed link, and padding any active-slot encoding recovers a producer encoding.

## Replay

Use Python 3.10 or later, a C++20 compiler and the system patch utility. From the parent topic folder run

```sh
python3 -B review/review.py . --tight-root ../tight-edge-matching
```

The [full run](full-run.txt) rebuilds the predecessor from its repository templates. For a shorter replay pass `--survivors` with the sorted 100,119-row output. The SHA-256 digests are `02c946c1f81bffbf5aa8123d937ee350c88d5dd15e0506b3bb4794e23744636c` for `two-centers.jsonl.gz` and `28337216aa6760d637a53784dd57e37d4d47ef852a19298beea0ca49ae313d20` for `three-centers.jsonl.gz`. The independent check reads these archives directly. [Archive replay](archive-run.txt)
