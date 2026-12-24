# Independent review of the overlap condition

**Verdict on 24 December 2026.** Pass for the stated partial theorem, including the local lemma for at most nine shared colors. This agent-assisted review covers the [argument](README.md) and the [finite calculation](verify.py). It makes no claim of historical priority. Lean and Rocq coverage is ⬜ None.

## Scope and sources

[Zsolt Tuza, *A conjecture on triangles of graphs*, 1990, abstract](https://link.springer.com/article/10.1007/BF01787705) asks for a cover by at most $2k$ edges whenever a graph has at most $k$ pairwise edge-disjoint triangles. Taking $k=\nu$ gives the equivalent inequality $\tau\le2\nu$. Here the graph is finite and simple. Each triangle must contain exactly one marked edge. Each auxiliary component must be ordinary or the specified 13-vertex circulant $Z$ with 26 distinct colors. Every nonempty subfamily of the latter components must contain a member with at most nine colors shared with the rest of that subfamily. The theorem gives the full factor two under those hypotheses. It leaves the unrestricted conjecture open.

I checked [Vamshi Jandhyala, Hexagon 2612.03499v1, 17 December 2026](https://hexagonmath.org/2612.03499v1) against the following uses.

* [Equation (3), p. 8](https://hexagonmath.org/pdf/2612.03499v1#page=8) uses the same marking. Unmarked edges are vertices of $F$, and marked edges are colors. A packing must avoid repetition of both. Once the marked part of a cover is fixed, the remainder is exactly a vertex cover after color deletion.
* [Lemmas 4.1(iv), 4.2 and 4.3, pp. 8–10](https://hexagonmath.org/pdf/2612.03499v1#page=8) use augmented chains over $\mathbb F_2$. In degree shifted by one, $P_b$ means vanishing in all degrees below $b$. The tensor product for disjoint unions adds these bounds. The ordinary-graph lemma uses subgraph exclusion, which survives edge and vertex deletion. Its induction either deletes an edge, splits a degree-two vertex, uses a cone point, or reaches an excluded component. The deficiency lemma needs bounds for every color deletion and zero for deleting all colors. It permits unused colors. The residual complexes here meet those conditions.
* [Proposition 4.7, pp. 11–12](https://hexagonmath.org/pdf/2612.03499v1#page=11) applies to triangle-free connected edge-critical subgraphs of minimum degree at least three and odd cover number. Their order is at least 13, with degree four throughout at equality. Since $Z$ is triangle-free and 4-regular, no proper subgraph contains such an obstruction. I also tested this premise independently below.
* [Theorem 4.8, pp. 12–13](https://hexagonmath.org/pdf/2612.03499v1#page=12) uses an independent vertex transversal and permits an additive loss $t-p$. The comparison in the example is with this specific bound. The [release description](https://hexagonmath.org/2612.03499v1) limits its Lean claim to Theorem 1.1 and Corollary 1.2. It supplies no formal check of these topological inputs.

## Finite calculation

I ran `python3 verify.py` with Python 3.13.5 and assertions enabled. The checker returned cover number nine and index four for $Z$. All $3{,}124{,}550$ nine-edge sets were covered. There were $51{,}162$ orbits using one reserved edge and $9{,}173$ using two, representing $2{,}650{,}284$ and $474{,}266$ sets respectively.

The affine maps preserve the difference set, form a group and act transitively on edges. Normalizing the first reserved edge preserves both sides of the inequality. The program checks disjoint orbits and their total cardinality. Smaller shared sets follow by enlarging to size nine, since this decreases or preserves the allowed budget.

For a matching $R$ of size $r$, adding its $2r$ endpoints to a cover of $H$ suffices whenever $|D\setminus A|\ge r$, using $c(H)\le2b(H)$. The remaining cases consist precisely of subsets of $A\setminus R$, with one additional outside edge also allowed for pairs. The recursion visits all subsets on each successful branch. Testing an extra shared edge with the larger budget does no harm because the full subset is also tested at the smaller budget. A returned witness works for every deletion simultaneously.

The cover recursion branches on the endpoints of an uncovered edge. The homology routine starts with the empty matching and extends in strictly increasing edge order, so it visits each matching once. Modulo two, the boundary deletes each constituent edge once. Consecutive ranks subtract from the number of faces in each shifted degree. No matching exceeds six edges, so the loop detects the first nonzero group or certifies acyclicity. The finite bound 99 on acyclic pieces is safe. The sum of the bounds is used without truncation.

### Independent reconstruction

I wrote and ran two separate calculations as cross-checks. Use Python 3.10 or later and a C++17 compiler with GCC or Clang bit-count intrinsics. Run these commands in this folder with assertions enabled.

```sh
python3 proper.py
c++ -O3 -std=c++17 local.cpp -o local
./local
```

The [proper-subgraph check](proper.py) should count 6,527 candidates. The [independent local check](local.cpp) should print `2650284 474266 51162 9173` before the rank computation count.

1. I enumerated all vertex subsets inducing minimum degree at least three in $Z$. Any further edge deletions preserving that minimum degree are a matching on the vertices of induced degree four. This gives $13,26,130,897,5461$ labeled candidate subgraphs at orders nine through thirteen, respectively, with none smaller. For independence number $a$, criticality requires each edge to be the unique induced edge on some $(a+1)$-set. Among all 6,527 candidates only $Z$ itself was edge-critical with odd cover number.
2. I used a separate C++17 implementation with integer edge masks, a cover recurrence choosing a vertex or all its neighbors, direct subset iteration, matching enumeration by the partner of a vertex and row elimination from the smallest column. Both optimized and undefined-behavior-sanitized runs with Apple Clang 21.0.0 reproduced both orbit and subset counts. The numbers of matchings of sizes zero through six were $1,26,247,1066,2106,1664,351$. The augmented boundary ranks from sizes one through six were $1,25,222,844,1261,351$. These give $b(Z)=4$.

## Global assembly and example

Reservations occur before the minimizing deletion set $X$ is chosen. Different components have disjoint vertex sets in $F$. Removing all active copies touched by a reserved color ensures that later reservations use fresh colors. Every unselected exceptional copy loses an edge. In a selected copy, any deleted color from another reservation was reserved later and therefore belonged to its shared set when selected. A charged color must belong to $X$ and cannot occur in a later selected copy. Injectivity within each selected copy then bounds all charges together by $|X|$, even if ordinary components reuse those colors. The cover estimate consequently costs at most twice the packing lower bound evaluated at its minimizing $X$.

The odd-cycle construction uses disjoint interfaces in each copy. A base vertex belongs to one copy or two consecutive copies. Three such supports meeting pairwise have a common index because a cycle of length at least five contains no triangle. Thus a base triangle would lie inside a single induced copy, which is impossible. Each exceptional projection meets only its two neighbors, in one different edge each. This gives $p=\lfloor m/2\rfloor$ and $t=\lceil m/2\rceil$. Additional hubs on twelve vertices yield only ordinary components. The example verifies the claimed one-unit difference from Theorem 4.8's estimate and makes no assertion about all other methods.
