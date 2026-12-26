# Independent review of cyclic switches

26 December 2026 UTC. Agent-assisted mathematical review, independent of development and not blind. I checked [the cyclic proof](cyclic.md) at SHA-256 prefix `d940865f2090`, [the checks](cyclic-checks.md) at `3971cb1b3c1f` and [the ordered argument](layers.md) at `62c39644b5f2`.

**Verdict.** Theorem 1, Lemma 2, the weighted extension, Proposition 3 and the last-block variant pass. The theorem gives a conditional bound for one fixed maximum packing. It establishes no existence theorem for the routes in arbitrary graphs. The general conjecture remains open. No formal verification or novelty assessment.

## 1. Avoiding an actual triangle

All names refer to physical edges of the original graph. A demand triangle omits the bases in both $S$ and $D$ and contains a listed leg. Two residual sides would give that leg a page, so at most one side is unused. It can block at most one anchor across all rows. A shared target may block many rows but only one choice per row, as follows.

Two different routes in one row have different tips. For their targets to be incident, they must use the same endpoint of the base. The anchors therefore join both tips to the other endpoint. If the edge between the tips is residual, it forms a residual triangle with the anchors, contradicting [containment in a unit](../packing-units/units.md). If the edge is a selected leg, those anchors give it a page. If it is in $X$, the [unique tip](../packing-units/path.md) forces the anchors to be spokes. This exhausts the possibilities even when a tip is a vertex of some other owner.

After deletions, $q$ nonempty rows have at least $(d-1)q-1$ occurrences, strictly more than the capacity $(d-1)(q-1)$ of $q-1$ targets. The weighted argument instead leaves weight at least $q$ before the one possible anchor loss and strictly more than $q-1$ afterwards. Hall gives a matching in either case. Bases cannot be targets, anchors cannot recur or be targets, and all matched targets are distinct. A matched target that is an old leg is safe because **all** listed owners vacate their legs simultaneously. The matching may depend on the triangle.

## 2. The mixed case and strictness

I checked the substitution in Sections 3–5 of the ordered proof. The only edges the other changes can use from $S$ are the listed legs on the demand triangle itself. They are protected by the matching. No other unused edge in those changes can occur on a clean route, even when an ordinary side belongs to a unit. A coincidence of vertices alone cannot cause an edge conflict.

I checked the separation arguments for one type 3 position and for two such positions. In the latter case the two tips differ because the listed leg lacks a page. The units at the common vertex are separated from those at either private vertex by uniqueness of the common residual neighbor. A unit for one outer spoke cannot contain the other, since this would give a second residual common neighbor. Thus if either outer spoke is unused the changes work. The argument never requires freeing two conflicting packed outer spokes. With ordinary pages the [one-page-per-unit observation](multiple.md#1-local-conventions) applies to the connector. In the ordinary and type 3 case, meeting at a base endpoint requires choosing a different ordinary tip from the type 3 tip. Only the unit at the common endpoint can then need to avoid a further incident edge. Meeting at the apex excludes both base endpoints from both spoke units. Two ordinary pages can clash unavoidably only if all four cross edges are unused, giving a unit or contradicting the owner edges.

I used [the prior cover](multiple.md#5-the-cover) and its reviewed type 3 budget as inputs. The [purchase rules](donor-geometry.md#2-the-random-requests) buy every uncut core position, and each one-mark owner buys its mark. Each surviving triangle therefore has a paid edge when the distinct eligible listed legs are bought on the same cut. The cost change is $-2s+h/2$ in expectation. The previous strict margin persists if $X$ is nonempty. For $X$ empty and $D$ nonempty, $h=0$ and all bits equal cost more than the mean with fixed unit covers. Some outcome then costs less. For the entire packing in $S$, the bases cover and the packing supplies the matching lower bound.

## 3. Blocks

A requested target deletes one physical column, regardless of its multiplicity. A requested private anchor deletes only one occurrence. The expansion condition therefore leaves Hall's inequalities. Starting at requested owners and following the matched targets gives at most one exit per starting owner, even when walks coalesce or terminate in cycles. An inactive owner's leg cannot be used, by closure. External targets stay protected until their owner is processed or, for unused targets, until the end. A singleton cannot target its own leg because the other side would then also be packed. Removing its requested legs before choosing a move saves at least one request. These observations verify the $p$-request invariant.

For clean lists the only direct requests come from the demand triangle. Thus the weighted test on the final block alone suffices there when all listed legs lack pages. Earlier blocks still need arbitrary release. Without cleanliness, the ordered argument uses at most eight requests, with the largest case comprising one listed leg, one unused spoke and at most three packed spokes costing two new edges each. I found no use of arbitrary release under the weaker weighted hypothesis.

## 4. Graphs and finite checks

In the regular construction the fresh vertices are independent. Any edge among their old neighbors avoiding the two prescribed endpoints would complete a triangle or four-cycle in the base graph. Each route has one unused anchor. A repeated anchor would require a common neighbor of the two endpoints of a base. This proves the row and load counts and excludes private pages. In the incidence examples distinct points lie on at most one nonvertical line.

I checked [Shi's comparison](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L5247-L5355), in particular the coloring estimate at lines 5321–5350. In the identified example the underlying graph is connected by the shifts zero and one. The distances 12 and 13 reproduce. Identification cannot merge edges or create triangles, and an odd shortest label path closes to an odd cycle. This separates the stated bipartite condition only.

From this folder I ran with Python 3.13.5 and assertions enabled.

~~~sh
python3 -B cyclic-check.py | diff -u cyclic-check.log -
python3 -B labels.py | diff -u labels.log -
python3 -B cyclic-review.py | diff -u cyclic-review.log -
~~~

The logs match. I also ran `bash multiple-check.sh` and `bash mixed-check.sh` in the prior owner-cover folder. Both passed. The [independent checks](cyclic-review.py) include the following.

* I built the Petersen instance, then attached the six cliques of the [marked example](examples.md#3-a-surviving-pair-of-marked-positions) at one listed leg and added an ordinary book with two alternative pages. This gives 103 triangles, $s=15$, $h=1$, $k=22$ and cover number 25. The 15 bases and the book base account for 16 separate groups. The remaining 25 triangles have packing number six and cover number nine even after dropping the triangle on the shared leg for the cover lower bound.
* For 276 systems with three rows of sizes three to five and seven targets up to target permutation, I tested 38,934 weighted loss cases by direct enumeration of representatives.
* For a singleton followed by a two-row block I tested 1,220 systems, each with all 1,140 triples from 20 physical edges. I enumerated final edge-disjoint choices directly. The systems allow shared unused targets and targets on earlier or same-block legs.

The abstract tests allow incidences that need not be realizable as graph triangles. They supplement the arguments for arbitrary sizes. I checked the interfaces of the earlier results and did not independently rederive the full type 3 budget.
