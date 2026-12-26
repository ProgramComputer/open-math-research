# Cyclic switches, checks and source comparison

For the [cyclic result](cyclic.md) use the original [Tuza question](https://doi.org/10.1007/BF01787705), [the shared source record](sources.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). This is a conditional theorem about a fixed maximum packing. It gives no general existence of a suitable system of routes.

## Contact labels

Ruilin Shi's [working paper on book exchanges, lines 5251–5367](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L5251-L5367) calls a member bare when it has no private page. The label of a triangle with two packed edges is its remaining unused edge. The graph on these labels has the original vertices. Shi's coloring estimate gives the factor two when all members are bare and the labels form a bipartite graph. The preceding cycle estimate distinguishes repeated labels and imposes local compatibility on the contact slots. The [earlier comparison](../packing-units/interactions/active-review.md) gives further references.

Our hypothesis uses the occurrences of targets among selected contacts. In the entire-packing case it implies that the designated bases cover everything. It does not force the label graph to be bipartite. The examples in Section 5 of the proof have bipartite labels by construction. The following identification gives a connected example beyond that coloring hypothesis.

Take the base graph with two copies of the residues modulo $50$. Join point $i$ in the first copy to points $i,i+1,i+3$ in the second. It is cubic, connected and bipartite. There is no four-cycle because the six nonzero ordered differences of $0,1,3$ are distinct modulo $50$. Form the example of [Section 5](cyclic.md#5-a-family-with-no-ordinary-page-anywhere), and identify the new vertex of the edge joining the two zeroes with point $25$ in the first part.

The graph before identification has 150 packed owners. The identified vertices were at distance $12$ in the full graph and at distance $13$ in the graph of the unused labels alone, as checked by the two breadth-first searches below. Since the original distance was greater than three, no edge coalesces and no new triangle appears. A new triangle would yield a path of length three joining the original vertices. All incidences, page counts and route conditions therefore persist. There is no four-clique after identification either. In such a clique through the merged vertex the three incident edges would have to come from the same original vertex, since no triangle is new. The label path closes into an odd cycle. Every label originally occurred in one contact, so labels outside all triangles are irrelevant here.

This comparison distinguishes one sufficient condition. It makes no priority claim and does not exclude other methods on the example. In particular the bases already give the optimum once the full triangle list is known.

## Commands and expected outputs

Use Python 3.10 or later, the standard library, assertions enabled and a shell with diff. From this directory run

~~~sh
python3 -B cyclic-check.py | diff -u cyclic-check.log -
python3 -B labels.py | diff -u labels.log -
~~~

Expect no differences.

The [first script](cyclic-check.py) has three parts.

1. It constructs the point and line examples at primes 3, 5, 7 and 11. It enumerates every triangle and checks the hypothesis and claimed cover incidences. The last example has 1,331 owners.
2. For three rows with five targets and four rows with six targets it enumerates all lists of three distinct targets per row with maximum load two. It removes one target occurrence at every row plus one more occurrence at one row. It then checks matchability directly by augmenting paths. A smaller number of deletions preserves the existence of a matching. These are abstract Hall checks, which do not assume any geometric realization.
3. It tests the bound on exits for all walks described by one successor per row, up to five rows with two possible external successors. It excludes self-targets but allows all nonempty starting sets and unrestricted merging.

See the [recorded output](cyclic-check.log). The [second script](labels.py) constructs the odd-label example, computes the two distances, compares all triangles before and after identification, and checks each row, anchor and target count against the [log](labels.log). The finite checks supplement the mathematical proof. No Lean or Rocq verification is claimed.

On 26 December 2026 UTC the coordinator also searched X directly in Chrome, using the Latest tab. The query `Tuza ("triangle components" OR "prescribed pages" OR "promotion" OR "tight graphs" OR "pageless")` returned unrelated posts in the results inspected. The query `"Tuza" (conjecture OR "triangle packing" OR "triangle cover") since:2026-12-11` gave an explicit no-results message. Search coverage is limited.
