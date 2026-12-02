# Independent four-center review

**Verdict: accepted, with the incidence classification as a separate premise.**
The independently written replay reconstructs all 83,521 ordered configurations
and checks a valid transported reduction certificate for every one. It imports
neither the producer's `four-centers/check.py` nor an incidence enumeration.
Its only positive-certificate input is `../four-centers/witnesses.json`.

This review establishes the final local four-center reduction. It assumes that
the complete link of each of its four centers is one of the three specified
triangle-containing types. Establishing that these are the only possible links
in a minimal counterexample belongs to the separately reviewed incidence layer.
Consequently this review alone does not establish the complete book-four
theorem, and it makes no claim about larger book number or general Tuza.

## Mathematical completeness of the model

The replay decodes the graph6 types independently:

| Complete link | Order | Unordered triangles |
|---|---:|---:|
| `HCrfbo{` | 9 | 3 |
| `J?BF@w{u@s?` | 11 | 1 |
| `J?Bcv@[MVC?` | 11 | 3 |

For every triangle in each link, each of its vertices has degree four, and
the graph on its four neighbors has exactly one edge. Consider the corresponding
clique of four ambient centers. For any edge of this clique its two other
centers are common neighbors and are adjacent. Thus this is the unique edge
among its four common neighbors. An exterior vertex adjacent to three centers
would supply a second edge in that common-neighbor graph. This is impossible.
The six center edges therefore have two exterior tips each, with the twelve
tips distinct and each adjacent to precisely the two centers of its edge.

Each center has the other three centers and six incident tips as neighbors.
Its remaining zero or two neighbors are private to it. They cannot coincide
with another site's private vertices or tips because that would give them a
second center neighbor. The complete-link hypothesis excludes further center
neighbors. In the intended irreducibility application, a component of order
nine or eleven is already the complete link: every additional nonempty
component would have minimum degree at least two and order at least three,
contradicting the ambient degree bound eleven. This last argument needs the
previous removal of edges of codegree zero and one.

The replay orders the three other centers at a site in every possible way,
orders each of its three tip pairs in both ways, and tries both orders of its
private pair. It reconstructs the original complete link from each extracted
site. Canonicalizing only the private pair leaves exactly seventeen site
patterns: eight without privates and nine with two. Hence all actual local
graphs occur among the 17^4 = 83,521 ordered site assignments. Allowing an
assignment that fails some additional ambient restriction is conservative.

The graph has four centers, twelve tips and zero to eight private vertices.
All edges visible from a center are specified by the four sites. The other
possible edges join exterior vertices with disjoint sets of center neighbors.
There are respectively 12, 24, 40, 60 or 84 such invisible edges according as
zero, one, two, three or four sites have a private pair. Adding all of them
cannot create a triangle containing a center. An exterior vertex outside this
local graph has no center neighbor because the four center links are complete.

## Independent certificate replay

The producer uses a generating set for its symmetry search. This replay instead
enumerates the full set of 24 center permutations times 64 independent tip-pair
flips, giving 1,536 explicit maps. Private vertices are then canonically relabeled
at their sites. For each of the 188 supplied representatives it checks the
certificate on the reconstructed graph, adds every invisible edge and checks
that the marked triangle set is unchanged. It transports the witness under
the explicit maps and directly checks one resulting certificate on every
ordered configuration. It also checks that a configuration belongs to exactly
one supplied representative's orbit. The resulting 188 orbits cover all
83,521 assignments.

For every certificate, let F consist of all edges incident to a center, let S
be the supplied triangle packing, and let X be its supplied selected edges.
The replay verifies all of the following directly:

* F is nonempty and every edge of X belongs to the known local graph.
* The triangles of S exist and are pairwise edge-disjoint.
* Every edge of S outside F belongs to X.
* Every triangle touching F meets X.
* |X| is at most 2|S|.

There are 186 representative witnesses with equality and two with a surplus
of one edge. No equality assumption is needed. The known graph orders are
16, 18, 20, 22 and 24; F has respectively 30, 32, 34, 36 and 38 edges.

These checks are sufficient in the ambient graph. A triangle touching F
contains a center and is among the triangles just checked. Unknown exterior
edges do not alter this set. Deleting F union X leaves a smaller graph whose
packing can be extended by S, since every edge spent by S was deleted. Its
transversal can be extended by X. Thus any graph in the stated induction
class containing this configuration admits the required reduction.

## Reproduction and limits

From the repository root, with Python 3.10 or later:

```sh
python3 topics/tuza/book-four-eleven/review-four-centers/verify.py
```

The replay uses only the Python standard library and runs independently of
the producer code. It reports the source and witness hashes. Pass `--output FILE` to save the run record. The reviewed run completed in approximately nineteen seconds.

This is an independent exact finite check together with a mathematical
ambient-extension argument. **Formal verification: none.** No Lean or Rocq
statement or kernel-checked completeness theorem is claimed. The three-type
incidence classification and the preceding reductions remain separate
dependencies. No remote operation was performed during this review.
