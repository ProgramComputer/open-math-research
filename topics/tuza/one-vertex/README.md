# Deletion groups for Tuza’s inequality

**Local theorem.** In any minimal counterexample, delete any one vertex. Mark the centers of odd wheels in what remains. Repeatedly mark the last vertex of a triangle with two marked vertices. [Theorem 1](marking.md) shows that every vertex must become marked. [Independent agent-assisted review](marking-review.md) passed.

[Corollaries 9 and 10](marking.md#5-iterating-the-local-condition) give a polynomial-time sufficient test for Tuza’s inequality. Delete the unmarked group in the original graph and repeat, possibly changing the exceptional vertex. If the groups exhaust the graph, the inequality holds. In particular, one exceptional vertex suffices if every triangle in the remaining graph has two or more vertices with bipartite neighborhoods there.

Run `python3 -B check_marking.py` here using Python 3 with assertions enabled. The [checker](check_marking.py) compares the largest admissible group with direct subset tests on all 1,024 labeled five-vertex graphs. It also checks the separating example for 2, 3, 5 and 10 copies. Expect five `PASS` lines. The proof is independent of these examples.

## Further restrictions on a first failure

* [Common neighbors after two deletions](after-center.md). If $x$ has bipartite link after deleting $z$, then $xz$ must be an edge of any first failure. In the graph without $x,z$ the same marking process must reach every common neighbor. In particular the inequality holds if every link after those two deletions is bipartite and the link of $x$ after deleting just $z$ is bipartite. [Independent review](after-review.md).
* [Changing links at both endpoints](activation.md). In $H=G-z$ consider edges whose endpoints both have nonbipartite links in $H$. If deleting any common neighbor makes both endpoint links bipartite, then Tuza’s inequality holds. [Independent review](activation-review.md).
* [Changing just one link](asymmetric.md). For each such edge in $H$, require at most two common neighbors. For each of them, deleting that neighbor must make at least one endpoint link bipartite. Which endpoint works may depend on the deleted neighbor. This includes the preceding test by [Lemma A](activation.md). [Independent review](asymmetric-review.md).

The reviews are agent-assisted. Only the examples use computations. The [52-vertex example](asymmetric.md#7-why-the-asymmetric-hypothesis-changes-the-test) distinguishes the last condition from the earlier tests. A [13-vertex illustration](asymmetric-review.md#a-small-illustration-of-why-the-endpoint-may-vary) explains why allowing the endpoint to vary matters.

### Example checks

Use Python 3.10 or newer with assertions enabled. No external packages are needed. Run from this directory.

~~~sh
python3 -B activation-test.py
python3 -B asymmetric-test.py
python3 -B checks/example.py
python3 -B checks/expanded.py
python3 -B checks/glued.py
python3 -B checks/wheels.py
~~~

The [first check](activation-test.py) counts 376,949 profiles for 29 vertices. The [second](asymmetric-test.py) counts 1,384,659 weighted profiles at shared centers and 45 two-deletion tests on 52 vertices. The independent checks cover [five sizes of the two-deletion example](checks/example.py), [24,650 tests on expanded links](checks/expanded.py), [the 52-vertex graph](checks/glued.py) and [the 13-vertex illustration](checks/wheels.py). Expect positive minimum surpluses in the expanded and glued link tests. The last script reports all 13 exceptions checked.

## Earlier special cases

In both results $G$ is a finite simple graph. We delete a single vertex $z$, place a condition on $G-z$, then prove $\tau(G)\le2\nu(G)$ for the original graph with **arbitrary** neighbors of $z$. Here $\tau$ is the least number of edges meeting all triangles and $\nu$ is the largest number of edge-disjoint triangles.

* [An independent set meets every triangle of the deletion](protected.md). Equivalently the remaining vertices split into a triangle-free induced graph and an independent set. The supports of the independent neighbors of $z$ are unrestricted. See the [independent review](protected-review.md).
* [Every neighborhood in the deletion is bipartite](odd-wheel.md). Equivalently $z$ belongs to every odd wheel of $G$. It can be a rim vertex or a center. See the [independent review](odd-wheel-review.md).

The proof in each case compares the cover cost after restoring a deleted edge with the packing size when a different edge is deleted in its place. Equality in the bounds propagates both pieces of information through the next matching reduction.

**Formal verification.** ⬜ None. These are partial results on [Tuza's conjecture](https://doi.org/10.1007/BF01787705). The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

See the [scope and source comparisons](sources.md). The [earlier argument](restricted.md) required a local matching criterion and permitted at most three exceptions. The first theorem above supersedes that restriction.
