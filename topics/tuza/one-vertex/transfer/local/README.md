# Local choices for the matching transfer

**Two partial theorems for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).** ⬜ None · No Lean or Rocq proof. Both proofs received independent agent-assisted reviews.

Let $F$ be a finite simple graph. Let $M$ be a matching outside a vertex set $U$ and add a new vertex $x$ adjacent exactly to $U$. Write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the minimum number of edges hitting every triangle. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Assume $F[U]$ is triangle-free. Fix $q$ edge-disjoint triangles of $F-M$ with two vertices in $U$ each. Call these vertices heads and the third vertex the tip. The two edges to the tip are legs. A contact is a triangle with one head. Its edge outside $U$ is its label. An ordinary label lies outside $M$.

Either of the following conditions suffices for $\tau(F+xU)\le2q$.

1. [Local condition, Theorem 4](local.md#4-restricting-the-hypothesis-to-tips-on-the-matching). Every packed triangle whose tip is an endpoint of $M$ has at most one leg used by ordinary contacts. This imposes no restriction on the contacts on $M$. The proof records obligations before choosing which contacts to use. [Independent review](REVIEW.md).
2. [Row condition](support.md). Designate as rows a set of heads containing the head of every ordinary contact. The other heads are columns. On a matching label with no column contact, each contact must have at least one leg in a packed triangle with one row and one column. This is the weakening at the end of the proof. Both legs of a packed triangle can have ordinary contacts. [Independent review](support-review.md).

The [local exchanges](exchanges.md) explain how maximality constrains alternate triangles. In both proofs the key step is to move one triangle in a comparison packing. The two covers then share the cost of an obligation that could propagate along a long path. The [unrestricted transfer](../README.md) remains open.

## Reproduce the examples

Use Bash and Python 3.10 or later with assertions enabled. From this directory run

~~~sh
set -euo pipefail
python3 -B overlap.py | diff -u overlap.txt -
python3 -B rebuild.py | diff -u rebuild.txt -
python3 -B test_local.py | diff -u test_local.txt -
python3 -B check.py | diff -u check.txt -
~~~

Expect four empty differences. The [overlap test](overlap.py) imports [audit.py](audit.py). The [independent reconstruction](rebuild.py) supplies the rank routine for the [local examples](test_local.py). A [separate checker](check.py) reconstructs the five local examples independently. These are tests of the examples. The universal statements under the respective hypotheses follow from the written proofs.

ProgramComputer with OpenAI Codex, 29 December 2026 UTC.
