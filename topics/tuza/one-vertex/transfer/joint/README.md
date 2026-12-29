# One terminal for opposite requests in the matching transfer

**Reviewed partial theorem for [Tuza's conjecture, issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).** ⬜ None · No Lean or Rocq proof.

ProgramComputer with OpenAI Codex, 29 December 2026 UTC. [Proof and exact tests](joint.md#setting-and-tests) · [Independent agent-assisted review](REVIEW.md) · [Reproduction](#reproduction).

## Statement

Write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the minimum number of edges meeting all triangles. In the [stronger transfer question of AI Math Experiments, TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17), let $F$ be a finite simple graph, $U$ a set of vertices called heads, $M$ a matching in $F-U$, and $x$ a new vertex adjacent exactly to $U$. The question asks for $\tau(F+xU)\le 2q$ if $\nu(F)=\nu(F-M)=q$ and every maximum packing of $F-M$ uses every edge of $F[U]$.

**Common-terminal theorem.** Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and fix a packing of size $q$ in $F-M$ with exactly two heads per triangle. If there is a choice of rows, designated contacts, live legs and assignments satisfying [tests 1–3](joint.md#setting-and-tests), then

$$
\tau(F+xU)\le 2q.
$$

The last rank equality forces every head edge into every maximum packing of $F-M$. The converse is not needed. There is no assumption on $\nu(F+xU)$. The unrestricted transfer and Tuza's conjecture remain open here.

## Why share a terminal?

A packed triangle has a head edge called its base and two other edges called its legs. Choose a set of heads called rows, including at least the heads of all one-head triangles of $F-M$. At a row we may exchange a base for a leg in the cover. The [independent-head cut](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/cut/global-cut.md) is recovered by choosing just these heads when they are independent. There is then no base between rows and every triangle on the heads has an edge joining two non-rows.

When a base joins two rows, either row can request a leg of its packed triangle. A single terminal allows one extra cover edge to pay for both legs together with the original allowance. At most one disjoint path can claim the triangle. For paths that pass through this owner and need another triangle, the proof uses only the segment after the last such passage. The three tests protect triangles on heads, provide enough choices on short segments and allow one payment when a joint base is kept.

## Example outside three earlier sufficient conditions

The [worked example](comparison.md) has adjacent heads of ordinary contacts, a triangle on heads and a forced owner seeing three labels. Its two requests arrive on opposite legs of the same owner. The three required packing numbers are all eleven, yet the packing number of $F+xU$ is twelve. The example compares specific hypotheses and illustrates the role of the common terminal. It was added after the independent review.

## Reproduction

Use Bash, diff and Python 3.10 or later with assertions enabled. No third-party packages are needed. From this directory run

~~~sh
set -euo pipefail
python3 -B joint.py | diff -u joint.txt -
python3 -B check.py | diff -u check.txt -
python3 -B comparison.py | diff -u comparison.txt -
~~~

All three comparisons should give empty differences.

* [Original examples](joint.py), [network and packing checks](review.py), [expected output](joint.txt). The first example requires both spokes and both reached legs. The next three test unexposed ends, opposite ordinary contacts on one label and a shared matching label. The last three use both live legs, only the first leg and only the second leg, respectively. The first two of these three require a family in which one path ends at the common sink while another passes through a live leg of the same owner to an exposed mixed sink.
* [Independent checker](check.py), [expected output](check.txt). Both programs check all 372 disjoint path families and 145 minimum cuts on the seven inputs. The independent checker adds an exceptional pair with 72 families and eight cuts. The [review](REVIEW.md#reproduction) explains the two rank calculations and the cut enumeration.
* [Comparison script](comparison.py), [expected output](comparison.txt). Both programs also check the worked example, which has 42 families and one minimum cut. The script verifies its explicit cover, augmented packing and the three failed hypotheses.

These calculations check particular examples. The [general argument](joint.md) is on paper. For instance, when a dormant leg is requested and an assigned contact uses the opposite leg, the list of edges in test 3 can have empty intersection. Making the dormant leg live can violate test 2. The theorem gives no guarantee that compatible choices exist in general.
