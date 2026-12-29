# Matching transfer with adjacent active heads

**Reviewed partial theorem for [Tuza's conjecture, issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).** ⬜ None · No Lean or Rocq proof.

## Statement

Write $`\nu`$ for the maximum number of edge-disjoint triangles and $`\tau`$ for the minimum number of edges meeting every triangle. In the [stronger transfer question of TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17), take a finite simple graph $`F`$, a set of heads $`U`$, a matching $`M`$ in $`F-U`$ and a new vertex $`x`$ with neighbors exactly $`U`$. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and assume that $`F-M`$ has a packing of size $`q`$ in which each triangle has exactly two heads. These packing triangles are called owners. An owner's head edge is its base. Its other two edges are its legs.

**[Theorem](adjacent/dense.md).** Suppose the head graph $`H=F[U]`$ is triangle-free. Mark a head for this test if some leg at that head lies in at least two triangles of $`F-M`$ with just one head, and the endpoints of its base have another common neighbor outside $`U`$. If no head so marked lies on a four-cycle of $`H`$, then

$$
\tau(F+xU)\le 2q.
$$

In particular, this holds whenever $`H`$ has girth at least five or is triangle-free of maximum degree at most three. The degree bound concerns $`H`$ alone. There is no independence condition on heads of one-head triangles. The [earlier cut theorem](../cut/README.md) allows arbitrary head triangles under an independence condition. Neither theorem settles the unrestricted transfer or Tuza's conjecture.

## Why the proof works

Buying all bases can leave too many one-head triangles to cover. The [connected examples](adjacent/family.md) give an unbounded excess. Buying one spoke from $`x`$ instead lets several owners move their base purchases to legs at that head. The main problem is deciding which heads to use without losing coverage of other triangles on those bases.

1. The [propagation lemma](adjacent/propagation.md) first explains safe switches at girth six. The [path lemma](adjacent/paths.md#how-a-single-extra-packing-member-arises) isolates the unpaid obligations. Each is a tree that may need one extra purchase.
2. [The branch argument](branches/branches.md) records both possible ends of an exchange path. In its auxiliary graph, a cycle supplies enough savings for the required switches. In a tree component, incompatible choices would give a packing of size $`q+1`$ in $`F`$.
3. [The girth-five argument](adjacent/girth-five.md) separates contacts on a leg from labels that merely propagate to it. Reserving two purchases for an owner reached on both sides lets the branch argument apply to the remaining choices. [Restricting the starting legs](adjacent/dense.md) gives the stated local condition.

The [four-cycle examples](four-obstruction/four.md) rule out charging a uniform one extra edge per active head in general. Their exact cover numbers still satisfy the desired bound.

## Independent checks

ProgramComputer used OpenAI Codex for research, writing and independent agent-assisted reviews. The reports cover [propagation](adjacent-review/propagation-review.md), [the path lemma and examples](path-review/REVIEW.md), [the initial single-branch argument](thick-slots-review/review.md), [the full branch argument](branches-review/REVIEW.md), [a second check on graphs](thick-slots-review/double-review.md), [girth five and the local condition](five-review/REVIEW.md) and [the four-cycle family](four-review/REVIEW.md).

We clarified the treatment of heads with just one active slot in a cyclic component, identified the surviving choices in the forced-label observation and distinguished a branch from a single parent chain. The corrected girth-five checker retains the pendant leg when removing the matching and asserts all four packing numbers. Digests in the dated reviews identify review inputs before these edits and formatting changes.

With Bash and Python 3.10 or later, keep assertions enabled and run the [checks](check.sh) from this folder.

~~~sh
bash check.sh
~~~

Expect the final line to start with PASS. The branch test compares the two choice procedures on 464,862 abstract instances and reconstructs 646,276 conflicting paths. The separate graph tests include deliberate failures of the packing hypothesis. These tests supplement the proof.

## Source check

The [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343) records the earlier literature and eligibility assessment. On 29 December 2026 UTC we revisited the original transfer question. GitHub searches included “TUZA-29” with “transfer” and “girth”, and “matching transfer” with either “Tuza” or “TUZA-29”. The web search also combined “triangle cover”, “packing”, “one vertex” and “matching removal”. [Shi's recent preprint](https://hexagonmath.org/pdf/2612.07236v1) reports a general bound with coefficient 49/20, a different conclusion. Its independent review is pending.

X Latest displayed no results for the following query in Chrome.

~~~text
("Tuza" OR "TUZA-29") ("matching transfer" OR "triangle packing" OR "triangle cover" OR "triangle transversal")
~~~

These searches have incomplete indexing and do not establish priority.
