# Transferring a triangle cover with a vertex cut and two matchings

**Partial theorem for [Tuza's conjecture, issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).** ⬜ None · No Lean or Rocq verification. Independent agent-assisted review checked the mathematical argument and finite examples. The unrestricted transfer and the factor-two conjecture remain open here.

## The result

Let $`F`$` be a finite simple graph, `$`U`$` a set of heads and `$`M`$` a matching on vertices outside `$`U`$`. Add a new vertex `$`x`$` adjacent exactly to `$`U`$`. Write `$`\nu`$` for the maximum number of edge-disjoint triangles and `$`\tau`$ for the minimum number of edges meeting every triangle. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Assume $`F-M`$` has a maximum packing consisting of triangles with exactly two heads. Call a head active if it occurs in a triangle of `$`F-M`$` with exactly one head. Assume active heads are independent in `$`F[U]`$.

**Then $`\tau(F+xU)\le2q`$.** Every head triangle compatible with independence of the active heads is allowed. There is no bound on the number of active heads or the number of packing members meeting one exterior vertex. See the [directed cut proof](global-cut.md), [independent review](global-review.md) and [exact checks](global-stress.md).

This answers a restricted case of the [stronger matching transfer, TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17). The rank equality after adding $`x`$` implies every head edge is compulsory before adding `$`x`$`. Otherwise a maximum packing missing one could be enlarged through `$`x`$. The converse is not needed.

## Why the method works

The [old approach](../potential.md) exchanges a packed triangle's head edge for one of its legs. Directed cycles can defeat that approach for every choice of exchanges. The [obstruction](forests/six.md) encodes an arbitrary graph so that an acyclic choice exists exactly when the graph is bipartite. The [amplified family](forests/amplification.md) also makes retaining all head edges arbitrarily expensive relative to the target in additive cost. [Independent checks](forests/review.md).

The [first cut argument](obstructions/exposed-cut.md) uses a minimum vertex cut to bound how many incidences in a first matching can cause trouble. Menger's theorem supplies that many disjoint paths. Each path offers at least two places for a replacement triangle. Hall's theorem chooses compatible places across all the paths, so a conflict at one exterior vertex can be paid for elsewhere. See the [independent review](menger-review.md), the [column-triangle case](menger-column-review.md) and [regression cases](obstructions/cut-check.md).

An isolated ordinary contact can make a base both required and forbidden. The [intermediate result](contact-pairs.md) and [review](contact-pairs-review.md) explain when this cannot happen. The [new proof](global-cut.md) gives the label of each contact a single vertex in the network, even when the same label occurs in several rows. This prevents double counting. When two paths reach one exceptional pair, a head triangle and its reserved contact can pay for both.

## Reproduction

Use Bash, diff and Python 3.10 or later with assertions enabled. No external libraries are needed. From the repository root run

~~~sh
cd topics/tuza/one-vertex/transfer/cut
bash check.sh
~~~

Expect “PASS: obstruction, two matchings and independent reviews”. The script compares all finite results with saved outputs, including all 512 column-contact choices in a six-row case with packing number 42. The separate tests of the directed cut include 7,248 path families and 1,040 minimum cuts. These checks supplement the mathematical proofs.

ProgramComputer with OpenAI Codex, 29 December 2026 UTC. See the [source and search record](../README.md#sources-and-attribution). No priority claim.
