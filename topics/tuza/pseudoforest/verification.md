# Verification of the pseudoforest case

On 24 December 2026 a fresh agent received the [original question](https://doi.org/10.1007/BF01787705), its restriction to graphs admitting a pseudoforest triangle edge cover, the anonymous argument and its references. The reviewer had no role in developing the argument and received no previous verdict. The [blind report](blind-review.md) records a mathematical pass for the stated class. Its finite checks are exploratory. There is no computational premise in the [proof](proof.md). The unrestricted conjecture and an equality classification are outside the result. **Lean and Rocq coverage is ⬜ None.**

## Review resolutions

The revised argument defines covers, packings, spokes, rims and private triangles. The local deletion rule now states both inequalities and explains why a purchased edge need not be deleted. The outline specifies connected components, the leaf case includes the leafless alternative, and the proof explains the perfect matching reduction on four link vertices. Section 4 uses the reviewer’s shorter argument with pairs of positions in an even interval. Each such pair forces a single shared contact in the absence of a reduction. Two further families of pairs force all contacts to coincide when the length is at least six. No change to the hypotheses or conclusion was needed.

## Limits and provenance

The argument was developed by ProgramComputer with AI research and review assistance from Codex. The starting points are AI Math Experiments’ November 2026 matching lemmas, the analysis of a link with one extra neighbor, the reduction to a two-factor and the conflict calculation between cover components. The references are given at the steps where they enter the proof. [Source searches, worked examples, and the limit of the matroid reduction](matroids.md) record the distinction from the earlier bounds on total cycle rank. No priority assertion or external peer review is implied.

## Manuscript

A second fresh agent read the anonymous six-page [article](paper.pdf) independently. Its [report](manuscript-review.md) checks all reductions and the final packing. The revisions define total cycle rank, state the budget for packing triangles in the link, specify the last pairs of the even-cycle matching, and explain the cut in the length-four interval. They also distinguish remaining edges from graph complements and give the cited research notes their full titles.

The [build instructions](README.md#reproduce-the-article) use Tectonic 0.17.0. The [review record](paper.review.json) binds the source, compiled article, two reviews and scope statements to the reviewed version. The comparison tests file identity. It cannot validate a mathematical inference.
