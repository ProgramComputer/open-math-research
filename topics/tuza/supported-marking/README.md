# A triangle cover inside any maximum packing of a four-clique-free graph

**Reviewed partial theorem toward [Tuza’s conjecture](https://doi.org/10.1007/BF01787705).** Fix any maximum packing of $k$ edge-disjoint triangles in a finite simple graph without a four-clique. A page is another triangle containing exactly one packed edge. Let $a$ count packed triangles that share an edge with at least one page. Let $r$ count those sharing an edge with at least two distinct pages. Some set of packed edges meets every triangle and has size at most

$$
3k-a-r.
$$

In particular, $a+r\ge k$ gives Tuza’s bound of $2k$. The bound is strict when $a+r>k$. The choice of packing matters. The case of arbitrary four-clique-free graphs remains open.

**Formal verification — 🟩 Full Lean.** [Theorem and comparison](lean/Comparison.lean) · [Separate statement](lean/Specification.lean) · [Build and kernel checks](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25601260.svg)](https://doi.org/10.5281/zenodo.25601260)

[Theorem 1, page 1](paper.pdf#page=1) · [Proof, pages 3–5](paper.pdf#page=3) · [LaTeX](paper.tex) · [Blind review](review.md) · [Sources and earlier bounds](sources.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## Why the second page matters

Select every packed edge used by a page, and all three edges of each packed triangle without a page. In any triangle left over, two packed edges point to the same vertex. Each of their owners has exactly one page. Marking just one of those edges suffices when the third edge is packed. The direction of that third edge tells us which edge to mark. Two marks on one owner would give a larger packing.

When $a=k$, the $k$ edges used by pages leave a budget of $k-r$ other packed edges. This settles the [pure type-one question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md) under the additional four-clique exclusion.

## Rebuild the manuscript

Use Python 3.10 or later, Tectonic 0.17.0, Poppler and network access for citations. From the repository root run

```sh
python3 shared/manuscripts/check.py --build --links topics/tuza/supported-marking/paper.tex
```

Expect a clean six-page build, matching PDF text and successful citation and file checks.
