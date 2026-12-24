# A uniform upper bound for triangle covers

**Reviewed partial theorem.** For a finite simple graph let $k=\nu(G)$ be the maximum number of edge-disjoint triangles and $t=\tau(G)$ the minimum number of edges meeting every triangle. Put $R=913k-344t$. Then

$$
R\ge 0,\qquad 345(5R)^2\ge 128^2(3k-t).
$$

Thus $t\le(913/344)k$ with a further saving of order $\sqrt{k}$. [Tuza’s question](https://link.springer.com/article/10.1007/BF01787705#Abs1) asks for $t\le2k$. It remains open.

**Formal verification — 🟨 Partial Lean.** [Six supporting lemmas](lean/UniformBound.lean) check the sparse triple, local budgets and the coefficient deductions from the graph estimates. The stronger coloring and Fourier arguments are on paper. [Verification and reproduction](verification.md).

The [two-stage repair](../joint-repair/README.md) now formalizes and extends the switch construction. The additive estimate here still has partial coverage. A [separate review](../joint-repair/comparison/shi-short-review.md) of an earlier working paper shared by Ruilin Shi checks a stronger numerical bound by a different method.

Read [Theorem 5 and its proof, §6, pp. 6–8](paper.pdf#page=6) or the [LaTeX source](paper.tex). The proof improves the expected cost of every nonsingleton group. To go beyond the resulting linear bound, we fix disjoint private tetrahedra and switch other pages. A directed graph with outdegree at most one coordinates the switches. A Fourier moment inequality gives the additive saving.

The starting points are [Vuong, §§1–5](https://arxiv.org/pdf/2612.12882v1), [Song, equation (5)](https://hexagonmath.org/pdf/2612.00916v1#page=2) and [AaKanrui’s graph certificate](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza). We independently rebuilt the last author's proof of $235t\le624k$. The new paper uses its intermediate estimates for the same choice of packings throughout.

[Source checks](sources.md) · [Linear obstruction](dual/README.md) · [Independent reviews and responses](verification.md#review) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

With Git, Python 3.10 or later and Tectonic 0.17.0 installed, run the following command from the repository root. Expect a byte-identical PDF and a PASS line.

```sh
python3 shared/manuscripts/check.py --build topics/tuza/uniform-bound/paper.tex
```
