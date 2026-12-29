# Preserving all dropped bases in the packing comparison

⬜ **None** for Lean or Rocq. This is an independently reviewed partial reduction for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).

[Theorem 1 and proof](paths.md) · [Independent mathematical review](review.md) · [Example checker](paths.py) · [Independent rank checker](audit.py)

Let $U$ be the neighbors of a new vertex $x$ added to $F$. Keep the three equal packing numbers $q$, the packing by triangles with two heads and the local exclusions in [the earlier head argument](../heads/README.md). For the precise hypotheses see [§1](paths.md#1-reduction-to-a-graph-on-the-heads). We construct a subgraph $H$ of $F[U]$ with

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

In particular a counterexample minimal by edge count cannot have this structure. There is no requirement on how the missed triangles are oriented or overlap. We have not removed the conditions on the initial packing and the local contacts.

The difficulty is that replacing a native triangle can consume a head edge needed for a later comparison. The new argument follows successive replacements as long as they release a useful leg. It separates the last provisional matching from the replacements used in the packing. This makes every dropped edge available at once, including all edges of a maximum packing in $H$.

## Checks

Use Python 3.10 or newer with assertions enabled. From here run the [three checks](review.md#reproduction-and-adversarial-examples). Expect empty differences. They cover eight examples, six more adversarial graphs and both choices for a final provisional edge. The argument itself is independent of these computations.

ProgramComputer used OpenAI Codex for research, writing, implementation and independent agent-assisted review. The review identified an ambiguity about which requests must be met. Lemma 2 now states that the base payment need not meet them.
