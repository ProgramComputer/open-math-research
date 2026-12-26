# A necessary dense subgraph in a minimal failure of Tuza's conjecture

**Reviewed partial theorem · ⬜ None.** There is no Lean or Rocq proof. The unrestricted [conjecture](https://github.com/ProgramComputer/open-math-research/issues/343) remains open.

For a finite simple graph $G$, keep the edges in at least three triangles of $G$ to obtain a spanning subgraph $H$. If every nonempty subgraph of $H$ has a vertex of degree at most five, then $\tau(G)\le2\nu(G)$. Here $\nu$ counts a maximum edge-disjoint triangle packing and $\tau$ counts a minimum edge cover of the triangles.

There is no bound on the ordinary degeneracy or the number of triangles on an edge. The stronger [Theorem 1](heavy.md) describes what must survive in $H$ after deleting all vertices of original degree five from an edge-minimal failure without isolated vertices. The proof reduces arbitrarily long paths in vertex neighborhoods to a choice at their ends.

The [strict seven-degeneracy criterion](strict/README.md) gives $\tau\le2\nu-1$ for graphs with a triangle and no four-clique when the heavy edges form a seven-degenerate graph. It also constrains every triangle component left after an edge deletion in a first failure.

- [Proof and finite reduction](heavy.md)
- [Sources, scope and example](heavy-sources.md)
- [Independent agent-assisted review](heavy-review.md)

## Reproduce the finite checks

Use Python 3.10 or later with assertions enabled. No additional packages are needed. In this folder run

~~~sh
python3 -B heavy-check.py
python3 -B heavy-review.py
~~~

The [first checker](heavy-check.py) reproduces the [recorded output](heavy-check.log) with zero uncovered cases. The [second checker](heavy-review.py) generates the labeled cases independently. Expect `Total labeled, normalized 6280682 169366`. Both commands should finish with `PASS`. The reduction from graphs of arbitrary size to these local patterns is a written proof.
