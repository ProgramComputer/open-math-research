# Endpoints of an edge in six four-cliques

**Partial theorem.** Suppose $G$ is an edge-minimal counterexample to Tuza’s inequality, its maximum degree is at most eleven, and each edge belongs to at most five triangles. Let $T$ be the edges in six four-cliques. Both endpoints of every edge of $T$ have degree eleven. Thus $2|T|$ is at most the number of vertices of degree eleven and $11|T|\le |E(G)|$.

For every subgraph $H$ of $G$, let $k_4(H)$ count its four-cliques. Then

$$
5k_4(H)+|E(H)\cap T|\le4|E(H)|,\qquad 10k_4(G)+3|T|\le8|E(G)|.
$$

The first bound keeps its weight on an original tight edge even when some of its cliques have been deleted. It gives a simultaneous assignment of five tokens from each four-clique to its edges, with capacity three on tight edges and four on the others. [Endpoint proof](proof.md) · [Density proof](density.md) · [Manuscript](paper.tex) · [Original conjecture](https://doi.org/10.1007/BF01787705) · [Earlier matching theorem](../README.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. [Verification record](verification.md)

Run the full finite proof from this folder with Python 3.10 or later, a C++20 compiler, and the standard patch utility.

```sh
python3 -B check.py
```

The option `--residual-only` rechecks the 1,086 archived pairs without regenerating the upstream catalogue.
