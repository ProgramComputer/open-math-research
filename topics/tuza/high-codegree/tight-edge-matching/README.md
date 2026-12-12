# Edges in six four-cliques form a matching in Tuza’s problem

**Partial theorem.** Suppose $G$ is an edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and at most five triangles through each edge. The edges in six four-cliques form a matching. Both endpoints of every such edge have degree eleven. At most one eleventh of the edges of $G$ can lie in six four-cliques. Every subgraph satisfies a four-clique density inequality. [Endpoint-degree proof and density bound](endpoint-degrees/README.md)

In the common neighborhood of any three vertices, each component of triangles joined along shared edges consists of a single triangle or two triangles sharing an edge. The proof compares two different root edges at the same complete vertex neighborhood and checks the four compatible gluings left by that comparison. [Matching proof](proof.md) · [Manuscript](paper.tex) · [Sources and scope](sources.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343) · [Original problem](https://doi.org/10.1007/BF01787705)

**Formal verification.** ⬜ None. [Verification record](verification.md)

## Reproduction

From this folder, rebuild the entire finite proof with Python 3.10 or newer, a C++20 compiler and the standard patch utility.

```sh
python3 -B check.py
```

To start from the 712 archived pairs, run `python3 -B check.py --residual-only`.
