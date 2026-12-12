# Choosing a diamond in every four-clique

**Partial theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s triangle packing–covering conjecture with maximum degree at most eleven and at most five triangles per edge. In each four-clique one can choose a spanning diamond by omitting one of its six edges. Each edge of $G$ belongs to at most four chosen diamonds, and every edge in six four-cliques belongs to at most three.

The choices are simultaneous. Equivalently, there are five injections from the four-cliques to their constituent edges, with five distinct representatives for each clique. An edge occurs in at most four of the injections, or three if it lies in six four-cliques. The earlier density argument allowed different tokens of one clique to occupy the same edge. [Proof](proof.md) · [Manuscript](paper.tex) · [Endpoint-degree and density theorem](../tight-edge-matching/endpoint-degrees/README.md) · [Tuza’s original conjecture](https://doi.org/10.1007/BF01787705) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. [Verification record](verification.md)

From this folder, run the local link census and the finite packing–cover reductions. The census needs the nauty graph generator. On systems using the command name `nauty-geng`, supply it as shown.

```sh
python3 -B census.py --geng nauty-geng --cxx c++
python3 -B check.py
```

The second command uses Python 3.10 or later, a C++20 compiler and the standard patch utility. Its `--local-only` option uses the archived tight sites.
