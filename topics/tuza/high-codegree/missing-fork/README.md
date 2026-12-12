# Two possible six-edge common neighborhoods in Tuza’s problem

**Partial theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s triangle packing–covering conjecture among graphs of maximum degree at most eleven and book number at most five. The five common neighbors of an edge that lies in five triangles span at most six edges. If they span six, their graph is either the house or $K_{2,3}$. The house is the complement of a path on five vertices.

The new step excludes an induced seven-clique with the four edges of a fork removed. Two-center packing and cover templates leave 23 neighborhood pairs after symmetry and structural exclusions. A third center with nine known neighbors handles each pair. This excludes the whole missing-fork configuration, including the [earlier obstruction to using two fixed centers](../fixed-center-obstruction/README.md). The degree-eleven, book-five case and Tuza’s general conjecture remain open. [Proof](proof.md) · [Manuscript](paper.tex) · [Original problem and sources](sources.md) · [Issue #343](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. The proof uses exact finite certificates and a graph-theoretic extension to the ambient graph. [Verification record](verification.md)

## Reproduction

Run from this folder with Python 3.10 or newer, a C++20 compiler and the standard `patch` tool.

~~~sh
python3 -B replay.py
~~~

For a shorter check of the 23 residual neighborhood pairs, run the following. It uses only the Python standard library.

~~~sh
python3 -B residual.py
~~~
