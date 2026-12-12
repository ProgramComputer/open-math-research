# Six four-cliques through an edge force a complete bipartite common neighborhood

**Partial theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s triangle packing–covering conjecture with maximum degree at most eleven and at most five triangles per edge. If an edge is in six four-cliques, its common neighbors induce $K_{2,3}$. In particular every edge of a five-clique lies in at most five four-cliques.

The previous classification allowed a second common graph, the house. We exclude it by checking the two endpoint neighborhoods and, where necessary, revealing the entire neighborhood of a common vertex. The last two pairs admit a matching argument on six known neighbors and up to three new ones. The existence of a counterexample with $K_{2,3}$ as a common graph remains open. [Proof](proof.md) · [Manuscript](paper.tex) · [Original conjecture and literature](sources.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. The finite certificates use Python and C++ with integer arithmetic. [Verification record](verification.md)

## Reproduction

From this folder, run the full enumeration with Python 3.10 or newer, a C++20 compiler and the standard `patch` utility.

```sh
python3 -B check.py
```

To replay the certificates for the 1,587 residual pairs starting from their archived descriptions, run `python3 -B check.py --pivot-only`. The independent review is recorded alongside the [verification commands](verification.md).
