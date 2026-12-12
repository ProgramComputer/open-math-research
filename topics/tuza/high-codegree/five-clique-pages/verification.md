# Verification of the contact criterion and its range

The graph theorem and the matching equivalence are proved in the [argument](proof.md). The [independent agent-assisted review](independent/README.md) considered arbitrary purchases, the cases with zero or one clique triangle and triangles with exterior third vertices. Formal verification is ⬜ None.

For the finite computation, contact sets have size two or three. A given pair is contained in at most two exterior contact sets because the clique edge already has three interior triangles. Each triple occurs at most once because the clique triangle already has two common neighbors in the clique. The cap of three common neighbors was proved previously. At most seven contact sets contain any given clique vertex, since it already has four neighbors in the clique. We impose these necessary conditions and identify patterns under every permutation of the five vertices. Exterior adjacencies and private neighbors at only one clique vertex play no role in the matching criterion. Some enumerated patterns could be impossible in a minimal counterexample for additional reasons. [Triangle bound](../three-common-neighbors/README.md) · [Five-clique intersections](../six-minus-edge/README.md)

| Contact patterns | Satisfy the criterion | Fail the criterion | Total |
| --- | ---: | ---: | ---: |
| Labeled clique | 374,142 | 168,960 | 543,102 |
| Up to clique relabeling | 3,901 | 1,824 | 5,725 |

The producer enumerates the sets of triple contacts first and counts pair-contact vectors modulo their stabilizers. The independent checker uses a ternary encoding, relabels contact patterns directly, and computes the permitted assignments with a separate dynamic program. It compares every orbit size and decision and tests every positive packing and its purchases. The direct packing and cover solver also tests every one of the 1,024 labeled choices of which pairs have a private page. All 998 positive cases agree with the bare-edge characterization. [Per-orbit decisions and witnesses](classes.jsonl.gz) · [Counts by number of triple contacts](summary.json) · [Independent comparison](independent/census.txt)

From this directory run the following command with Python 3.10 or later and a C++17 compiler. Temporary output is written outside the source tree. The compressed JSON Lines file uses a ten-bit triple mask, ten pair multiplicities, the labeled orbit size and the optional packing witness in that order. Both lists of subsets follow lexicographic order on vertices zero through four.

```sh
python3 -B verify.py
```

The shared-vertex obstruction has a separate nine-vertex link and a 27-vertex ambient completion. Two checks agreeing on all 4,952 nonempty local packings show that moving beyond the common center may be necessary. The completion has a packing of 26 triangles and a transversal of 48 edges. [Construction and price formula](shared-vertex/README.md) · [Independent spoke-subset calculation](shared-vertex/independent.py)

The underlying conjecture is Tuza’s universal triangle packing–covering inequality. The six-clique incidence argument had already used clique and page packings as a sufficient construction. The equivalence above identifies the boundary of that construction for a five-clique with contact sets of size at most three. The existing target and prior work are documented in the tracking issue and earlier source review. [Original conjecture](https://doi.org/10.1007/BF01787705) · [Earlier six-clique incidence method](../six-clique-incidence/README.md) · [Literature and access limits](../six-minus-edge/literature.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)
