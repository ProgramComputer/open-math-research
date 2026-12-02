# A path of four common neighbors forces an edge reduction

**Reviewed local reduction. Lean or Rocq verification is ⬜ None.** The general conjecture and the full degree-eleven case remain open in the sources searched.

Let $G$ be a finite simple graph with maximum degree at most eleven and with each edge in at most four triangles. If the common neighbors of an edge induce a four-vertex path, then $G$ has a nonempty Puleo edge reduction. The reduction can occur on a different edge when a known structural exclusion already applies.

The [proof](proof.md) uses the previously reviewed [diamond/clique](../diamond-neighborhood.md), [paw](../paw/README.md), and [four-cycle](../four-cycle/README.md) reductions to remove four-common-neighbor graphs with at least four induced edges. Under the remaining necessary conditions, the new calculation handles every path side by a singleton reduction or combines it with the other side using fourteen explicit [core templates](core-templates.json). It uses private triangle packings and endpoint matchings; contact triangles are unnecessary.

The exhaustive screen finds 460,610 admissible sides. Ordinary endpoint matchings reduce 421,144, and private triangle packings reduce another 9,793. The remaining 29,673 patterns have 43 maximal vectors on thirteen boundary coordinates. All 1,849 ordered pairs of maximal vectors have a nonpositive combined deficit, with worst minimum zero. [Results and representatives](results.json) · [Producer verification record](verification.json)

Reproduce from the repository root with Python 3.10 or later and a C++20 compiler:

```sh
python3 topics/tuza/path-four/verify.py
```

The self-contained [driver](verify.py) generates private graph classes directly from every labelled graph at orders zero through six, verifies all fourteen core certificates, builds the [side checker](side-screen.cpp) in a temporary directory, reruns the complete screen, and compares it with the committed result. It needs no nauty executable or third-party Python library. The recorded run took approximately four seconds.

An independent agent-assisted review checked the ambient reduction and replayed the complete side census with a matching-first optimizer. It retained all 256 boundary coordinates and tested 5,736,025 ordered pairs. [Independent review and replay](review/README.md)

The reduction framework is due to [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006); the bounded-degree computational approach is developed in [Kandasamy, §§2–5](https://arxiv.org/html/2610.15269v1).
