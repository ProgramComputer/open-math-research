# Independent verification of finite ladder witnesses for caps 85–265

**Result.** All 181 supplied polynomials were reconstructed from the ordinary two-row ladder. All 12,403 coefficients and all 181 negative Laguerre values agreed exactly. The checked lengths range from 34 to 101. Thus each integer cap from 85 through 265 fails real-rootedness at the corresponding chosen length. This is a finite, agent-assisted computation. It does not address caps outside the certificate.

[Repository issue #450](https://github.com/ProgramComputer/open-math-research/issues/450) records the classification question. The packing model is the two-row ladder section of [Alexandersson's original issue #2646](https://github.com/PerAlexandersson/RealRooted/issues/2646).

## Reconstruction from the graph

A selected edge subset determines one packing by taking its connected components that have at least one edge. Each component is a piece, and isolated vertices are unused. Conversely, the union of the edge sets of the pieces of a packing recovers the original edge subset. There is no extra ordering factor or weight for isolated vertices. An edge subset is admissible exactly when every connected component has at most the cap number of edges.

The checker reads the graph one column at a time, starting with the two choices for the first rung. In each additional column it enumerates all eight subsets of the two new horizontal edges and the new rung. It records whether the two frontier vertices are connected and the exact number of selected edges in each of their components. Potentially isolated frontier vertices have edge count zero. A four-vertex local union-find updates connectivity and the number of selected edges after choosing each of the new edges, including an edge within a component. Every component that ceases to touch the frontier is closed. The transition multiplies by one factor of $t$ for each closed component with positive edge count. A transition is rejected if it produces a component larger than the cap. The final step closes the components still touching the frontier.

Two reductions only save computation. The prefix is shared among caps while the entire processed graph has at most the cap edges. After that point the state is allowed to discard positive sizes in favor of nonemptiness indicators when the total number of edges in the live components plus all still-unseen graph edges is at most the cap. No future component can exceed the cap in an instance that reaches such a state, since closed components never become live again. This reduced state preserves connectivity and nonemptiness, which determine exactly the later factors of $t$. The implementation uses five checked unsigned 64-bit limbs per coefficient. Every count is at most the number of edge subsets of its graph. The program restricts the permissible length to at most 107, whose graph has 319 edges, so every such coefficient fits in 320 bits.

The method neither marks a distinguished component nor subtracts counts containing one. It only uses the graph, the cap, and the candidate's length and rational evaluation point. The checker independently enumerates all edge subsets using graph flood fill for every length from one through six and every positive cap up to that graph's number of edges. All 51 control polynomials agreed. Every certificate row also has constant coefficient one and the independently computed Fibonacci leading coefficient for ladder perfect matchings.

## Exact Laguerre check

For a polynomial $P$ of degree $d$ and rational argument $a/b$ with $b>0$, the checker obtains $b^dP(a/b)$, $b^{d-1}P'(a/b)$, and $b^{d-2}P''(a/b)$ directly from the reconstructed coefficients. It checks the supplied signed integer, equal to

$$
b^{2d-2}\bigl(P'(a/b)^2-P(a/b)P''(a/b)\bigr).
$$

For a real-rooted polynomial and a nonroot $x$, the expression without the positive power of $b$ equals $P(x)^2$ times the sum of $(x-r)^{-2}$ over its roots $r$ with multiplicities. At a root it equals $P'(x)^2$. A negative value is therefore an exact obstruction to real-rootedness.

## Reproduction

Requires Python 3 and a C++20 compiler. The full replay from source on December 11, 2026 used Apple clang 21.0.0 and took 3.20 seconds including compilation. Its exact input SHA-256 was `dd93ead07ec04be132757aa1764b372be0100f1e009b060ab7c319888c0eeb51`.

```sh
cd review
python3 verify.py ../finite.json
```

```text
Reproduced 51 controls by direct edge-subset enumeration.
Reproduced 12403 coefficients and 181 negative Laguerre values for caps 85–265.
```
