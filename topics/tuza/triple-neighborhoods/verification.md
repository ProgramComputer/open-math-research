# Verification record

**Formal verification.** ⬜ None. The all-orders theorem combines six literal graph certificates with a counting proof. A separate agent reconstructed the forced graphs, the marked-edge covers and the ambient transfer, and checked the constants $3$ and $11$ in the two boundary inequalities. The review was non-blind. It also covers the clique-complex collapse, including full tetrahedra and subgraphs that omit some ambient edges. [Independent report](review/README.md) · [Mathematical proof](proof.md)

The primary and independent checks ran with Python 3.13.5 on 12 December 2026. The square certificates pack 8, 7 and 9 triangles at selection costs 16, 14 and 18. One remaining equality pattern exceeds the book bound. The path certificates pack 9, 8 and 7 at costs 18, 16 and 14. All positive marks on spent unselected edges have five distinct covered forced triangles. Reversing the path and allowing the endpoint edge handles both orientations and the five-cycle. For the path with all four rim edges doubled, 172 of 256 labelled page assignments accept a certificate and 84 already violate the book bound. The independent checker obtained exactly the same counts with the endpoint edge present. The alternative direct pentagon certificates also passed.

From this folder, replay the three primary families and the independent reconstruction with the Python standard library.

```sh
python3 -B three-rim-pages/verify.py
python3 -B five-vertex-path/verify.py
python3 -B five-rim-pages/verify.py
python3 -B review/verify.py three-rim-pages/certificates.json five-vertex-path/certificates.json --pentagon five-rim-pages/certificates.json
```

The independent reviewer stress-tested the counting and collapse deductions on every labelled graph on seven vertices satisfying the local conditions used by the checker, including 11,944,824 nonempty eligible triangle families. The exact certificate and counting arguments prove the theorem at all orders. [Machine-readable certificate counts](review/recorded-run.json) · [Finite test output](review/small-graph-counts.txt)

```sh
c++ -std=c++20 -O3 review/small_graphs.cpp -o /tmp/tuza-triple-small-graphs
/tmp/tuza-triple-small-graphs
```

An initial degree-eleven argument obtained a square link by a divisibility argument on closed components. The path and pentagonal reductions removed the degree hypothesis. A first count gave $13b\geq6t$; charging four-face boundary vertices using the path reductions improved it to $11b\geq6t$. Marking only saturated edges has a concrete limitation on a five-vertex path with one missing second page. The primary path verifier enumerated all 1,111,518 nonempty packings of the specified 11-vertex graph. Its independent positive certificates and the all-orders theorem do not depend on the negative search. [Method obstruction](five-vertex-path/README.md)
