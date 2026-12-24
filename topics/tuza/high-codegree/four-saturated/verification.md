# Verification record for the four-edge lower bound

This is an exact finite check of a [partial theorem](proof.md). The proof starts from the previously reviewed [one-edge bound](../five-clique-saturated-edge/README.md), [four-clique incidence bound](../five-four-cliques/README.md), [triangle bound](../three-common-neighbors/README.md) and [intersection theorem](../six-minus-edge/README.md). It does not establish Tuza’s inequality for the whole class. **Lean or Rocq coverage is ⬜ None.**

## Replay

Use a C++20 compiler named `c++` or set `CXX`. Use Python 3.12 or 3.13 with NumPy for the first replay. The independent replay requires only Python 3.10 or later and the compiler. Run the commands in this topic folder. Temporary compiler output is removed automatically.

1. Create a disposable environment and install the version used in the search.

```sh
python3 -m venv /tmp/tuza-check
/tmp/tuza-check/bin/python -m pip install numpy==2.5.5
```

2. Recheck the previous page and zero-saturation cases.

```sh
python3 -B ../five-clique-pages/verify.py
python3 -B ../five-clique-saturated-edge/verify.py
```

3. Check the literal packings, purchases, link graphs and products.

```sh
/tmp/tuza-check/bin/python -B verify.py
```

The expected final line is `All simultaneous products covered.` The [driver](verify.py) takes 173 residual cases with 2,710 [templates](templates.json). It rebuilds the [domain](domain.cpp) using the previous [single-center witness checker](../five-clique-saturated-edge/single-center.hpp), computes [charges](prices.cpp), retains [maximal rows](maxima.cpp) and checks the products. It may visit the same incidence type under more than one choice of labels. NumPy stores integer arrays only. [Replay transcript](replay.txt)

4. Run the [separate reconstruction](review/README.md).

```sh
python3 -B review/run.py
```

The expected final line is `1711745872 maximal products covered in 2624007 blocks`. The reviewer generated all 161,310 labeled families and 1,774 orbits independently. The 35 local types yielded 20,685,442 structurally admissible labeled graphs and 2,177,497 retained graphs. The largest individual product has 1,699,641,504 choices. Prefix pruning and coordinatewise dominance have no effect on the required inequality.

## Search history and checks on 24 December 2026

ProgramComputer with Codex generated the templates. A first test prohibited every shared rim in the combined packings. It sufficed for all three layers. The search chose additional templates on an uncovered tuple until the charge test passed. The final proof needs only the chosen templates. A separate agent tried also imposing the prohibition in preliminary single-center discharges. With the same templates that stronger test failed for the first two-saturation pattern. There is no need for a prohibition when only one center contributes.

A size audit found that the search had read four relevant price tables before their producers finished. I reconstructed the full tables and rechecked all thirteen affected cases. Every original template list still worked. Neither final verifier reads search tables. The two complete replays start from source and the literal certificate. The independent replay used Python 3.10.18 and Apple Clang 21.0.0 on macOS. The producer used Python 3.13.5, NumPy 2.5.5 and Apple Clang 21.0.0. This is agent-assisted review. No priority claim is made. [Source search and issue history](https://github.com/ProgramComputer/open-math-research/issues/343)
