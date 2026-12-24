# Changing two paths in the residual triangle packing

**Reviewed partial results, 24 December 2026.** Fix any maximum packing of $k$ edge-disjoint triangles. A unit is a four-clique with one packed triangle and three unused edges or a five-clique with two packed triangles and four unused edges. Let $r$ count packed triangles outside all units. We call these triangles exceptional, using a different definition from the tip counts in the [working paper shared by Ruilin Shi](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7775-L7861).

* [Clique and counting lemmas](units.md) show that deleting the exceptional triangles’ edges leaves only triangles inside units. A minimal counterexample to [Tuza’s conjecture](https://link.springer.com/article/10.1007/BF01787705#Abs1) must have $k\le 5r-4+\lfloor9r^2/4\rfloor$ for every maximum packing.
* [Changing the tips](path.md) allows a packing to avoid two compatible paths at once even when the units overlap. Prescribing the exact paths can fail.
* [At most two exceptional owners](two.md) suffice for the factor-two bound. The [interaction results](interactions/README.md) extend the bound to four exceptional owners, arbitrary forests and a criterion allowing one cycle in each component of unpaid demands. A first failure requires at least five exceptional owners in every maximum packing.
* [A graphic matroid argument](tree.md) turns the deficit of one into a spanning tree between the packing and any minimum cover. It gives an ordering with simultaneous witnesses at each step. Witnesses at different steps can still conflict.

**Formal verification — ⬜ None.** The [first review](units-review.md) and [two-owner review](two-review.md) are independent and agent-assisted. ProgramComputer used OpenAI Codex for these results, the computations and reviews. No priority claim. See [prior work](checks.md), [the research map](../README.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

The remaining problem is to coordinate payments across arbitrary interactions. A component with more demands between pairs than owners does not admit an orientation with at most one edge directed out of each owner. Several demands can sometimes be covered by the same payment.

## Reproduce the finite checks

Use Python 3.10 or later and a C++17 compiler with assertions enabled. In this directory run

~~~sh
python3 -B check.py
c++ -O3 -std=c++17 seven.cpp -o /tmp/tuza-unit-check
/tmp/tuza-unit-check
~~~

Expect 58,769 maximum packings in the six-vertex test and 5,280,001 in the independent seven-vertex test. Among the 525,735 seven-vertex instances admitting two paths, a prescribed choice failed in 1,260. Every instance admitted some choice that worked. Neither test is required for the proofs.
