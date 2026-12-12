# Verification of the page-incidence inequality

**Formal verification.** ⬜ None. The graph argument uses an independently checked finite integer inequality. The [independent report](review/README.md) records an agent-assisted review of the signature correspondence, geometric exclusions, cut and flow argument, and both density consequences.

Run from this folder with Python 3.10 or later, a C++20 compiler, the standard patch utility and nauty’s graph generator. On systems that install the generator as `geng`, substitute that command name.

```sh
python3 -B check.py --save-catalogue /tmp/tuza-tight-page-catalogue.json
python3 -B review/check.py --survivors /tmp/tuza-tight-page-catalogue.json \
  --exclusions ../four-clique-diamonds/certificates/tight-exclusions.json \
  --weights review/exact.json saturated-fifteen.json saturated-twenty-four.json \
  --minimum 36 1 4 --signatures review/signatures.json
python3 -B unmatched/verify.py --geng nauty-geng
python3 -B unmatched/review/replay.py nauty-geng
python3 -B unmatched/check-five-example.py
```

The first command regenerates the predecessor’s catalogue from 15,031,123,968 ordered configurations. It retains 98,317 matched degree-eleven pairs and considers every possible matching of incoming edges at their two ends. Its integer table on a link records the maximum weight for each subset of shared vertices used. The second command independently reconstructs endpoint graphs and maximizes weight by matching on the union of their vertices. Both runs give minimum surplus 36 at 122 pairs for the routing potential. The saturated potentials give minima one at 35 pairs and four at 69 pairs. The two unmatched-link checkers find 107 overweight marked links at order ten and 603 at order eleven. They verify the reductions for all five exterior identifications that remain. The [full independent replay](review/full-run.txt) begins with catalogue regeneration and also checks all four local exclusions.

The 92 weights were found by linear programming, then recovered as exact multiples of $1/36$ and scaled to integers. Neither verifier uses a numerical optimizer. Weighting only by the number of common neighbors of the rooted edge inside the observing link did not give a positive uniform surplus.

**Prior work.** The [eligibility review](../../eligibility.md) and [Tuza tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343) cover the original triangle packing–covering statement and degree-bounded results. On December 12, 2026, searches for Tuza, tight edges, unmatched vertices, book number and four-clique incidences returned no earlier statement of this cut inequality. The GitHub issue search used the three terms “Tuza”, “tight edges” and “unmatched”. Searches restricted to indexed X posts did not return a relevant proof. Both searches have coverage limits. The degree-eleven, book-five class remains an open target. [Tuza (1990)](https://doi.org/10.1007/BF01787705) · [Puleo on reducible configurations](https://doi.org/10.1016/j.ejc.2015.03.006)
