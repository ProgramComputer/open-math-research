# Verification record

**Claim checked.** In an edge-minimal counterexample to Tuza’s inequality of maximum degree at most eleven and book number at most five, the four common neighbors of any triangle are independent. The predecessor reduces the problem to one edge. The new certificate rules out that case. **Lean or Rocq coverage is ⬜ None.**

## Reproduction

Run from this directory with Python 3.10 or later and a C++20 compiler. The first two commands compile their own checker in a temporary directory. The third uses only the Python standard library.

~~~sh
python3 -B check.py
python3 -B review/verify.py
python3 -B transfer-review/check.py --decisions decisions.json
~~~

| Check | Verified outcome |
| --- | --- |
| Producer | 1,156,247 padded links. Four-clique exclusions remove 23,764 and single-center reductions remove 776,287. The remaining 356,196 project to 95,468 price vectors on the 43 coordinates used. All 65 nodes and 36 leaves pass. |
| Independent finite replay, agent-assisted | Regenerated the census and all 227,638 distinct full 261-coordinate vectors. During review these agreed as a set with the producer’s full vectors. The standalone replay reconstructs and checks all 35 rules, 83 groups and every product decision to depth six. |
| Independent transfer review, agent-assisted | Checked the ambient reduction, the 7,047 candidate core choices and five resource coordinates in the research calculation. Independently recomputed 2,520 selected prices. The archived literals realize the maximum-coordinate choices at all 28 packing leaves with 1,185 affected triangles across the examples. The remaining eight leaves use the shared-edge resource bound. |

The two independent reviews cover different obligations. The explicit examples illustrate the transfer. Universal coverage comes from checking the full product of the regenerated wing classes. [Independent finite review](review/README.md) · [Independent transfer review](transfer-review/README.md)

## Research history and scope

An initial rule covering all centered triangles failed on the triple of wing codes $(382511701,507300435,201233456)$. Allowing an extra packed triangle on two or three private vertices recovered this triple. Full centered coverage with the extra option still failed on $(771539745,771541298,519883361)$. Together with selective coverage the extended rule gives the universal certificate. On the remaining core whose four tips already form an independent set, the same certificate search has uncovered cases. The stronger assertion that every triangle has at most three common neighbors remains open here.

The [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343) and [eligibility note](../../eligibility.md) give earlier source checks for Tuza’s original question. On 2026-12-12 searches included “Tuza triangle packing cover triangle four common neighbors independent maximum degree eleven book number five”, GitHub code search for “four common neighbors” with “Tuza”, and the corresponding indexed X search. They located the existing bounded-degree work and general packing–covering estimates. No external proof of this particular configuration exclusion was identified. GitHub code indexes and web indexing of X are incomplete. [Original conjecture](https://doi.org/10.1007/BF01787705) · [General bound reported by Vuong](https://arxiv.org/abs/2612.12882) · [Preceding four-clique reduction](../five-four-cliques/verification.md)
