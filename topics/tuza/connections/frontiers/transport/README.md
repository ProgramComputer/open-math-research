# Shared payments for exceptional owners with a common page tip

Partial results for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). Partial results by ProgramComputer with OpenAI Codex, 24 December 2026. [Independent agent-assisted review](review/README.md) passed. Formal verification ⬜ None.

[Seven-owner switching](../../labels/seven-switch/README.md) gives a three-edge residual cover after at most two changes when up to three prescriptions already pay for all pairs.

1. [Pair exchanges and integral prescriptions](proof.md) give a single marked purchase at each type 3 owner meeting every two-owner interaction between these owners. Even arbitrarily many requests at a unit can be paid while saving at least half their number.
2. [Localization and random cuts](triples.md) show that every remaining three-owner demand has at least two marked positions, and give two complementary bounds.
3. [Binary transport and realizations](coupling.md) give a joint-cost criterion. Every triangle-free graph can occur as the exact residual two-mark constraint graph. Thus a cycle obstruction to assembling pairwise plans arises for actual maximum packings. This is a limit on the prescription rule, not a counterexample to Tuza.
4. [Dependencies and searches](sources.md) record the assumptions, comparisons and date.

The open step is to select the first purchases jointly with the remaining demands. A fair coupling on the leftover marks for an arbitrary first prescription can fail. The general case also includes owners with no pages or with pages on a single edge.

## Finite checks

Use Python 3.10 or later with assertions enabled. No additional package is required. From this directory run

```sh
python3 -B verify.py | diff -u verify.log -
```

Expect no differences. The log ends with `PASS`. The checker verifies all 1,024 families of pairs and triples on four marks for the cut formula and repair bound. It enumerates the small unit purchases and computes the maximum packing number of six individual graphs by including or excluding a triangle. In the first two, the supplied packing is maximum. The second has two pair demands with the same connector at different edges of one owner. In the other four the starting packing can be improved, including the two collision patterns and a putative one-mark triple. On the larger two-center and cycle families it reconstructs the units, types and interactions for the specified packing. Maximum cardinality there follows from the written count. It tests residual costs on cycles from order four through thirteen. These examples do not exhaust all possible extensions and no general lemma relies on their enumeration.
