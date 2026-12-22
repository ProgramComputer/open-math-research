# Exact finite cap classification for ordinary two-row ladders

For a fixed positive integer cap $s$, the ordinary two-row ladder packing polynomials have simple negative zeros and strict consecutive interlacing at every positive width exactly when $s\le5$. Every cap $s\ge6$ admits a positive-width row with a nonreal zero.

The graph is $P_2\square P_n$ without wraparound. The polynomial counts unordered packings of pairwise vertex-disjoint connected edge sets of size one through $s$, with weight $t$ per piece. Distinct edge sets count separately, and unused vertices are allowed. Per Alexandersson's original ladder conjectures ask separately for caps two and three. The finite-cap classification extends them. [Original problem statement](https://github.com/PerAlexandersson/RealRooted/issues/2646#two-row-ladders) · [Classification question](https://github.com/ProgramComputer/open-math-research/issues/450)

**Formal verification · 🟩 Full Lean 4.36.0.** [Proof assembly](classification-lean/CapFinalClassification.lean) · [Verification record](verification.md) · [Blind review](https://github.com/ProgramComputer/open-math-research/blob/e809898961d9b6cc69e0f159899f0322c0a6fc92/topics/ladder-caps/review/classification-blind.md)

[![Archived Lean proof sources](https://zenodo.org/badge/doi/10.5281%2Fzenodo.25124472.svg)](https://doi.org/10.5281/zenodo.25124472)

[Classification manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [All 260 finite witnesses (Table 1)](paper.pdf#page=5)

Theorem 1 states the classification. Section 1 applies the five positive results. Sections 2 and 3 prove the finite obstructions. Sections 4 through 7 prove the uniform width bound. The formal argument uses a different estimate for the same window. See the [verification record](verification.md).

[Cap one](../ladder-one/proof.md), [cap two](../ladder-two/proof.md), [cap three](../ladder-three/proof.md), [cap four](../ladder-four/proof.md) and [cap five](../ladder-five/proof.md) supply the positive proofs. The witnesses for larger caps combine exact finite checks with the [uniform proof](proof.md).

| Cap | Reason a row has nonreal zeros |
|---|---|
| $6\le s\le84$ | [Previously verified finite counterexamples](../ladder-three/classification/README.md) |
| $85\le s\le265$ | [181 exact polynomial certificates](finite.json) with a negative Laguerre expression at a rational argument |
| $s\ge266$ | [Uniform proof](proof.md) giving a length $2s/5\le n\le s/2$ |

An uncapped ladder has only real zeros at every length. Thus fixed finite caps can fail even though the polynomial at each fixed length eventually stabilizes to a real-rooted polynomial as the cap grows. [Unrestricted theorem](../covered-ladder/README.md)

## How the two arguments work

For the finite range, one computation marks the unique component that is too large and subtracts its contribution from the unrestricted polynomial. An independent computation grows the graph one column at a time and discards a choice as soon as an actual connected component exceeds the cap. The two computations agreed on all 12,403 coefficients. [Finite review](review/finite.md)

For larger caps, mark one connected component and record its size in a second variable. Evaluating at $t=-1$ gives a signed count. Its weighted sum over a short interval of lengths exceeds the upper bound that all-real-rooted rows would satisfy. The independent reviewer checked the transition weights, pole estimates, real-rootedness bound, and rounding at the first cap. [Review of the estimates](review/estimates.md)

## Manuscript and certificate checks

Build the manuscript from this folder with Tectonic 0.17.0. The command produces an 11-page `paper.pdf`.

```sh
SOURCE_DATE_EPOCH=1797897600 tectonic paper.tex
```

Use Python 3.10 or newer with assertions enabled for these two checks. The first compares all 260 printed witnesses with the audit inputs. The second recomputes the negative Laguerre signs for caps six through 265 and checks the transfer identities.

```sh
python3 -B checks/verify_paper.py
python3 -B review/classification-audit.py .
```

## Further reproduction

Run from this topic folder with Python 3.10 or newer. The finite verifier compiles the included C++20 file. The independent symbolic review also needs SymPy 1.14.0.

```sh
python3 -B review/verify.py finite.json
python3 -B checks/verify_marked.py
python3 -B checks/effective_pole.py
python3 -B checks/effective_moments.py
python3 -B checks/agg_constants.py
python3 -B review/check_estimates.py
```

The generator reproduces the finite rows at the selected rational witnesses. The second command compares its output byte for byte with the staged certificates.

```sh
python3 -B checks/finite.py 138 85 265 /tmp/ladder-caps-85-265.json
cmp finite.json /tmp/ladder-caps-85-265.json
```

The exact parameter ranges above establish the negative direction for every integer $s\ge6$. The established all-length results for caps two through five and the uncapped limit are distinct theorems.

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-caps/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
