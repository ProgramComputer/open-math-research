# Nonreal zeros for every finite ladder cap at least six

For each integer $s\ge6$ there is a length $n$ at which the two-row ladder packing polynomial $P_{s,n}$ has a nonreal zero. A packing consists of vertex-disjoint connected sets of one to $s$ edges, with one factor of $t$ per piece. The statement answers the open follow-up asking whether any finite cap above 84 works at every length. Alexandersson originally asked about caps two and three. [Original questions](https://github.com/PerAlexandersson/RealRooted/issues/2646) · [Repository question and prior work](https://github.com/ProgramComputer/open-math-research/issues/450)

**Research result · 🟨 Partial Lean.** Agent-assisted mathematical reviewers checked the finite and unbounded cap ranges. Lean checks the [marked transfer correspondence with the graph](graph/README.md), and the [finite certificate package](finite-lean/README.md) stages the exact graph witnesses for caps six through 265. The [unbounded cap proof](large-lean/README.md) passes on the native research pin. The stable full-range build, theorem comparison and independent kernel replay are pending. The cap-six counterexample has a separate [Lean proof](../ladder-six/README.md).

| Cap | Reason a row has nonreal zeros |
|---|---|
| $6\le s\le84$ | [Previously verified finite counterexamples](../ladder-three/classification/README.md) |
| $85\le s\le265$ | [181 exact polynomial certificates](finite.json) with a negative Laguerre expression at a rational argument |
| $s\ge266$ | [Uniform proof](proof.md) giving a length $2s/5\le n\le s/2$ |

An uncapped ladder has only real zeros at every length. Thus fixed finite caps can fail even though the polynomial at each fixed length eventually stabilizes to a real-rooted polynomial as the cap grows. [Unrestricted theorem](../covered-ladder/README.md)

## How the two arguments work

For the finite range, one computation marks the unique component that is too large and subtracts its contribution from the unrestricted polynomial. An independent computation grows the graph one column at a time and discards a choice as soon as an actual connected component exceeds the cap. The two computations agreed on all 12,403 coefficients. [Finite review](review/finite.md)

For larger caps, mark one connected component and record its size in a second variable. Evaluating at $t=-1$ gives a signed count. Its weighted sum over a short interval of lengths exceeds the upper bound that all-real-rooted rows would satisfy. The independent reviewer checked the transition weights, pole estimates, real-rootedness bound, and rounding at the first cap. [Review of the estimates](review/estimates.md)

## Reproduction

Run from this topic folder with Python 3.10 or newer. The finite verifier compiles the included C++20 file. The independent symbolic review also needs SymPy.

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
