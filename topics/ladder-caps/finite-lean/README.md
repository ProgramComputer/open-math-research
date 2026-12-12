# Original-graph witnesses for caps 6 through 265

The generated module `FiniteGraphRange.lean` assembles the following statement.

```lean
LadderMark.Finite.finite_graph_witness_range
    (s : ℕ) (hlo : 6 ≤ s) (hhi : s ≤ 265) :
    ∃ n : ℕ, 0 < n ∧ ¬ (Six.poly s n).Splits
```

Here `Six.poly` sums over the admissible packings of the original ladder graph. The endpoint uses column 89 for cap 6, column 8 for cap 7, and column 7 for cap 8. The other 257 witnesses come from [the small-cap data](small-marked.json) and [the remaining finite-range data](../finite.json). Each uses [the marked-transfer graph identity](../graph/GapBridge.lean) where $3(n-1)+1<2(s+1)$, so an edge subset can have at most one component larger than the cap.

The generated terms contain integer checkpoints for the value and first two derivatives at certified rational evaluation points, with the denominators cleared. For each marked row, the transfer tracks the difference between $3(n-1)+1$ and the size of the marked component. Only differences at most $3(n-1)-s$ can correspond to an oversized component. [Deficiency.lean](Deficiency.lean) proves the truncation formula and [DeficiencyJets.lean](DeficiencyJets.lean) connects the evaluated recurrence to the polynomial and Laguerre inequality. Lean checks each checkpoint from its predecessor and checks the strict sign using `decide +kernel`. The Python generation and compact literal elaboration supply candidate data to those proof obligations. [The literal decoder](JetLiterals.lean) uses even fields for `Int.ofNat` and odd fields for `Int.negSucc`. Each block stores at most twelve triples using fixed-width fields. The kernel reduces the decoder when checking each recurrence equality and strict inequality. [Independent decoder review](../review/compact-jets/README.md)

From the repository root, with Elan installed, run the following.

```sh
finite=topics/ladder-caps/finite-lean
staging="$PWD/.ladder-caps"
bash "$finite/prepare.sh" "$PWD" "$staging"
bash "$finite/cache.sh" "$staging" "$PWD/shared/lean/publication/lake-manifest.json"
bash "$finite/build.sh" "$staging"
```

Preparation stages the [repository's publication pins](../../../shared/lean/publication/README.md) and the graph prerequisites. The [hosted workflow](../../../.github/workflows/ladder-finite-caps.yml) builds the graph and shared arithmetic once, checks the 16 groups in parallel, and assembles the endpoint from their Lean objects. The group names identify the evaluation point by its absolute numerator and positive denominator. Each original-graph witness and the range theorem print their Lean axiom dependencies.
