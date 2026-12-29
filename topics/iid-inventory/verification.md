# Verification of disconnected ordering regions

## Formal scope

[Gallego and Scheller-Wolf, §2, p. 605](https://doi.org/10.1016/S0377-2217(99)00314-8) specify independent demands with a common law, immediate replenishment, full backlogging and a fixed capacity on each order. Their §6, p. 613, asks for more than one ordering interval and discusses monotonicity of a capacity-step difference. [Definition 6 of Rossi, Chen and Tarim](https://www.pure.ed.ac.uk/ws/files/376590298/RossiEtal2023EJOROnTheStochasticInventoryProblem.pdf#page=5) gives the related downward-closure condition. This example addresses all three points.

The separately specified [statement](lean/OrderClaim.lean) uses a binary policy tree. A quantity is chosen before the next demand and depends only on the path so far. Every node has a real action in $[0,3]$. A deterministic rule depending on the entire history induces such a tree from each initial stock. Conversely, every tree is feasible if its quantities are in range. The probabilities are $24/25$ and $1/25$ at every node. The stage costs and zero terminal value are direct definitions.

- [Attain](lean/Attain.lean) proves a Lipschitz bound for fixed trees and a minimum principle on a compact interval. [Plans](lean/Plans.lean) constructs a minimum for all real starting stocks by first minimizing the continuous objective without the setup fee. Compare its minimizer with inaction after restoring the fee.
- [Grid](lean/Grid.lean), [Mix](lean/Mix.lean) and [Lower](lean/Lower.lean) implement the integer recursion and prove lower bounds for real orders. The key step couples the two rounded inventories so that each integer order stays feasible. The formal argument uses weights on adjacent integer levels. It does not assume that a real optimum has integer actions.
- [Endpoints](lean/Endpoints.lean) and [Witnesses](lean/Witnesses.lean) check the six post-order values and give feasible plans. [Decision](lean/Decision.lean) proves the exact first orders at the three centers and the order or wait decision for every optimal plan throughout the open intervals of radius $1/2550$.
- [Resolution](lean/Resolution.lean) verifies the two full-order cost differences and proves `Inventory.resolution : Inventory.Claim`. At post-order level $y$, the value $G_3(y)$ is $y$ plus the minimum total cost at stock $y$ with no first order. This removes both initial charges before adding the unit cost times the whole level, as in the source. The code checks attainment and lower bounds at all four levels used.

The general rounding lemma, stability with respect to demand and the proof for horizons one and two are outside the formal claim. The [blind report](blind-review.md) covers their mathematical review and independent calculation.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/iid-inventory.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/iid-inventory"
USE_MATHLIB_CACHE=1 bash topics/iid-inventory/lean/verify.sh "$out"
cmp topics/iid-inventory/statement.txt "$out/statement.log"
cmp topics/iid-inventory/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Inventory.resolution : Inventory.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52485087837) at [5cd997dc](https://github.com/ProgramComputer/open-math-research/commit/5cd997dcfc1b3cac7a3485874c7a1e3016bc6111) built all 10 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 29,833,603 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,808 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Inventory.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,808 declarations with no errors. Lean4Lean accepted the same export and reported 8,021 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52485567653) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52485854291) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 23a13931](https://github.com/ProgramComputer/open-math-research/commit/23a13931e156ba5fc113adff07c87962379a678b).

[Zenodo DOI 10.5281/zenodo.25747221](https://doi.org/10.5281/zenodo.25747221) archives the 10 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `f4b8e9e02ac265cf5bf68c0581b0cca95cad15adfc9e49c08efad5d985c5b20f`. Use the pinned tools and commands above at that commit to rebuild the proof.
