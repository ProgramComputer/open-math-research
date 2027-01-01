# Verification of the cubic Newton counterexample

**🟩 Full · Lean 4.37.1** checks the strict violation of the proposed multivariate (49). The [final theorem](lean/Resolution.lean) is `CubicStep.resolution : CubicStep.Claim`. An independent agent wrote [the specification](lean/NewtonClaim.lean) from the primary sources without inspecting a proposed solution. See the [source comparison](comparison.md) for the quantifiers and the Euclidean norm convention.

The target is existential. It asks for a twice differentiable function on the plane, its gradient and globally $1$-Lipschitz Hessian, and points giving a strict violation at a unique global model minimizer. One such example refutes the original universal claim. The proof supplies the polynomial and the points in [Theorem 1](paper.pdf#page=1). The precise coefficients and endpoint values are part of the witness calculation. The target does not assume them or ask for a sharp replacement constant.

## From the definitions to the violation

1. [Polynomial](lean/Polynomial.lean) defines the objective and candidate derivatives. A matrix identity holds for every displacement and test vector. It bounds the Hessian increment in operator norm. Two exact Taylor identities give the first-order remainders.
2. [Derivatives](lean/Derivatives.lean) proves the two squared Euclidean Fréchet remainder estimates. For the linear term it uses $\lVert Hh\rVert^2\le(\lVert H_1\rVert^2+\lVert H_2\rVert^2)\lVert h\rVert^2$, where $H_1$ and $H_2$ are the rows of the Hessian. The tolerances work at every point. No smoothness assumption on the witness is imported.
3. [Resolution](lean/Resolution.lean) factors the difference of model values for every candidate point, proves uniqueness and compares fourth powers using real square roots. The proof uses no precomputed certificate.

The independent [rational calculation](check.py) differentiates the expanded polynomial and tests identities on grids large enough to determine every coefficient.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/cubic-newton.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/cubic-newton"
USE_MATHLIB_CACHE=1 bash topics/cubic-newton/lean/verify.sh "$out"
cmp topics/cubic-newton/statement.txt "$out/statement.log"
cmp topics/cubic-newton/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS CubicStep.resolution : CubicStep.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 1 January 2027 UTC the latest stable release was Lean 4.37.1. The first [draft build](https://github.com/ProgramComputer/open-math-research/actions/runs/53156800921) failed in two rewrites. Simplification unfolded the endpoint before the unit-radius identity could apply. Rewriting the natural number four also affected a numeral instance. Separating the simplifications and specifying the exponent as $2\cdot 2$ fixed these proof-script errors without changing the specification or the mathematical argument.

The [clean Ubuntu build](https://github.com/ProgramComputer/open-math-research/actions/runs/53156887467) at [485bc4db](https://github.com/ProgramComputer/open-math-research/commit/485bc4db108c0df6dc6b7d6e599515f041fee373) compiled all four modules. The [independent statement export](statement.txt) matched the first 47,109,947 bytes of the proof export exactly. The [audit](export.json) verified the theorem type and found all 12,171 declarations reachable. The axiom closure agreed with the Lean report.

~~~text
'CubicStep.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The Lean kernel accepted the export. Nanoda checked 12,171 declarations with no errors. Lean4Lean accepted the same export and reported 11,207 declarations under its counting convention. The [independent audit](ci-review.md) describes the checks and their limits.

## Review and manuscript

A [fresh blind reviewer](blind-review.md) compared the anonymous paper to the original statement and independently reconstructed the example before reading the Lean sources. The reviewer also wrote the rational checker. All reviews were agent-assisted. The theorem name at the right margin of the first anonymous PDF was clipped. The revised formal section fits the line and distinguishes the existential statement from its specific witnesses. The Nesterov–Polyak DOI links directly to the publisher's HTTPS page to avoid a redirect through HTTP.

The coordinator repeated the calculation and inspected all three rendered pages, including the revised paragraph. The [manuscript checks](README.md#reproduce-the-checks) compare a clean build with the published PDF byte for byte. The repository fixes `SOURCE_DATE_EPOCH=1797897600` for reproducible PDF metadata. The date on the title page is the manuscript date.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/53157505472) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/53157771088) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit a0f86908](https://github.com/ProgramComputer/open-math-research/commit/a0f86908a06d1743ab0eed9f7bf3e8f0438a6e5e).

[Zenodo DOI 10.5281/zenodo.25870167](https://doi.org/10.5281/zenodo.25870167) archives the 4 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `5a88c66ef92701c0de86c73ab66265dbd8d59f22325531afaf31262e202e89c7`. Use the pinned tools and commands above at that commit to rebuild the proof.

An independent agent-assisted check retrieved the public archive separately and compared the four modules with the repository import closure of `Resolution.lean`. They total 7,875 bytes of Lean source. The coordinator checked the four commit-specific GitHub links in the metadata and confirmed in a browser that the DOI opens Zenodo version 1.0, credited to ProgramComputer.
