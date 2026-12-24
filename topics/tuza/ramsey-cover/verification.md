# Verification of the finite Ramsey estimate

The checked result is Theorem 1 of the [paper](paper.pdf#page=2). The statement quantifies over all finite families of edge copies with arbitrary endpoint maps, including parallel copies. Endpoints of each copy are distinct. Only vertices incident with a copy matter. A triangle is a triple joining three pairs in cyclic order. A loopless graph forces the three vertices and the three copies in such a triple to be distinct.

## Comparison with the intended claim

[RamseyCover.Claim](lean/Specification.lean) spells out the endpoints, triangles, cover condition, integer weight inequalities and conclusion independently of the development modules. [RamseyCover.verified](lean/Comparison.lean) applies the proved theorem with the endpoint data and reassembles all components of the conclusion. This is a separate specification written during the same project. A fresh reader checks its mathematical scope in the [blind report](review.md).

* [Threshold](lean/Threshold.lean) defines the graph and weight predicates. [Cut](lean/Cut.lean) proves the cut bound by pairing subsets that differ at one endpoint.
* [Account](lean/Account.lean) sums edge contributions and selects a threshold. [Budgets](lean/Budgets.lean) proves the two inequalities that feed that calculation.
* [Conflict](lean/Conflict.lean) proves that a triangle of conflicts would force a triangle across the cut or one on light edges.
* [Fractional](lean/Fractional.lean) verifies the restoration of any independent set after the heavy copies are excluded. [Transfer](lean/Transfer.lean) removes the restriction on the denominator.

The formal claim ends with the finite witness and inequality for every independent set. It uses neither a theorem about linear programming nor a lower bound on Ramsey numbers. The fractional packing corollary, sharp order, integer-cost interpretation and comparison with integral packing are written results outside that claim.

## Clean build and kernel replay

Use Linux with Bash, Python 3, Git, a C toolchain, `sha256sum`, network access and the official [Lean 4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) on PATH. The [shared environment](../../../shared/lean/release-4.37.1/environment.sh) selects [mathlib revision 58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and the revisions in its [manifest](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json). Set `MATHLIB_SRC` to an existing clean checkout of this revision to reuse it.

1. From the root of the repository choose a fresh output path.

```bash
work="$(mktemp -d)"
```

2. Run the [checker](lean/check.sh).

```bash
bash topics/tuza/ramsey-cover/lean/check.sh "$work/check"
```

3. Expect nine axiom reports, the [pinned export summary](export.json) and `PASS RamseyCover.verified, both statements and both kernels`. Inspect `toolchain.txt`, `Audit.log`, `Comparison.log`, `report.json`, `official.log` and `nanoda.log` in the output directory.

## Proof archive

[Zenodo version DOI 10.5281/zenodo.25603688](https://doi.org/10.5281/zenodo.25603688) contains the ten Lean source files at [verified commit 805bd0b34a26](https://github.com/ProgramComputer/open-math-research/tree/805bd0b34a263f61a078d823f23082d1f8a9afe2/topics/tuza/ramsey-cover). We downloaded the public archive and matched each file to the checked sources byte for byte. The SHA-256 of the ZIP is `4c761d48de12bc1c73af79981d50104fb684c187e081d7f69051fc2c7c009917`. The [publication replay on Linux](https://github.com/ProgramComputer/open-math-research/actions/runs/51599625958) reproduced the local export digest.

## Recorded check on 24 December 2026

The latest stable release was Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. On arm64 macOS we reused compiled mathlib imports from `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All eight dependency revisions and clean tracked files were checked. We compiled the seven development modules, the specification and the comparison with `lean -DwarningAsError=true -o NAME.olean NAME.lean`. The [audit](lean/Audit.lean) and comparison reported only `propext`, `Classical.choice` and `Quot.sound`.

We ran `leanexport Comparison -- RamseyCover.verified` in format 3.1.0. The metadata checker matched the declared type `RamseyCover.Claim`. All 7,313 declarations were reachable. The official kernel accepted the export, and the independent Rust implementation Nanoda, revision `8de7e0c4ed3052745a7f8725164efd9e76d84c56`, checked 7,313 declarations with no errors. The local commands streamed the export to each checker with `/dev/stdin` in place of a stored file. A separate clean rebuild reproduced the SHA-256 digest `57566a888c9f85d11e59e34cb581a0ce10f8d0339839ebb4331b04a74c56bbac` and both acceptances.
