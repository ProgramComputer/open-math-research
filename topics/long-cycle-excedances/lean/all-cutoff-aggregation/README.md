# Literal all-cutoff aggregation

The separately specified proposition quantifies over every cutoff $k\ge3$ and every lower size $n\ge k$. Its first row and successor use the same cutoff. The permutation condition uses the least positive period of every label, and the exponent counts strict excedances. The conclusion gives two complete factorizations with a simple common zero and strictly negative, simple, alternating remaining roots, with the two outside roots in the successor. [Original statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Lean statement](OriginalLongCycleExcedanceStatement.lean) · [Literal permutation rows and root lists](../all-large-sizes/LiteralCycleLengthStatement.lean)

The aggregation theorem has one premise. It accepts the literal consecutive statement for all $k\ge8$ and proves the independently specified all-cutoff proposition using Bowen Zuo’s existing proofs for $k=3,4,5,6,7$. The wrappers use each release theorem at upper size $n+1$ and convert its original factorization to the common literal specification. [Aggregation proof](RepositoryOriginalAllCutoffs.lean) · [Independent verification of the supplying results](../../external-verification/README.md)

The [reproduction script](check.py) stages the common pinned source package from Zuo’s v1.2.0. It imports the earlier cutoff-three-through-five entry points from the same pinned Git tag. Their exact source inventories match 282, 423 and 179 modules, respectively, from the independently audited releases. The five-cutoff comparison included all 179 Git blobs. This adds 510 distinct files to the common archive, with byte-identical contents at shared module names. Zuo’s authenticated v1.3.0 archive supplies the cutoff-seven closure, with 155 byte-identical common modules and 44 added source files. [Supplying v1.2.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.2.0) · [Supplying v1.3.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.3.0)

Run the following command with Lean 4.33.1 on the path and a fresh build directory. The script authenticates and stages the supplying sources, rebuilds their imported objects and runs the bundled kernel replay for the aggregation theorem. Pass `--source-only` to stage the exact source closure without compiling it.

```sh
python3 -Bu topics/long-cycle-excedances/lean/all-cutoff-aggregation/check.py /tmp/original-all-cutoff-join
```

Add `--archive /tmp/low-cutoff-imports.tar.gz` to save the checked dependency closure of `RepositoryOriginalAllCutoffs`. The archive contains one Lean source and one compiled object for each of its 739 reachable proof modules, with per-file SHA-256 digests in `manifest.json`. The receiving build must use the same Lean and mathlib pins. The GitHub Actions artifact is named `low-cutoff-imports`.
