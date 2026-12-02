# Cutoff-eight high-rank pilot verification

[Hosted audit 46878857299](https://github.com/ProgramComputer/open-math-research/actions/runs/46878857299)
passed in 12m32s at PR head `ab3feceee6a1563b384aa5f1999a6b5f42ae17bc`.
Lean 4.33.1 reported compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
on Linux x86-64. Mathlib was `0df444a360eaa60ab8c11dca51a86af692955474`.
The driver checked all nine package revisions in the frozen manifest. The
supplying cutoff-six source by Bowen Zuo was
[`46dc6e9`](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554).
The retained import objects matched SHA-256
`000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.

The four exported arithmetic declarations are
`RepositoryQuotientAudit.CutoffEightBlock.insertion_249`, `insertion_250`,
`windows_249`, and `windows_250`. The two insertion declarations establish
the exact cutoff-eight recurrence at every index below 250 for the two
literal successor rows. The window declarations establish the dyadic
certificate predicate for the literal rows after mapping their natural
coefficients to integers. Together they cover 500 insertion slots, 247
windows, 988 endpoint signs, 245 adjacent-window joins, and the central
successor sign at old size 249. [Declared audit](LargePilotAudit.lean)

The two high-rank pairs still require an unbroken chain of insertion
identities from the exact size-eight seed to identify their literal
coefficients with the original permutation enumerators. The hosted run
rebuilt the separately verified original pair with old size 32.
[First-pair receipt](../finite-halfaxis/verification.md) · [Quantified certificate consumer](../finite-halfaxis/HalfAxisBlock.lean)

The generator authenticated the uncompressed window digest
`95f445fa4e7864984c33ca44eb2f83a8295a628721e0b65bf523fb55265490e8`.
A separate local exact-arithmetic check with python-flint 0.9.0 reproduced
15,166 windows and 60,773 signs in the supplied archive. Counting instead
by the cycle containing label 1 matched all 31,354 coefficients in the
generator's rows at sizes 8 through 251. Regenerating the pilot twice
produced identical Lean sources. [Exact-arithmetic verifier](../../finite-prefix/dyadic-windows/verify.py)

The hosted driver compiled 22 pilot modules and ran 14 bundled
`leanchecker --verbose` replays. All compiled and replayed source hashes
were checked against the tracked or locally regenerated inputs. The four
exported arithmetic declarations and the support lemmas
`shortExactStep_eq`, `compactCycleWeight_support`, and
`halfAxisDyadicOK_of_split` reported only `propext`, `Classical.choice`,
and `Quot.sound`. The support lemma `arithmeticBlock_read` reported
`propext` and `Quot.sound`. The largest compile time was 20.55s for
`FinitePoint250Part0`, and the largest bundled replay time was 17.80s
for `FinitePoint249Part3`.

[The earlier run](https://github.com/ProgramComputer/open-math-research/actions/runs/46039368674)
passed the first-pair proof and failed loading a Mathlib `.olean` as soon
as the six-GiB process address-space limit applied. The successful run
used a systemd service configured with `MemoryMax=6G` and
`MemorySwapMax=0` and retained the 180s wall limit per pilot phase.
The largest GNU `time` RSS report was 6,814,344 KiB, including mapped pages.
Systemd's post-exit peak was 512 KiB, which does not give a useful high-water
measurement. Any later sizing should collect `memory.peak` and
`memory.events` from the running cgroup and budget host headroom for loaded
imports.

Reproduce with Lean 4.33.1 on Linux using the
[documented driver](README.md) and the
[hosted resource settings](../../../../.github/workflows/long-cycle-finite-halfaxis-block.yml).
The [hosted log](https://github.com/ProgramComputer/open-math-research/actions/runs/46878857299/artifacts/15602956398)
has SHA-256 `82a50dccdcfb6973e046af77a60556704a92630491a35bbccc06d5b02da8c445`.

| Pilot module | Checked source SHA-256 |
| --- | --- |
| `ShortInsertion` | `031bf912da741ef31b2943d5a4e397f63ce8974cef608f09cbd98454b9a1d0ae` |
| `SplitHalfAxis` | `5a2b37e738506bd2f46f0a1ca3f122cdae110387f3fee8cb945be920f24d11ee` |
| `ArithmeticBlocks` | `652c5c26ca704c1d7561d59f6e04f3f687ad42458e5d4dc592dfc3bd25ad8a56` |
| `FiniteRowData008` | `7c58816e6100e52a0b329ba68e1aa80dce0782d184f68ae65a726eac6c6199bc` |
| `FiniteRowData240` | `02f74c839cf4e5a72410397101a9eb472417528ee5b5f0428654cfe979b67fb6` |
| `FiniteRowData248` | `37f9b512a32189b382fc8cf439f81584104dcd259e4cde7cf5f4fe395a84fa8f` |
| `FiniteCutoffEightData` | `620528b7691a41702d9aaab9fefa45e2f4968ef1937985364185a9ed6273c6e7` |
| `FiniteStep249` | `4295fe63832b7c051e65a03ae60e30212a3e26ea08ceb7dad2a1658269da01ea` |
| `FiniteStep250` | `4c3fe3edd347ed484f94c0fd79e4ab236295aacaf8fbbe56a746f36df4c97c48` |
| `FinitePoint249Part0` | `8603874233153bf5142d6869264eca77b9155ec672178ba9fd1792cfa3b9a205` |
| `FinitePoint249Part1` | `8b41badcfd3da95b1b78ff3aa694ffa6ce2e94a99ccc6b7b4311b73b01ba907f` |
| `FinitePoint249Part2` | `96e464b666d0cf22105dedc7e59970b9c1ebf5651af688981d3a48595c587b9b` |
| `FinitePoint249Part3` | `c01ebd719ae237fa238d54e1795ac4f8d698f96a72d89583277a3207b6664626` |
| `FinitePoint250Part0` | `9bf0211f580e2d92e0c2fa5509149b1859c2abbd3951873f4b77be1b329b5a92` |
| `FinitePoint250Part1` | `8545dced378a414f37c0f34acb952cfabd3658dc4c407af49b6f22c6fc94471f` |
| `FinitePoint250Part2` | `7c24558456a9109dc2db1918f0e786f6884fdb88475687736105136603ecdc86` |
| `FinitePoint250Part3` | `918c3fd50117f8e4bd34e6e9dd812776b7376445e6521a845120e7edc3163c9a` |
| `FiniteStepJoin249` | `2ab418c88ca24513a4f0b70f7d378349e1f8d59910c0faf2ab6c31452b5dde22` |
| `FiniteStepJoin250` | `93f8dd932085c9cb779ccd8a2527a708af055a8126b7fd59c9f42af389bd89a3` |
| `FinitePointJoin249` | `5eaba7b4cd3c109838c07e38c50b120217decb7d923a57f91147d8feff68c786` |
| `FinitePointJoin250` | `3afce98a84c4aefe04d039310689dd58e70f5d3be76affba48158287a3e447cb` |
| `LargePilotAudit` | `1a10c60c3028eec4f8437102eeacb19dfe1f23cc581549656e4305cfbe164d7d` |
