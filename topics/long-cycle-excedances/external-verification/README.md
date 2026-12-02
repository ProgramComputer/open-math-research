# Independent checks of Bowen Zuo’s cutoff proofs

**Independent Lean rebuilds passed for cutoffs three, four, five, six and seven.** Bowen Zuo supplies the following Lean proofs for strict excedances. The adjacent pair in each release has lower size $m$ and upper size $N=m+1$. The all-size statements concern unweighted original rows. The separate weighted bounds start at different sizes. [Alexandersson's original claim](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

| Minimum cycle length | Supplying release and commit | All-size theorem | First pair |
| --- | --- | --- | --- |
| 3 | [v1.0.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.0.0), `f8fef864286a1bbc59f96484074f28d77b1a027f` | [`LongCycleBounds.fixed_three_all_sizes`](cutoff-three/README.md) | 3 and 4 |
| 4 | [v1.0.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.0.0), `f8fef864286a1bbc59f96484074f28d77b1a027f` | `LongCycleBounds.fixed_four_all_sizes` | 4 and 5 |
| 5 | [v1.1.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.1.0), `70cad373bce521d78d6de9bcff3d29d07fc7fe9f` | `LongCycleBounds.FiveCutoff.all_sizes` | 5 and 6 |
| 6 | [v1.2.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.2.0), `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554` | `LongCycleBounds.SixCutoff.all_sizes` | 6 and 7 |
| 7 | [v1.3.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.3.0), `84418bbac7f071f49394c9dc297501671e1a2052` | `LongCycleBounds.SevenCutoff.all_sizes` | 7 and 8 |

The independent source comparison followed `LongCycles.Allowed` to the condition that no positive power smaller than the cutoff fixes any label. This is equivalent to the required minimum cycle length. The enumerator ranges over all permutations on the labeled finite set and counts indices strictly smaller than their images. The strict predicate factors both quotients completely into simple, negative, alternating lists. The separate weak predicate factors the original rows. The cutoff-four proof uses `Band.actual_general_cycle_row` to factor out the common variable. For cutoffs five and six, `OriginalPair` includes both original-row factorizations. Since the quotient roots are all strictly negative, the extracted zero has multiplicity one. The independent scope audit also verifies the finite prefixes and checks the first analytic pair for each cutoff. [Scope audit and exact replay logs](independent-scope/README.md)

The cutoff-four through cutoff-six projects pin Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The runner authenticates each dependency manifest, checks the inner and outer cutoff-six archives, and prints all nine dependency revisions. It adds a comparison theorem quantified by the old size, prints the supplied theorem and original definitions, and audits transitive axioms. The proof source and its dependency locks stay pinned to Zuo's releases. [Reproduction script](rebuild.py)

With the official pinned Linux toolchain on PATH and an empty directory for each run, execute:

~~~sh
python3 -Bu rebuild.py 4 /tmp/zuo-cutoff-4
python3 -Bu rebuild.py 5 /tmp/zuo-cutoff-5
python3 -Bu rebuild.py 6 /tmp/zuo-cutoff-6
~~~

The cutoff-five run rebuilt the supplying project on its frozen release and replayed 179 project modules. It audited 25 declarations, including the independently stated lower-size theorem beginning with sizes 5 and 6. The cutoff-six run replayed 182 modules and audited 14 declarations, including the comparison starting with sizes 6 and 7. In each case the exported quantifier, row factorizations, full negative root lists and strict order match the original unweighted rows. The two independent theorem axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The excerpts preserve the pinned versions, full printed definitions, SHA-256 digests of the artifact and complete compiler log, and replay outcome. [Cutoff five compiled declarations and axiom audit](cutoff-5-compiled.txt) · [Cutoff six compiled declarations and axiom audit](cutoff-6-compiled.txt) · [Hosted replay](https://github.com/ProgramComputer/open-math-research/actions/runs/45907318583)

The cutoff-four job rebuilt the supplying theorem and replayed all 423 project modules. Its 13 declaration audits include the old-size comparison beginning with sizes 4 and 5. That theorem has only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The older release driver prints a completion summary after every checked replay succeeds. Its log contains no per-module exit-code table. We compared the 423 SHA-256 hashes printed by the fresh build with the entire import closure from the separately downloaded v1.0.0 source archive and authenticated each file against its blob in the tagged Git tree. The archive and the tagged tree also agree on the verifier and dependency locks. [Cutoff four compiled statement and axiom reports](cutoff-4-compiled.txt) · [Source inventory](cutoff-4-sources.json) · [Frozen release](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.0.0)

The cutoff-seven job rebuilt and replayed 200 modules on the supplying pin, including the separate lower-size comparison, and audited 12 declarations. Its hard-cutoff theorem starts at lower size 7. The separate result with one shared profile of five independent short-cycle weights starts at upper size 96. [Cutoff-seven verification](cutoff-seven/README.md) · [Declaration and source receipt](cutoff-seven/verification.txt)
