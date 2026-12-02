# Lean verification of the cutoff-eight finite prefix

The checked theorem is
`RepositoryQuotientAudit.CutoffEightBlock.original_strict_and_weak_cutoff8_sizes32_250`,
generated as `CutoffEightFinitePrefix.lean`. For every old size
$32\le n\le250$, it proves strict negative interlacing of
`(enumerator n 8).divX` and `(enumerator (n+1) 8).divX` with old degree
$n-2$, and weak real interlacing of the two original permutation
enumerators. The last pair has sizes 250 and 251. The quantified
consumer connects the coefficient lists to the original definitions.
[Certificate consumer](../finite-halfaxis/HalfAxisBlock.lean) · [Source generator](generate.py)

The build checks the cutoff-eight seed, 243 insertion transitions from
size 8 to size 251, row lengths, and 219 window families. The transitions
cover 60,750 coefficient slots. The windows give 15,166 dyadic brackets,
60,773 strict signs including 109 odd-center signs, and 14,947
adjacent-window comparisons. The uncompressed archive has SHA-256
`95f445fa4e7864984c33ca44eb2f83a8295a628721e0b65bf523fb55265490e8`.
[Independent exact-arithmetic archive check](../../finite-prefix/dyadic-windows/README.md)

[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46882283690)
used the tested proof commit `416a6c292cc928eb353ee29155aeefc67b707734`. Lean 4.33.1 reported
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on Linux x86-64. Mathlib
was `0df444a360eaa60ab8c11dca51a86af692955474`. The driver checked
all nine revisions from the frozen dependency manifest. The pinned
upstream project is Bowen Zuo's cutoff-six source at
[`46dc6e9`](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554).
The retained import archive had SHA-256
`000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.

The driver compiled with `-DwarningAsError=true` and replayed every new
module with the bundled `leanchecker --verbose`. The final named axiom
report used only `propext`, `Classical.choice`, and `Quot.sound`.
The audit matched 35 common source hashes, 1,186 lane source hashes,
and the final source hash and the corresponding replay exits. The final
job checked all 1,186 lane object digests before loading them.
[Build commands](README.md#full-prefix-verification) · [Workflow](../../../../.github/workflows/long-cycle-finite-prefix.yml)

The workflow passed in 2h 2m 46s. The sixteen lane jobs took
18m 29s to 32m 33s each, with up to four lanes running at once. The
final compile took 26.69s and its replay took 17.59s. The generated
final Lean source has SHA-256
`64324256fff1e711e02057e1c0effbf1dc0d677219187f142ee944ed79e1c000`.
The final log has SHA-256
`af62dd03a6937f430cc62ee0de317c16b31a7f6a37e09d5b4158c75a7683f402`.
Live cgroup measurements include the pinned import cache. The largest
process RSS was 7,807,596 KiB. All jobs used a 10 GiB limit with swap
disabled and recorded zero OOM kills.
[Final source, object and log artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46882283690/artifacts/15617951252)

| Checkpoint | New modules | Archive SHA-256 | Live peak bytes |
| --- | ---: | --- | ---: |
| `common` | 35 | `fa590220f86afc305e5be9bd24016adcc320170fb512f25742d3b2d661ba95c0` | 10,345,955,328 |
| `lane-0` | 73 | `aabeec19b27c5138c9a38c37673540fe76a0cdcc433c5176c0080cb23ec1a427` | 10,649,489,408 |
| `lane-1` | 75 | `18e1aef84ef4217ebdb41687593c2393b5025ae0ae0f2f4e855411f4694f1a76` | 10,698,911,744 |
| `lane-2` | 75 | `565b1a080eced922e4f215d46cc710494cfb4a7aa8b0ea7e5664c158203c3c69` | 10,647,040,000 |
| `lane-3` | 75 | `284dfd3bd2c7be894d82c7705b66bb238c7eaa8224bb29e2dac23c935f216cfd` | 10,672,541,696 |
| `lane-4` | 75 | `67b91121f34c9322b525306b18beac7793b3d6d8603916a920c4a908e3d1a1fc` | 10,673,389,568 |
| `lane-5` | 73 | `623d918a231fca6c9faa5af5154caa57c5296a06623749cef8fdd89768856eea` | 10,668,044,288 |
| `lane-6` | 74 | `c39c7af8c45e7653983948380812c9f30d1607f6bad0ba99567d410614f1aa0d` | 10,693,615,616 |
| `lane-7` | 74 | `4a8c1902894fa0ba8cec3750dc73018c08a1331c74714f302571540d5bf79920` | 10,703,024,128 |
| `lane-8` | 74 | `bcbb384801be4e1cdfa3916a6b23ad0a157a1eead4fa6201795292bf57310601` | 10,639,831,040 |
| `lane-9` | 74 | `45e4e22e3382e669a513a059438425c3b969872e4696d6c0c1138b405010fc36` | 10,673,172,480 |
| `lane-10` | 74 | `037921106267d53a44b522ddb502a6aaec2357d332eed73c399ffbe32a76e9aa` | 10,697,904,128 |
| `lane-11` | 74 | `ab516d33b219c4e0eef9c70e847ffaa564a3b4ce7f49652f984a0bcdfb48e8f3` | 10,640,728,064 |
| `lane-12` | 74 | `0c7f0e983804e0a77dac1bb5ae7205b7e8479ebd5f7c793f83a97df3840451ec` | 10,676,715,520 |
| `lane-13` | 74 | `3cdfa7b9a1fb07a92c6adfc1c5c2f1b5d6a16105d3709c217312ec487d565ef6` | 10,662,612,992 |
| `lane-14` | 74 | `699eda2aa4ec501b3291a1b948da10ede80cb22f892babc47741a1fb8849a472` | 10,659,041,280 |
| `lane-15` | 74 | `c248575a862dd4b0db9b3826f2df963d414d612bf0073ab46f8cf6d76192fcb3` | 10,665,906,176 |
| `final` | 1 | `fe6faee1c80c6355aef34751b6013d4fb12bd420c81c092fd65ac68bdd29745e` | 10,585,432,064 |
