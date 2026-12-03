# Original interlacing from a finite early prefix

Let $E_{n,k}(t)$ count strict excedances in the permutations of $n$ labels with all cycle lengths at least $k$. At phase rank $e$, the entrance test certifies both a sine floor and the radial load for the two original rows. The proof uses the existing occupation determinant at and after that entrance. It uses the preceding $e-1$ old and successor sign windows through the exact coefficient recurrence.

The [phase-tail splice](OriginalPhaseTail.lean) combines ordered original windows below the entrance with the analytic cells that follow. A single lower entrance fence suffices for all early windows. The [prefix transfer](FinitePrefixPhaseWindows.lean) checks the original quotient signs using the tail bound and the [occupation splice](OriginalSmallOccupationPhaseTail.lean) applies the determinant directly to the original adjacent pairs.

The first finite cohort is $k\ge13$ and $3k-1\le n\le\min(250,20k)$. It has 7,668 pairs. Exact rational replay confirms the 44 slab certificates with a minimum positive margin of 2,018 millionths. These certificates place 625,779 later cells after their analytic entrance. Exact original-polynomial reconstruction checks all 50,931 early windows. The independent least-label-cycle replay confirms all 203,724 early signs and their strict entrance cap with at most 32 retained coefficients. The cutoff-37 pilot stages only the original pairs with lower sizes 143, 144 and 192. The independent coefficient reconstruction checked all 72 endpoint signs using complete original rows for these three pairs.

A separate [lower-aspect fixture](below-three/phase-entrances.json) covers $k\ge13$ and $2k<n\le\min(143,3k-2)$. Its 13 exact scalar slabs handle 69,079 later cells. Independent arithmetic checks all 6,585 early windows with at most 12 retained coefficients across the 1,555 pairs. This cohort uses the same Lean transfer.

## Reproduce the rational checks and the pilot

Use Python-FLINT 0.9.0. The [roster auditor](audit.py) checks the exact scalar margins, each sine lower bound, the complete proposed cohort, and any supplied window file from the cycle containing the least label. The first two commands use approximate proposals followed by exact rational acceptance. The supplied fixtures can also be replayed directly.

```sh
topic=topics/long-cycle-excedances/lean/finite-occupation
python3 -B "$topic/scout-occupation.py" /tmp/finite-scout.json
python3 -B "$topic/select-slabs.py" /tmp/finite-scout.json /tmp/finite-slab-reproduction
python3 -B "$topic/generate-windows.py" "$topic/phase-entrances.json" /tmp/finite-windows-k37.json --cutoff 37 --size 143 --size 144 --size 192
python3 -B "$topic/audit.py" /tmp/finite-windows-k37.json --full
python3 -B "$topic/audit.py" --below-three
```

The [pinned workflow](../../../../.github/workflows/long-cycle-finite-occupation.yml) stages Lean 4.33.1 and the common mathlib revision. It checks the scalar arithmetic from revision `52d854b0d9f964d7cca5c749b9d0cba77366730c` and builds the original cutoff-37 statements.

The [three literal cutoff-37 statements](https://github.com/ProgramComputer/open-math-research/actions/runs/47022229386) compiled and replayed at proof commit `72ede260b68d9f4f726acdaca410b98357938b0e`, on Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each original pair and their quantified join depend only on `propext`, `Classical.choice`, and `Quot.sound`. The driver matched both previously replayed scalar source and object bytes. The final original theorem source has SHA-256 `5c77fd2e9a8d7df740e76ea4f9aa8d653dfaf6ed3636f9dc78409e564fd8a093`. The raw replay log has SHA-256 `f6483f0a7341be0ca64a71ec8a4b7ae30d7acb4f5bb7a16fb1fa04d1e653d1ec`. [Verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/47022229386/artifacts/15680188622)

## Bounded production check for cutoffs at least thirteen

The [campaign planner](plan-campaign.py) joins the two disjoint input rosters. It assigns 9,223 pairs and 57,516 early windows to eight cutoff lanes. The 57 scalar certificates are built once across four lanes. A cutoff lane regenerates its actual old and successor rows and consumes the verified scalar objects. The final stage regenerates every source, matches both source and object digests from the same run, and replays the two quantified original theorems.

```sh
topic=topics/long-cycle-excedances/lean/finite-occupation
python3 -B "$topic/plan-campaign.py" /tmp/finite-occupation-plan
python3 -B "$topic/check-pilot.py" /tmp/finite-occupation-k37 --arithmetic-tree /tmp/pinned-occupation-arithmetic --fixture /tmp/finite-occupation-plan --whole
```

The cutoff-37 proof compiled and replayed for all 176 original pairs with $75\le n\le250$. It checks 1,021 early windows and 4,084 exact endpoint signs. The hosted run at `c1cb1ed597146ad9c956cbd8dc24c21b439428e9` took 37 minutes 25 seconds. It compiled and replayed eleven scalar slabs in just under 27 minutes and authenticated two retained slab proofs. The numerical endpoint module and literal original theorem compiled and replayed in 72 seconds. The final source has SHA-256 `3064036a64cb7865454d88626bb65a530e91404cf499f2b549ec1db08e0bf670`. [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/47023306380) · [Report and fixtures](https://github.com/ProgramComputer/open-math-research/actions/runs/47023306380/artifacts/15682467917)

## Coverage of the complete finite range

The [Lean scope theorem](OriginalFiniteScopeCover.lean) partitions all pairs with $8\le k$, $2k\le n\le250$ between the earlier exact theorems and the occupation inputs. Independent enumeration confirms 3,748 pairs in the checked ranges and 10,176 distinct occupation pairs. The complete occupation planner includes 166 exact scalar slabs and 68,896 early windows.

```sh
topic=topics/long-cycle-excedances/lean/finite-occupation
python3 -B "$topic/plan-campaign.py" /tmp/full-finite-occupation-plan --include-tiny --scalar-lanes 12 --lanes 10
```

The proposed [final original theorem](OriginalShortComplete.lean) combines the verified cutoff-eight rows, the two cutoff-nine rows, both exact two-cycle bands, and the short residual proof with the occupation ranges. It proves strict negative interlacing after removing their common zero and weak interlacing for the original permutation rows. The staging audit reproduced the earlier 18 cutoff-eight archive digests, checked all 1,186 lane module receipts, and authenticated the 216 original two-cycle lane proof objects against the regenerated sources. The final quantified theorem awaits the combined Lean replay.

The [campaign workflow](../../../../.github/workflows/long-cycle-finite-occupation-campaign.yml) uses 12 scalar lanes and 10 cutoff lanes, with at most four jobs per stage running at once. A cutoff job authenticates the replayed scalar sources and objects before checking the literal original rows. The final job regenerates the expected sources, authenticates all lane objects, and uses the previous proof archives for the disjoint finite cases. The generated `FiniteOccupationRange.lean` has SHA-256 `f493bd7d4817b3eb66cf183ae63bf08f43f6addbd27c5f9902d9d4860a890d07`. [Full hosted campaign at proof commit `5826deb9`](https://github.com/ProgramComputer/open-math-research/actions/runs/47027554339)

## Complete finite verification

🟩 Full · Lean 4 for the finite range above. On December 3, 2026, [the recovered build](https://github.com/ProgramComputer/open-math-research/actions/runs/47141333219) at `252605bac51f8a53d1f5536903bf35b8ed793e7e` checked [original_short_complete](OriginalShortComplete.lean) in namespace `RepositoryQuotientAudit`. This covers the 13,924 original pairs in the finite range, including the 3,748 supplied by earlier proofs. The earlier campaign timed out after retaining 114 scalar proofs. [The first recovery](https://github.com/ProgramComputer/open-math-research/actions/runs/47130188869) retained another 49 before one runner disconnected. Three individual repairs completed the 166 inputs.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` used mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The [recovery workflow](../../../../.github/workflows/long-cycle-finite-occupation-recovery.yml) invokes [the hosted driver](check-hosted-campaign.sh) with `--cutoff-lane` for lanes 0 through 9 and then `--join`. The last commands include `lake env lean -DwarningAsError=true -o .lake/build/lib/lean/OriginalShortComplete.olean OriginalShortComplete.lean` and `lake env leanchecker --verbose OriginalShortComplete`. Both passed. The endpoint and all 10,176 individual occupation declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The final archive contains 2,309 reachable modules and has SHA-256 `8c14c8a86e3532abe4410b57de1b5aac42c5f66eaaf560c56a10e0d314d47b2c`.

## Independent scope review

An independent agent-assisted review at proof commit `5826deb95af90f6d806b252cdae7c8012cdc9462` enumerated all 13,924 pairs with $8\le k$ and $2k\le n\le250$. The reviewer reconstructed the 3,748 earlier cases from the original cutoff-eight and cutoff-nine theorems, the two exact two-cycle ranges, and the short residual roster. The remaining 10,176 pairs matched the three occupation inputs exactly, with no gaps or duplicates. They give 7,668, 1,555 and 953 pairs across 75 cutoffs and 68,896 early windows. Every slab reference is in range.

The reviewer also compared the literal original declarations, including the archived cutoff-eight theorem, with the finite dispatch and the requested final statement in [OriginalShortComplete.lean](OriginalShortComplete.lean). The review checks statement and coverage. Kernel verification is recorded separately.
