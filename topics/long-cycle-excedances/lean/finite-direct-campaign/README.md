# Direct end-to-end verification campaign through old size 250

## Exact scope

The cutoff-1000 finite criterion leaves 13,924 pairs with $8\le k$, $2k\le n\le250$ and successor size $n+1$ at the same cutoff. The first-split theorem covers $n<2k$ and the rebuilt external results cover cutoffs through seven. The finite roster removes the 219 checked cutoff-eight pairs, the two checked cutoff-nine pairs, and the two checked cutoff-65 pairs. Its optional two-cycle exclusion starts only at the lower endpoint proved by an accepted aggregate check.

| Accepted two-cycle bands | Remaining pairs | Old half-axis windows | Strict signs |
| --- | ---: | ---: | ---: |
| Checked cutoff-65 pairs | 13,701 | 1,163,548 | 4,660,984 |
| Old sizes 192 through 250 | 11,544 | 926,427 | 3,711,447 |
| Old sizes 144 through 250 | 10,216 | 816,103 | 3,269,491 |

The last roster has 5,079 odd-center signs and 598,164,531 full Horner positions. It uses cutoffs 8 through 83. The 10,316 old and successor rows require 15,475 actual rows with the recurrence bootstrap, 2,261,775 nonpadded coefficients, and 3,844,494 padded recurrence checks. The ordered `cutoff,old_size` roster SHA-256 is `55f053c5f9c18ddeb80321600dbe970f29dc9106988b291edf82b0162003ae24`.

The [planner](plan-direct-finite.py) writes the roster, required last rows, and independent shard assignments. Use `--covered-two-cycle-from 192` or omit it for the corresponding larger roster. The smaller roster uses the following command after both accepted proofs.

```sh
python3 -B plan-direct-finite.py --covered-two-cycle-from 144 --shards 192 --output direct-finite-plan
```

## Exact certificate and checkpoint path

1. Generate the dyadic witness archive one cutoff at a time from the existing `finite-prefix/dyadic-windows/generate.py` using Python-FLINT 0.9.0. The old-size argument runs from the first needed pair through the cutoff's last needed pair. The generator propagates brackets from the first single-cycle rows, so each target is reached with a complete ordered old root family. Rebuild independently with `finite-prefix/dyadic-windows/verify.py`. Keep the required keys from the ordered roster, retain their four strict signs per window and use the exact central successor sign at $-1$ for odd old sizes.
2. Authenticate one exact row table per cutoff. `exactListTable_reads` checks the cutoff Eulerian seed, zero rows below the cutoff, and the insertion recurrence through the highest used successor. `shortExactStep_eq` truncates the correction sum to the proved support of its cycle factor. `ofCoeffs_eq_original_of_reads` identifies each complete list with the literal permutation quotient. Check row positivity and log-concavity once. A separate exact-insertion run confirmed all 15,475 planned rows satisfy those checks. The production Lean row checks still have to replay.
3. Check the strict signs on the dyadic inputs from step 1 in lightweight numerical modules. For each sign, use an active coefficient interval with the favorable parity on both omitted ends when the directed arithmetic passes. Retaining the entire row uses the same `activeSignOK` and accepts a whole Horner sign. Keep one old-size pair together and split its signed windows into bounded numerical theorems as needed. Reuse the exact signed ordering and parity transfer in `ActiveHalfAxis.lean` and the reciprocal root-list theorem in `RepositoryStrictHalfWindows.lean`.
4. Join the arithmetic leaves to the authenticated rows and compile and replay one combined theorem per cutoff. Run the final finite theorem once after the exact pair roster, all staged input hashes and all audited Lean object hashes match. Use the same-run artifact check from `finite-two-cycle-cohort/check-domain.py`. The final case split dispatches the covered pairs to their listed theorems and consumes every remaining key exactly once.

The current cutoff-eight runner `finite-halfaxis-block/check_prefix.py` supplies the model for staged numerical proofs and import bundles. The remaining implementation checkpoints are its general cutoff scheduler, one end-to-end direct shard fixture and an aggregate memory measurement. Keep complete rows shared across their numerical windows. Measure the final import memory from the produced object manifests before the scheduled aggregate stage.

## Measured cost and initial budget

The existing generator checked 7,544 retained cutoff-13 windows at old sizes 180 through 250 in 64.07 wall seconds, including its bootstrap from small sizes. Its output digest is `7f2fe934dd109e3c0428871f95c998a481ff2744d253180c882cfd432eb75518`.

On Lean 4.33.1, 220 original cutoff-13 signs at old sizes 180, 200, 225 and 250 took 20.21 CPU seconds to compile and 18.57 to replay with full Horner. The same signs took 12.05 and 10.18 CPU seconds with active intervals. Only 13,774 of 47,530 coefficient positions were retained. Both named numerical declarations use only `propext`. These are pointwise cost samples. The cutoff-95 Linux check of the short two-cycle certificates took about 1.84 times its native CPU compile time. Applying this cross-workload ratio gives roughly 170 runner-hours for the active sign checks and 295 for the full-width fallbacks.

At the largest recurrence transition, $250\to251$, two separately named 250-coefficient checks compiled and replayed on Lean 4.33.1. Cutoff 13 used 9.54 and 7.71 seconds of user CPU time. Cutoff 83 used 14.51 and 12.45 seconds. Both numerical declarations use only `propext`. Applying the resulting 0.069–0.108 user seconds per coefficient to all padded step checks gives 74–115 user CPU hours on the native machine. Applying the same cross-workload Linux factor gives 135–212 runner hours. The estimate uses two largest-size rows and the ordinary short insertion check. An evenly partitioned packed recurrence benchmark could replace it.

The 192 deterministic sign shards have 5,344,935 through 6,465,066 weighted positions and 14,115 through 23,644 strict signs. The weight adds 144 positions per sign to account for the fixed evaluation cost estimated from the matched sample. Give each sign shard an initial two-hour slot. Give 48 supported exact-row shards five hours each. Eight archive jobs and eight per-cutoff assembly jobs get one hour each. Give the last combined replay two hours. This is a 642 runner-hour first-pass allocation for the 10,216-pair roster, including 384 sign hours and 240 exact-row hours. The two-hour sign slots include the measured full-width fallback forecast and setup margin. A timeout leaves a specific unverified shard with its durable inputs and completed siblings. Rebudget only that shard from its actual receipt.

## Reproduce the archive and timing samples

From the repository root, the archive helper generates the full span for one chosen cutoff, runs the exact independent verifier, and publishes the roster subset only after the key and count checks pass. The planner writes `pairs.csv` in the expected format. The following generates cutoff 13 for the selected roster.

```sh
folder=topics/long-cycle-excedances/lean/finite-direct-campaign
uv run --no-project --with python-flint==0.9.0 python -I "$folder/generate-direct-archive.py" \
  direct-finite-plan/pairs.csv 13 /tmp/direct-finite-cutoff13.jsonl.gz
```

The matched timing sample uses the cutoff-13 archive restricted to the contiguous old-size interval 180 through 250. This emits the same named Lean declarations used in the timings above. Use the research-pinned Lean 4.33.1 binary.

```sh
topic=topics/long-cycle-excedances
folder="$topic/lean/finite-direct-campaign"
scratch=$(mktemp -d)
uv run --no-project --with python-flint==0.9.0 python -I \
  "$topic/finite-prefix/dyadic-windows/generate.py" "$scratch/windows.jsonl.gz" 13 180 250
uv run --no-project --with python-flint==0.9.0 python -I \
  "$folder/budget-sample.py" "$scratch/windows.jsonl.gz" "$scratch"
lean -o "$scratch/ActiveSignArithmetic.olean" "$topic/lean/finite-halfaxis-block/ActiveSignArithmetic.lean"
(
  cd "$scratch"
  export LEAN_PATH="$scratch"
  for mode in Full Active; do
    module="FiniteDirect${mode}Budget"
    /usr/bin/time -p lean -DwarningAsError=true -o "$module.olean" "$module.lean"
    /usr/bin/time -p leanchecker "$module"
  done
)
```
