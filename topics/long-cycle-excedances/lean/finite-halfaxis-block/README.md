# Cutoff-eight finite certificate verification

The [shorter coefficient block checker](active-signs-verification.md) proves
two additional original interlacing pairs at cutoff nine and old sizes 36 and 37.

The scaling pilot exercises the two largest old sizes in the [compact window
archive](../../finite-prefix/dyadic-windows/README.md) from #331. It reuses the
[exact first-pair proof and quantified block
consumer](../finite-halfaxis/README.md) from #332.

The pilot checks the stored insertion transitions 249 to 250 and 250 to 251.
It checks the windows and adjacent ordering at both sizes and the odd
center at old size 249. These are numerical leaves and their transfer to the block
consumer's hypotheses. Applying the block consumer to the original rows
throughout the prefix requires all intervening insertion transitions and all
219 window families. The hosted Lean 4.33.1 pilot passed, followed by the full quantified
theorem. [Pilot receipt](verification.md) · [Full prefix receipt](prefix-verification.md)

On local Lean 4.19, the directed Horner arithmetic for all 496 signs at old
size 250 passed in four processes, each with 31 windows. Each used about
34 user CPU seconds and at most 3.04 GB RSS. The full 250-slot shortened
insertion check used 18.34 user seconds and 2.32 GB RSS. The single-process
check of the old-size-249 windows, including the odd center, used 101.15 user
seconds and 2.88 GB RSS. These local arithmetic measurements used a
compatibility environment. The hosted pilot tests the production pin with a
six-GiB memory cgroup with swap disabled and a three-minute wall-clock limit
per pilot compile or replay. The cgroup accounts for physical memory charges
across the process tree while allowing Lean to map its import objects into
sparse virtual address ranges.

Run from the repository root with Lean 4.33.1 and GNU `time` on Linux.

```sh
python3 -Bu topics/long-cycle-excedances/lean/finite-halfaxis-block/check.py \
  /tmp/halfaxis-block-pin /path/to/quotient-import-objects.tar.zst
```

The second argument is optional. The generator also emits the sources for the
full quantified certificate when invoked without `--pilot`. Its full output
is about 13 MiB before compilation. Production benchmarking precedes any
all-size replay.

## Full prefix verification

The full-prefix workflow builds the common imports and generated coefficient
table once. Sixteen lanes compile and replay the exact insertion, window and
joining lemmas, with at most four lanes running concurrently. The pilot
measured at most 20.55 seconds for a compile and 17.80 seconds for a replay.
Its timings give a conservative 29–30 minutes of Lean work per lane,
plus setup. Each lane uses a single compiler process at a time. Every job
records GNU `time` output and live cgroup memory counters under a 10 GiB
memory limit with swap disabled.

The common and lane checkpoints use immutable per-run artifacts. The final
job checks each lane's object digests, loads all 243 insertion joins and
219 window joins, and compiles and replays
`RepositoryQuotientAudit.CutoffEightBlock.original_strict_and_weak_cutoff8_sizes32_250`.
This theorem connects every literal row to the original permutation
enumerator. The pinned compile and bundled replay passed.
[Full prefix receipt](prefix-verification.md)

On Linux with the pinned Lean 4.33.1 toolchain, run the driver in three
phases, supplying the same evidence directory to each. Each phase needs a
fresh project directory. The first phase accepts the optional
`--retained /path/to/quotient-import-objects.tar.zst` argument.

```sh
driver=topics/long-cycle-excedances/lean/finite-halfaxis-block/check_prefix.py
evidence=/tmp/cutoff-eight-evidence
python3 -Bu "$driver" common /tmp/cutoff-eight-common "$evidence"
for lane in $(seq 0 15); do
  python3 -Bu "$driver" lane "/tmp/cutoff-eight-lane-$lane" "$evidence" --lane "$lane"
done
python3 -Bu "$driver" join /tmp/cutoff-eight-join "$evidence"
```
