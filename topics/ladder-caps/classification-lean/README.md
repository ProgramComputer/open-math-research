# Full finite-cap statement

`FiniteLadderCap.Intended.statement` specifies the original graph enumerator, strict root and interlacing assertions for all positive widths, and a negative witness for every cap at least six. `FiniteLadderCap.original` assembles the proof. The [statement comparison](CapClassificationCompare.lean) connects the separately defined specification with the assembly, and the export audit checks the type of `FiniteLadderCap.intended`.

The staging process reuses the published positive-cap packages and the verified graph, finite-witness and large-cap sources from this checkout. The finite witness workflow assembles files on the tracked publication pin. Earlier jobs check the witness shards. The endpoint combines their objects, saves the exact export, and compares its theorem type with the separate specification. Two subsequent jobs verify the saved export's SHA-256 and replay it in Lean and Nanoda.

For a clean local build, start in the repository root with the publication tools.

```sh
stage=$(mktemp -d)
finite=topics/ladder-caps/finite-lean
large=topics/ladder-caps/large-lean
classification=topics/ladder-caps/classification-lean
bash "$finite/prepare.sh" "$PWD" "$stage" all
bash "$large/prepare.sh" "$PWD" "$stage"
python3 -I "$classification/stage-classification.py" "$PWD" "$stage"
bash "$finite/cache.sh" "$stage" "$PWD/shared/lean/publication/lake-manifest.json"
bash "$finite/build.sh" "$stage" all
python3 -I "$classification/build.py" "$stage"
audit=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh "$stage" "$audit" ladder-caps \
    CapFinalClassification -- FiniteLadderCap.intended
python3 -I "$classification/compare.py" "$audit/ladder-caps/solution.ndjson"
```

To run the same phases as the hosted jobs, use the following commands after building the stage. Keep both replay jobs pointed at the export created by the first command.

```sh
audit=$(mktemp -d)
bash "$classification/split-kernel.sh" "$stage" "$audit" export
python3 -I "$classification/compare.py" "$audit/ladder-caps/solution.ndjson"
bash "$classification/split-kernel.sh" "$stage" "$audit" official
bash "$classification/split-kernel.sh" "$stage" "$audit" independent
```
