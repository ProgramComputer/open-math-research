#!/usr/bin/env bash
set -euo pipefail
ulimit -Sn 65536

campaign_topic=topics/long-cycle-excedances
campaign_artifacts="$RUNNER_TEMP/finite-occupation-artifacts"
campaign_evidence="$RUNNER_TEMP/finite-occupation-evidence"
mkdir -p "$campaign_artifacts" "$campaign_evidence"

(
  cd "$RUNNER_TEMP"
  curl -fLsS --retry 3 -o pinned.tar.zst https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
  echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  pinned.tar.zst' | sha256sum -c
  tar --zstd -xf pinned.tar.zst
  rm pinned.tar.zst
)
export PATH="$RUNNER_TEMP/lean-4.33.1-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
python3 -m venv "$RUNNER_TEMP/finite-campaign-python"
campaign_python="$RUNNER_TEMP/finite-campaign-python/bin/python"
"$campaign_python" -m pip install python-flint==0.9.0

gh run download 45917288503 --repo "$GITHUB_REPOSITORY" --name quotient-import-objects --dir "$campaign_artifacts" || true
if ! gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15670636202/zip" > "$campaign_artifacts/marked-verified-upstream.zip"; then
  rm -f "$campaign_artifacts/marked-verified-upstream.zip"
fi

scalar_pin=52d854b0d9f964d7cca5c749b9d0cba77366730c
scalar_source="$campaign_topic/marked-regular-cutoff/arithmetic"
git fetch --no-tags --depth=1 origin "$scalar_pin"
git archive "$scalar_pin" "$scalar_source" | tar -x -C "$campaign_artifacts"

case "$1" in
  --scalar-lane|--repair-scalar) ;;
  --cutoff-lane|--join)
    if [[ -n "${FINITE_PRIOR_SCALAR_PRODUCERS:-}" ]]; then
      gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --name previous-scalar-proofs --dir "$campaign_evidence"
    elif [[ -n "${FINITE_PRIOR_SCALAR_RUN:-}" ]]; then
      gh run download "$FINITE_PRIOR_SCALAR_RUN" --repo "$GITHUB_REPOSITORY" --pattern 'scalar-*' --dir "$campaign_evidence"
    fi
    if [[ "${FINITE_SKIP_CURRENT_SCALAR:-0}" != 1 ]]; then
      gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --pattern 'scalar-*' --dir "$campaign_evidence"
    fi
    if [[ "$1" == --join ]]; then
      gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --pattern 'cutoff-*' --dir "$campaign_evidence"
    fi
    ;;
  *) echo 'Expected --scalar-lane, --repair-scalar, --cutoff-lane or --join' >&2; exit 2 ;;
esac

proof_args=("$RUNNER_TEMP/finite-occupation-proof" "$campaign_evidence"
  --arithmetic-tree "$campaign_artifacts/$scalar_source")
if [[ "${FINITE_INCLUDE_TINY:-0}" == 1 ]]; then
  proof_args+=(--include-tiny --scalar-lanes 12 --cutoff-lanes 10)
  if [[ "$1" == --join ]]; then
    prior_artifacts="$RUNNER_TEMP/finite-occupation-previous"
    mkdir -p "$prior_artifacts"
    gh run download 46882283690 --repo "$GITHUB_REPOSITORY" --pattern 'common' --pattern 'lane-*' --pattern 'final-attempt-1' --dir "$prior_artifacts/cutoff-eight"
    gh run download 47004465224 --repo "$GITHUB_REPOSITORY" --pattern 'finite-two-cycle-objects-*' --dir "$prior_artifacts/upper"
    gh run download 47014369403 --repo "$GITHUB_REPOSITORY" --pattern 'finite-two-cycle-objects-*' --dir "$prior_artifacts/lower"
    pack_pin=69f21804484923773da3604ef97b74c9f385b911
    git fetch --no-tags --depth=1 origin "$pack_pin"
    pack_module="$campaign_artifacts/pack_modules.py"
    git show "$pack_pin:$campaign_topic/all-cutoffs/lean/pack_modules.py" > "$pack_module"
    echo "0b09b1b623e8f295736f3c81bf69aefde52f0ab9c0a5919404f1eef25337bcfb  $pack_module" | sha256sum -c
    proof_args+=(--prior-proofs "$prior_artifacts" --proof-packer "$pack_module"
      --closure-archive "$campaign_evidence/original-short-complete.tar.gz")
  fi
fi
if [[ -f "$campaign_artifacts/quotient-import-objects.tar.zst" ]]; then
  proof_args+=(--retained-imports "$campaign_artifacts/quotient-import-objects.tar.zst")
fi
if [[ -f "$campaign_artifacts/marked-verified-upstream.zip" ]]; then
  proof_args+=(--verified-upstream "$campaign_artifacts/marked-verified-upstream.zip")
fi

"$campaign_python" -Bu "$campaign_topic/lean/finite-occupation/check-campaign.py" "${proof_args[@]}" "$@" 2>&1 | tee "$RUNNER_TEMP/finite-occupation-campaign.log"
