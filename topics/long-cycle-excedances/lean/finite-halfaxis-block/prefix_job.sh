#!/usr/bin/env bash
set -euo pipefail

phase=$1
lane=${2:-}
project="$RUNNER_TEMP/cutoff-eight-prefix"
evidence="$RUNNER_TEMP/cutoff-eight-evidence"
root="$PWD"
driver=topics/long-cycle-excedances/lean/finite-halfaxis-block/check_prefix.py

case "$phase" in
  common) checkpoint=common ;;
  lane) checkpoint="lane-$lane" ;;
  join) checkpoint=final ;;
  *) exit 2 ;;
esac
mkdir -p "$evidence/$checkpoint"
exec > >(tee "$evidence/$checkpoint/check.log") 2>&1
cd "$RUNNER_TEMP"
if [[ "$RUNNER_ENVIRONMENT" = github-hosted ]] && (( $(df -Pk "$RUNNER_TEMP" | awk 'NR==2 {print $4}') < 45*1024*1024 )); then
  sudo rm -rf -- /usr/local/lib/android /usr/share/dotnet /opt/ghc /usr/local/.ghcup
fi
df -h "$RUNNER_TEMP"
curl -fLsS --retry 3 -o pinned.tar.zst https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  pinned.tar.zst' | sha256sum -c
tar --zstd -xf pinned.tar.zst
rm pinned.tar.zst
export PATH="$RUNNER_TEMP/lean-4.33.1-linux/bin:$PATH"

args=()
case "$phase" in
  common)
    if gh run download 45917288503 --repo "$GITHUB_REPOSITORY" --name quotient-import-objects --dir "$RUNNER_TEMP"; then
      args+=(--retained "$RUNNER_TEMP/quotient-import-objects.tar.zst")
    fi
    ;;
  lane)
    gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --name common --dir "$evidence/common"
    args+=(--lane "$lane")
    ;;
  join)
    gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --name common --dir "$evidence/common"
    gh run download "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY" --pattern 'lane-*' --dir "$evidence"
    ;;
  *)
    exit 2
    ;;
esac

sudo systemd-run --unit="cutoff-eight-prefix-$phase" --wait --pipe --collect \
  --uid="$(id -u)" --gid="$(id -g)" --working-directory="$root" \
  --setenv="PATH=$PATH" --setenv=LEAN_NUM_THREADS=1 --setenv=CUTOFF_EIGHT_RESOURCE_AUDIT=1 \
  --property=MemoryMax=10G --property=MemorySwapMax=0 --property=LimitNOFILE=65536 \
  /usr/bin/python3 -Bu "$driver" "$phase" "$project" "$evidence" "${args[@]}"
