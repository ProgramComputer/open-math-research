#!/usr/bin/env bash
set -euo pipefail

free -h
df -h .

# The published cap-five check reaches about 15 GiB in the Lean kernel.
if (( $(df --output=avail -k . | tail -1) > 42000000 )); then
    swap_file="$RUNNER_TEMP/ladder-classification.swap"
    if sudo fallocate -l 16G "$swap_file" && sudo chmod 600 "$swap_file" &&
        sudo mkswap "$swap_file" && sudo swapon "$swap_file"; then
        free -h
    else
        sudo rm -f "$swap_file"
        echo "Additional swap unavailable on this worker"
    fi
fi
