#!/bin/bash
set -euo pipefail
vm=$1 dir=$2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

pids=()
idx=0
while read -r name _; do
  [[ $name == core/* ]] || continue
  file=${name//\//_}.tpack
  (
    result=$(env -i "$vm" verify "$dir/$file")
    [[ $result == "ok $name "* ]]
    printf '%s %s\n' "$file" "${result##* }" > "$tmp/$idx"
  ) &
  pids+=("$!")
  idx=$((idx + 1))
done < libraries.manifest

for pid in "${pids[@]}"; do
  wait "$pid"
done

for (( i = 0; i < idx; i++ )); do
  cat "$tmp/$i"
done
