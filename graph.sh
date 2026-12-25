#!/bin/bash
set -euo pipefail
vm=$1 tools=$2 out=$3 manifest=$4
mkdir -p "$out"

max_jobs=${TUNA_JOBS:-$(nproc 2>/dev/null || echo 4)}
if (( max_jobs < 1 )); then max_jobs=1; fi

all_pkgs=()
declare -A ver_of=() src_of=() deps_of=() state_of=() pid_to_pkg=() depth_of=()

while read -r name version source deps; do
  [[ $name == core/* ]] || continue
  all_pkgs+=("$name")
  ver_of[$name]=$version
  src_of[$name]=$source
  deps_of[$name]=$deps
  state_of[$name]=pending
  depth_of[$name]=0
done < "$manifest"

# Schedule critical-path packages (longest downstream dependency chain) first
# so deep chains (e.g. proof_kernel -> prover -> tpf) never stall behind leaves.
for (( i = ${#all_pkgs[@]} - 1; i >= 0; i-- )); do
  name=${all_pkgs[$i]}
  d_cur=$(( depth_of[$name] + 1 ))
  deps=${deps_of[$name]}
  if [[ $deps != - ]]; then
    for dep in ${deps//,/ }; do
      if [[ -n ${depth_of[$dep]:-} ]] && (( d_cur > depth_of[$dep] )); then
        depth_of[$dep]=$d_cur
      fi
    done
  fi
done
sorted_pkgs=()
max_d=0
for name in "${all_pkgs[@]}"; do
  (( depth_of[$name] > max_d )) && max_d=${depth_of[$name]}
done
for (( d = max_d; d >= 0; d-- )); do
  for name in "${all_pkgs[@]}"; do
    (( depth_of[$name] == d )) && sorted_pkgs+=("$name")
  done
done
all_pkgs=("${sorted_pkgs[@]}")

total=${#all_pkgs[@]}
done_cnt=0
running=0

cleanup() {
  local p
  for p in "${!pid_to_pkg[@]}"; do
    kill "$p" 2>/dev/null || true
  done
}
trap cleanup ERR INT TERM

deps_ready() {
  local deps=${deps_of[$1]} d
  [[ $deps == - ]] && return 0
  for d in ${deps//,/ }; do
    if [[ ${state_of[$d]:-} == done ]]; then
      continue
    elif [[ -z ${state_of[$d]:-} && -f $out/${d//\//_}.tpack ]]; then
      continue
    else
      return 1
    fi
  done
  return 0
}

while (( done_cnt < total )); do
  for name in "${all_pkgs[@]}"; do
    (( running < max_jobs )) || break
    [[ ${state_of[$name]} == pending ]] || continue
    deps_ready "$name" || continue
    echo "Packing $name"
    args=()
    if [[ ${deps_of[$name]} != - ]]; then
      for dep in ${deps_of[$name]//,/ }; do
        args+=(--dep "$out/${dep//\//_}.tpack")
      done
    fi
    state_of[$name]=running
    env -i TCVM_SELFHOST_FUEL=100000000000 "$vm" pack --toolchain "$tools" --no-stdlib \
      "${args[@]}" "$name" "${ver_of[$name]}" "${src_of[$name]}" "$out/${name//\//_}.tpack" >/dev/null &
    pid_to_pkg[$!]=$name
    running=$((running + 1))
  done

  if (( running == 0 )); then
    echo "graph.sh: unsatisfied or cyclic dependency in $manifest" >&2
    exit 1
  fi

  finished_pid=""
  if wait -n -p finished_pid; then
    rc=0
  else
    rc=$?
  fi
  pkg=${pid_to_pkg[$finished_pid]}
  unset 'pid_to_pkg[$finished_pid]'
  running=$((running - 1))
  if (( rc != 0 )); then
    echo "graph.sh: failed packing $pkg (exit $rc)" >&2
    cleanup
    wait 2>/dev/null || true
    exit "$rc"
  fi
  state_of[$pkg]=done
  done_cnt=$((done_cnt + 1))
done
