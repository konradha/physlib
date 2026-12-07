#!/usr/bin/env bash
# Regenerate unchanged native outputs, compare archived snapshots byte-for-byte,
# then replay the new Lean cache algorithms. --replay requires only Lean+oleans.
# --export DIR writes the two CPU archives without using Lean.
# Run: PHYSLIB_ROOT=/path/to/built/physlib bash check-cache-traces.sh
# With co-located checkouts, no other root settings are needed. Otherwise set
# LATTICE_GLASS_ROOT and LATTICE_EXPLORATION_ROOT; non-system Boost headers go
# in CPLUS_INCLUDE_PATH. See nh-inputs.sha256 and bm-inputs.sha256 for exact
# source bytes. CPU inputs: lattice-glass 753147d, alternate BM 2a0caa9.
#
# BM columns: case, mode (0 nonlocal/1 local), a, b, verdict (-2 initial,
# -1 redraw, 0 reject, 1 accept), tags, bytes. Last two are sorted, nonzero
# flatIndex:value lists; omitted entries are zero. P=10; x+15*(y+15*z).
# NH columns: L, K, case, a, b, local, drawHigh, flags, delta, energy, nAccept,
# bare types, raw uint16 words, initial packed uint8 input (otherwise "-").
# Both layouts use the same pairs and type array at each size: layout coverage,
# not twice the number of distinct proposals. Every positive delta uses the
# threshold {hi=1,lo=0}; high draws are 0 or 2, never a tie. No RNG stream is
# consumed, no thermal cutoff is asserted, and there is no CUDA comparison.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
physlib=${PHYSLIB_ROOT:-"$here/../physlib-caches"}
glass=${LATTICE_GLASS_ROOT:-"$here/../lattice-glass"}/solid-final
bm=${LATTICE_EXPLORATION_ROOT:-"$here/../lattice-exploration"}/native
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
out=$scratch
case ${1:-} in
  --export) [[ $# == 2 ]]; mkdir -p -- "$2"; out=$(cd -- "$2" && pwd) ;;
  --replay) [[ $# == 1 ]]; out=$here ;;
  '') [[ $# == 0 ]] ;;
  *) echo "usage: $0 [--export DIR | --replay]" >&2; exit 2 ;;
esac
if [[ ${1:-} != --replay ]]; then
  (cd "$glass" && sha256sum --check "$here/nh-inputs.sha256")
  (cd "$bm" && sha256sum --check "$here/bm-inputs.sha256")
  cxx=${CXX:-c++}
  "$cxx" --version
  "$cxx" -std=c++17 -O2 -I"$bm/common" "$here/cache_bm.cpp" -o "$scratch/bm"
  "$cxx" -std=c++17 -O2 -I"$glass/common" -I"$glass/cpu" "$here/cache_nh.cpp" -o "$scratch/nh"
  "$scratch/bm" > "$out/cache-bm15.tsv"
  "$scratch/nh" > "$out/cache-nh.tsv"
  (cd "$out" && sha256sum cache-bm15.tsv cache-nh.tsv)
  if [[ ${1:-} == --export ]]; then exit; fi
  cmp "$here/cache-bm15.tsv" "$out/cache-bm15.tsv"
  cmp "$here/cache-nh.tsv" "$out/cache-nh.tsv"
fi
(cd "$here" && sha256sum --check cache-traces.sha256)
cd "$physlib"
lake env lean --version
lake env lean --run "$here/CheckBMCacheTrace.lean" "$out/cache-bm15.tsv"
lake env lean --run "$here/CheckNHCacheTrace.lean" "$out/cache-nh.tsv"
