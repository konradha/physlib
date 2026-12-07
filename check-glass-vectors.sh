#!/usr/bin/env bash
# Default: regenerate both CPU exports and the independent small BM reference,
# compare byte-for-byte against the archives, and replay using built Lean modules.
# --export DIR: export only. --replay: read the archives without CPU dependencies.
# All compiler outputs live in a scratch directory; source trees stay untouched.
# Requirements: C++17 + Boost headers (set CPLUS_INCLUDE_PATH for non-system
# installs), Python 3, Linux libdl, Lean 4.36 and an already built Physlib.
# Sources: lattice-glass 753147d, alternate lattice-exploration 2a0caa9.
# Fingerprints below pin the actual bytes even on later checkouts with the same files.
# Only EA's neighbor function takes L in the alternate; bm::neighbor,
# bm::detail::adjacent, candidate, allowed, apply and unpack use bm::L = 15.
# Small-side BM files are mathematical fixtures, never alternate CPU outputs.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
physlib=${PHYSLIB_ROOT:-"$here/../physlib-models"}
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
  python3 --version
  "$cxx" -std=c++17 -O2 -I"$glass/common" -I"$glass/cpu" "$here/nh_vectors.cpp" -o "$scratch/nh"
  "$cxx" -std=c++17 -O2 -fPIC -shared "$bm/cpu/bm.cpp" -o "$scratch/libbm.so"
  "$cxx" -std=c++17 -O2 -I"$bm" "$here/bm15_vectors.cpp" -ldl -o "$scratch/bm15"
  "$scratch/nh" > "$out/nh-cpu.tsv"
  "$scratch/bm15" "$scratch/libbm.so" > "$out/bm15-alt-cpu.tsv" 2> "$out/bm15-clocks.txt"
  python3 "$here/bm_small_reference.py" > "$out/bm-small-reference.tsv"
  (cd "$out" && sha256sum nh-cpu.tsv bm15-alt-cpu.tsv bm15-clocks.txt bm-small-reference.tsv)
  if [[ ${1:-} == --export ]]; then exit; fi
  for file in nh-cpu.tsv bm15-alt-cpu.tsv bm15-clocks.txt bm-small-reference.tsv; do
    cmp "$here/$file" "$out/$file"
  done
fi
(cd "$here" && sha256sum --check glass-vectors.sha256)
cd "$physlib"
lake env lean --version
lake env lean --run "$here/CheckNH.lean" "$out/nh-cpu.tsv"
lake env lean --run "$here/CheckBM.lean" "$out/bm15-alt-cpu.tsv" "$out/bm-small-reference.tsv"
