#!/usr/bin/env bash
# Default: regenerate with unchanged alternate C++ headers, check against the archive,
# then compare Lean against the regenerated data. --replay needs no C++ source.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
physlib=${PHYSLIB_ROOT:-"$here/../physlib-models"}
native=${LATTICE_EXPLORATION_ROOT:-"$here/../lattice-exploration"}/native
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
  (cd "$native" && grep '  common/' "$here/bm-inputs.sha256" | sha256sum --check)
  (cd "$here" && grep '  bm-small-reference.tsv$' glass-vectors.sha256 | sha256sum --check)
  cxx=${CXX:-c++}
  "$cxx" --version
  "$cxx" -std=c++17 -O2 -Wall -Wextra -pedantic -I"$native" "$here/bm_stencil_vectors.cpp" -o "$scratch/stars"
  "$scratch/stars" < "$here/bm-small-reference.tsv" > "$out/bm-stencils.tsv"
  sha256sum "$out/bm-stencils.tsv"
  if [[ ${1:-} == --export ]]; then exit; fi
  cmp -- "$here/bm-stencils.tsv" "$out/bm-stencils.tsv"
fi
cd "$physlib"
lake env lean --version
lake env lean --run "$here/CheckBMStencils.lean" "$out/bm-stencils.tsv"
