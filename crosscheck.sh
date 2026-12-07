#!/usr/bin/env bash
# Requires a built Physlib checkout containing the executable EA module.
# Set VECTORS_OUT to retain a copy of the exact inputs and CPU energies.
# Usage: [PHYSLIB_ROOT=...] [LATTICE_GLASS_ROOT=...] bash crosscheck.sh
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
physlib=${PHYSLIB_ROOT:-"$here/../physlib"}
glass=${LATTICE_GLASS_ROOT:-"$here/../lattice-glass"}
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -O2 -I"$glass/solid-final/models/ea" \
    "$here/ea_vectors.cpp" -o "$scratch/ea_vectors"
"$scratch/ea_vectors" > "$scratch/vectors.tsv"
(cd "$glass/solid-final/models/ea" && sha256sum ea_device_{core,kernels,storage}.hpp)
(cd "$scratch" && sha256sum vectors.tsv)
if [[ -n ${VECTORS_OUT:-} ]]; then cp -- "$scratch/vectors.tsv" "$VECTORS_OUT"; fi
(cd "$physlib" && lake env lean --run "$here/CheckVectors.lean" "$scratch/vectors.tsv")
