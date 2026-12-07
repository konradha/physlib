#!/usr/bin/env bash
# Read-only CPU inputs. Requires C++17 and the built glass/three-models checkout.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
phys=${PHYSLIB_ROOT:-"$here/../physlib-caches"}
ea=${LATTICE_GLASS_ROOT:-"$here/../lattice-glass"}/solid-final/models/ea
bm=${LATTICE_EXPLORATION_ROOT:-"$here/../lattice-exploration"}/native
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
(cd "$ea" && sha256sum --check <<'HASHES'
3a4bd8f114f6565ae0124c8ec3ca40b796830cfe03decbaf7976ae73a11aba1c  ea_device_core.hpp
451ca47251515a8c5c5b691de273350367deb140b3345a456fc6dfa72aefb4ad  ea_device_kernels.hpp
ff4772c975f481fe1bc146084721f725676e57f21395a6024cfc0a930caefb51  ea_device_storage.hpp
HASHES
)
(cd "$bm" && sha256sum --check "$here/bm-inputs.sha256")
cxx=${CXX:-c++}
"$cxx" -std=c++17 -O2 -I"$ea" "$here/ea_schedule.cpp" -o "$out/ea"
"$out/ea" > "$out/ea.txt"
"$cxx" -std=c++17 -O2 -I"$bm" "$here/bm15_vectors.cpp" -ldl -o "$out/bm"
"$cxx" -std=c++17 -O2 -fPIC -shared "$bm/cpu/bm.cpp" -o "$out/libbm.so"
"$out/bm" "$out/libbm.so" > /dev/null 2> "$out/bm.txt"
cmp "$here/bm15-clocks.txt" "$out/bm.txt"
cat "$out/bm.txt"
"$cxx" -std=c++17 -O2 -I"$bm" "$here/bm_clock.cpp" "$out/libbm.so" -o "$out/stopped"
"$out/stopped" 0 > "$out/nonlocal.txt"
"$out/stopped" 1 > "$out/local.txt"
cd "$phys"
lake env lean --run "$here/CheckSchedules.lean" "$out/ea.txt" "$out/bm.txt"
lake env lean --run "$here/CheckStoppedBM.lean" "$out/nonlocal.txt" "$out/local.txt"
