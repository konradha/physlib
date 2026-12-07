# Model fixtures: what was compared

All indices are zero-based, with `i = x + L*(y + L*z)`. These finite comparisons test integer observables and move decisions, not equilibrium sampling, cache maintenance over arbitrary trajectories, floating-point cutoffs or mixing. The C++ headers and source trees were not edited.

| Model and source | Inputs | Result |
|---|---|---|
| NH, designated `lattice-glass/solid-final` | At **each** of L=3,4: 128 randomized configurations and 7 probes | All 270 pre/post pairs agree on full energy and post-minus-pre affected-set delta. Both L=4 CPU cache layouts agree on all unlike probes; all 135 L=4 deltas (including holds) agree with the Lean cache. |
| BM, **alternate** `lattice-exploration/native` CPU | 128 tagged L=15 inputs, P=10, eight targeted moves translated/reflected/rotated across the torus | Lean species and packing checks agree with all rows; 48 accepts, 48 counted rejections, 32 redraws. Raw/eligible/accepted counters and terminal tags also agree in four separate native P=1010 sweep comparisons. |
| BM, **independent mathematical reference, not CPU** | 128 randomized legal tagged packings at each of L=3 (P=10) and L=4 (P=20) | All 256 rows agree, including 45 and 48 illegal post-swap packings respectively. |

**NH.** `nh_vectors.cpp` calls unchanged `Lattice::init` and `Lattice::energy` (`common/lattice.hpp:88–93,111–130`); it rebuilds packed occupancy masks from site species before measuring the post-swap energy. `Fast<true>::delta` and `Fast<false>::delta` (`cpu/fast.hpp:123–146`) supply and cross-check cached unlike-species outputs. `Fast::attempt` supplies the hold when species coincide. The fixed seed is `0x4e485f56454354 + L` (SplitMix64). Random probes are stratified, **not trajectory draws**: half neighboring, half arbitrary unlike-site pairs; at L=4 these include 84 hops and 44 occupied exchanges. Additional probes force adjacency, shared neighbor, far hop, occupied species exchange across a seam, like species, self, and two vacancies. `CheckNH.lean` calls `NishikawaHukushima.energy`, `affectedDelta`, and `cachedSwapDelta` on the shipped cubic site type. At L=3 it intentionally checks one cached value: the two-type-1 triangle with `0 → 1` alongside occupied `2` gives full energy `8 → 8`, affected Δ `0`, **CPU and Lean cached Δ `+2`**. This is outside the driver’s L≥4 domain, not a simulator trajectory failure.

`nh-cpu.tsv` columns: side, case, class, a, b, local flag, counts n₁/n₂, x-fastest species string, CPU full energies before/after, CPU cached/hold delta (`-` = not requested). Counts of each species are checked before and after each swap.

**BM.** The immutable `native/common/bm.hpp:18–21,35–40,53–80,101–122` binds both `bm::neighbor` and `detail::adjacent` to **L=15**. Although the underlying EA neighbor routine takes a side length, neither the BM sampler nor `native/tests/bm_exact.cpp` accepts one. `bm15_vectors.cpp` calls `bm::unpack/eligible/allowed/apply`, compares all tags and cached cells after accepted moves, and calls the alternate test’s unchanged **whole post-swap** `violations` oracle (§43–75). For four sweeps it also compares the exported native C ABI (`bm_open/step/read`) with `bm_exact.cpp`’s independent candidate-by-candidate replay (seed `0x49fe3f90deb525cb`, IDs `0xf0043001` and `37`, checkpoint cursors from `layered`). See `bm15-clocks.txt` for each sweep’s clock increments; all counted exactly P eligible attempts, raw increments ranged from 2093 to 3434. The small reference instead constructs legal packings and recomputes every occupied site's post-swap degree directly in Python (seed `0x424d5f534d414c4c + L`). It imports no simulator code.

`bm15-alt-cpu.tsv` and `bm-small-reference.tsv` columns: side, case, mode (`0` nonlocal/`1` local), a, b, sites of tags `1,…,P` in tag order, tag species in the same order, whole post-swap violation count, and verdict (`−1` redraw/`0` counted rejection/`1` accept). Initial packings are legal, and implicit tag `0` fills all other sites. `CheckBM.lean` invokes the actual `BiroliMezard.speciesOfTag` and `allowedAt` on **every occupied site** before and after the hypothetical swap; vacancies are unconstrained. Its verdict adapter distinguishes move eligibility from legality; the Lean trajectory kernel is not executed. No L=3,4 BM CPU agreement or tagged trajectory law is claimed.

The separate [stencil experiment](STENCIL-CHECK.md) does obtain CPU **constraint** verdicts for these two origin sizes by transplanting their neighborhoods to the unchanged size-15 unpacker. It does not turn them into native small-side trajectory fixtures.

## Reproduction

Run in the evidence directory, with built Physlib modules `NishikawaHukushimaCache` and `BiroliMezard` and the matching `lake` on PATH:

```sh
export PHYSLIB_ROOT=/path/to/physlib LATTICE_GLASS_ROOT=/path/to/lattice-glass
export LATTICE_EXPLORATION_ROOT=/path/to/lattice-exploration
# Required only if the compiler cannot find Boost.Multiprecision in system headers.
# For the recorded run: CPLUS_INCLUDE_PATH=/tmp/clean-solid-build-deps/usr/include
export CPLUS_INCLUDE_PATH=/path/to/boost/include${CPLUS_INCLUDE_PATH:+:$CPLUS_INCLUDE_PATH}
bash check-glass-vectors.sh                # regenerate, byte-compare, replay both Lean checks
bash check-glass-vectors.sh --replay       # archives + Lean only; no C++/Boost required
bash check-glass-vectors.sh --export DIR   # export without Lean, keeping exact arrays and CPU outputs
```

Recorded tools: GCC 13.3.0, Boost headers 1.83, Python 3.12.3, Lean 4.36.0 on Linux. `nh-inputs.sha256` pins the used headers at designated `753147d80feed6e37eb2f9377659eae9adf09beb`; `bm-inputs.sha256` pins the six alternate source files byte-identical to `2a0caa993d35020366d0771c5a20adae75c7b881` (actual checkout HEAD `972b01fe83de2c74d45f44d0e2a5300532166e60`). `glass-vectors.sha256` pins the archives and the clock log. `glass-vectors-check.log` contains the exact successful run, including the compiler warning in the unchanged alternate test harness. The separate prior EA comparison remains documented in `REPORT.md` and replayable with `crosscheck.sh`.
