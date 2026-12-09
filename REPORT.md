# Finite lattice models: author’s review dossier

Upstream baseline: `leanprover-community/physlib@d0fd66544a9d230412656f15c2f90395c37bba67`; fork `konradha/physlib`. This dossier and validation harness are outside the upstream PRs.

**Start here: [the three-model implementation](https://github.com/konradha/physlib/tree/glass/three-models).** This fork branch is for running and reviewing the complete models together, **not** a proposed ≤200-line upstream PR. The four smaller foundation branches below remain unchanged. No upstream submission is open. The evidence lives on `glass/review-notes`, not in Physlib.

**Implementation continuation (not an upstream submission).** The author lifted the Zulip pause. The three specifications below remain the contract. For BM we identify the alternate `lattice-exploration` sampler explicitly, not as the missing `solid-final` implementation. Use the fixed-inventory species state for the paper; distinguish species observations from uniquely tagged trajectories. For NH use the designated raw-attempt clock, not the unlike-conditioned clock. For EA and NH, prove exact-real acceptance only, not the false rounded-word stationarity claim. Verification must separate the paper Hamiltonian, the implemented move clock, and the domain on which a fast local calculation is correct. The implementation sequence is common finite counting and site transpositions; each model and its energy/constraints; then actual proposal, energy-difference and equilibrium results. No Phase 2, upstream PRs, or reviewer communications.

### What changed after the schedule proofs

The [refinement branch](https://github.com/konradha/physlib/tree/glass/refine-models) changes **where** the argument is made, not which moves the models allow. Relative to `ec5e86daf8`, the 17 changed library files add 244 lines and remove 339: **95 fewer lines**. No simulator source or input vector changed.

* **NH: one formula, two sources of data.** `hopCost` takes the functions that read species, counts and potentials. The mathematical evaluator supplies counts from the configuration; the packed evaluator reads the words that the previous step actually wrote. `swapCost` orients the hop so its source is occupied, or selects the occupied–occupied exchange. A far hop never needs the common-neighbor count. Crucially, the oracle is **not** another call to `hopCost`: `wordDelta_rebuild` still equates the result to the difference of two full Hamiltonians. The two scatter loops now use the same modular-sum argument without removing the sequential writes. Net: 76 fewer NH lines.
* **EA: a schedule is an ordered list, not a set of commuting updates.** `Kernel.sequence` runs the head first. For schedules `xs` then `ys`, `sequence_append` puts the kernel for `ys` on the **left** of composition. Markovness and invariance are proved once; EA supplies the sites, slot pairs or sweep counters in their actual order. The original recursive `exchangeRun` still computes its next phase by reflexivity. `exchangeRun_eq_sequence` identifies it with the list of consecutive counters, so it too inherits the shared proof. The 21 extra lines of generic kernel code remove 16 EA lines; the benefit here is one proof of scheduling order, not a shorter parity predicate.
* **BM: read the verdict once.** A raw proposal has three outcomes: redraw, counted rejection, accepted swap. `applyDecision` changes tags and bytes only for the last; `consumeBudget` charges the latter two; `eligibleCount` reads the same verdict instead of evaluating legality again to advance its state. The proof that forgetting tags commutes with a whole sweep now lifts the one-step projection by induction. Net: 24 fewer BM lines.

[Exact current statements and axiom output](REFINEMENT-AXIOMS.md) · [CPU energy and constraint checks](audit/refinement/model-vectors.log) · [packed-word traces](audit/refinement/caches.log) · [EA and BM clock traces](audit/refinement/schedules.log). The NH triangle at `L=3` and the distinction between ideal Metropolis probabilities and rounded machine-word cutoffs remain explicit limits, not exceptions hidden by the abstraction.

The four review diffs, in order, are [EA scheduling](https://github.com/konradha/physlib/commit/bc6ae2df45), [BM decisions](https://github.com/konradha/physlib/commit/5ef1a0dc92), [NH cost](https://github.com/konradha/physlib/commit/846d1c29ba) and [NH packed updates](https://github.com/konradha/physlib/commit/419e6f6e02). The proof audit at the last tip covers **182 explicit public lemmas and 199 audited declarations in 35 modules**. No new axiom or proof placeholder.

The [interface check](audit/refinement/interfaces.log) preserves the types, explicit/implicit modes, and callable argument names of all **473** [baseline declarations](audit/refinement/old-interface.tsv) checked. This excludes private names, compiler-generated pattern matches and their defining equations; it includes constructors and recursors. In `siteSequence`, the previously positional-only list can now also be supplied by name. No change to a theorem's assumptions was needed.

Each of the four cumulative tips built with `lake build -KCI --iofail`. The final Physlib, PhyslibAlpha and QuantumInfo builds, documentation check and style check passed. The [full linter log](audit/refinement/lint-all.log) passes the Physlib and QuantumInfo proof linters; its optional final transitive-import stage still reports exactly the same 13 files and imports as untouched upstream.

To check compatibility independently, build both source worktrees with the pinned Lean and `lake build -KCI`. Set `OLD`, `NEW` and `EVIDENCE` to their absolute paths (old source at `ec5e86daf8`, new source, and this dossier). The manifest is generated in the old environment so that deleting a public statement in the new one cannot silently remove it from the test.

```bash
export BASELINE_OLEANS="$OLD/.lake/build/lib/lean" MODEL_MANIFEST="$(mktemp)"
export MODEL_MODULES="$(sed -n 's/^## `\([^`]*\)`$/\1/p' "$EVIDENCE/SCHEDULE-AXIOMS.md")"
(cd "$OLD" && EXPORT_MODEL_INTERFACE=1 lake env lean "$EVIDENCE/CompareInterfaces.lean") &&
  (cd "$NEW" && lake env lean "$EVIDENCE/CompareInterfaces.lean")
rm -f -- "$MODEL_MANIFEST"
```

### Results by model

| Model | What Lean proves | Boundary |
|---|---|---|
| Edwards–Anderson | For fixed bonds the exact flip cost is both `2 sᵢ hᵢ` and `12 − 4u`. On an even torus the ideal parallel color updates preserve the canonical law. `ladderRun_invariant` preserves the full product law through local sweeps **and** the actual alternating slot schedule, from any completed-sweep counter. | The flip formula includes parallel bonds at `L=2`, not self-bonds at `L=1`. Independent ideal draws are not a claim about correlated lanes, seeded outputs, or quantized thresholds. |
| Biroli–Mézard t154 | In either mode, `sweeps * P` eligible attempts preserve the uniform legal tagged and species measures. Forgetting the tags commutes with the entire sweep. From a successful unpack, `consume_t154_spec` identifies the exact number of counted attempts on the consumed raw prefix and agrees with full reference replay (`L≥4`). | Nonlocal proposals redraw *until unlike*, not until legal. Local attempts redraw vacant sources, but reject occupied destinations. The alternate native backend is fixed at `L=15`. No irreducibility claim. |
| Nishikawa–Hukushima | For `L≥4`, `replay_seed` starts before the mask pass and proves that a trajectory using the fast delta and sequential packed writes has exactly the reference species, cache words and running energy after any prefix, for both layouts. Separately, the ideal local and nonlocal kernels preserve the fixed-composition canonical law. | At `L=3` one cached hop returns `+2` instead of `0`. The replay compares the same acceptance decision on both sides; it does not certify RNG streams or floating-point threshold construction. |

**Why two proposal APIs?** `UniformProposal` draws a label from a fixed finite set and applies an involution. That covers EA flips and NH transpositions. `ConditionalProposal` divides by the size of the *current eligible pool*. BM proves those sizes equal at fixed inventory, then pairs every off-diagonal choice with its reverse. Rejected eligible proposals keep their mass. Reusing the first API without this argument would silently change the chain.

**How to review.** Start with `EdwardsAnderson.sequence_eq_parallel`, `CanonicalEnsemble.ReplicaExchange.invariant_ladder`, `BiroliMezard.cachedAllowed_iff`, `BiroliMezard.map_taggedKernel`, and `NishikawaHukushima.guardedSwapDelta_eq_affectedDelta`. Compare the hypotheses with the code excerpts below. `CanonicalEnsemble.ofFiniteEnergy` and `FixedInventory.swap` are the shared ensemble constructor and inventory-preserving update; there is no separate glass-model probability distribution.

**Executable evidence.** EA: 262 exact C++ energies. NH: 135 pre/post comparisons **per side** at `L=3,4`; the `L=3` triangle discrepancy is expected and reproduced. BM: 128 literal `L=15` CPU fixtures, four tagged CPU/oracle sweeps, plus independent small-lattice fixtures. As an additional cross-check the **unchanged** `L=15` unpacker checks transplanted neighbor stars from `L=3,4`: **11,648 site verdicts and 256 whole packings agree**. These are CPU checks of the local constraint, not small-lattice production runs. See [CPU comparisons](MODEL-VECTORS.md) and [stencil protocol](STENCIL-CHECK.md).

**Negative results you can run.** [`RoundedAcceptance.lean`](RoundedAcceptance.lean) connects an actual fixed-site EA orbit to a two-state chain; exact-floor word thresholds can make an uphill transition impossible while the ideal canonical probability of the defect remains positive. [`NHTriangle.lean`](NHTriangle.lean) proves the `8 → 8` counterexample using the shipped NH definitions. Neither result suggests that a supported production trajectory fails to equilibrate.

**Review history, not PR submissions.** The integration branch starts from the checked exact Metropolis branch, then adds four commits: [shared finite choices and inventory](https://github.com/konradha/physlib/commit/5d0129cac7), [EA and replica exchange](https://github.com/konradha/physlib/commit/9ed6af6cbb), [NH energy, moves and distance guard](https://github.com/konradha/physlib/commit/3c6a323a30), and [BM, tagged moves and cached legality](https://github.com/konradha/physlib/commit/2cac40f635). The detailed proofs are not four ≤200-line changes. Do not send the combined diff upstream as if it met the original PR-size rule. Maintainers can review the small foundation branches first without adopting either simulator's data layout.

The [Lean statements and axiom output](MODEL-AXIOMS.md) and [external witness audit](MODEL-WITNESS-AXIOMS.md) are integral annexes to this report. For possible `theorem` exemptions, propose `checkerboardSweep_invariant`, `taggedKernel_invariant` and `guardedSwapDelta_eq_affectedDelta`: these are the results that identify the paper dynamics or the fast evaluator, not plumbing. The source declares them as `lemma`.

**Previous integration tip: `2cac40f635`.** Its [audit](MODEL-AXIOMS.md) covered 95 explicit public lemmas in 23 modules (106 declarations), with four external witnesses audited separately. Its [lint run](audit/three-models/final-lint-all.log) found the same 13 inherited transitive-import failures as pristine upstream. The cache continuation is recorded below.

### Cache-maintenance specification (before proof)

* **BM**, alternate `native/common/bm.hpp:47–81,101–123`: after successful validation of a tagged packing, the low two bits of each byte equal the tag species and the remaining bits equal the number of occupied neighbors. An occupied–occupied exchange swaps the species bits and both tags, without changing counts. A hop also subtracts four at each neighbor of the source and adds four at each neighbor of the destination; sites in both shells receive both updates. Rejected and redrawn candidates must leave both arrays unchanged.
* **NH**, designated `solid-final/cpu/fast.hpp:13–20,42–122,148–160`: the low five bits encode `type+4*m`. For `K=false` the upper bits encode `32+S`; for `K=true` they encode `64+S+base(type,m)`, where `S` sums the six neighboring charges. A species exchange leaves occupancy fixed but changes both endpoint charges. A hop merges duplicate owners from both shells, updates each owner's count/base once, and scatters the owner's charge change to each neighbor. The observable cached energy is advanced only on acceptance. Compare decoded words with a fresh reconstruction after every step, for both layouts. The initial site's masked occupancy must be consistent with its species field.
* **Trace contract:** for any finite sequence of proposals and acceptance decisions obeying the commit preconditions, initialization followed by the implemented updates must represent the same final configuration as replaying the mathematical swaps. This deterministic statement does not assume ideal random numbers or imply stationarity of rounded sampling. A theorem about aggregate scatters must be distinguished from verification of source-language memory safety, compiler behavior, and CUDA execution.

### Why the incremental updates are correct

The test is not “are these words a possible cache?” It is “can we take the *next step* from these words and get the same answer as the slow reference?” The trace proofs use the fast code's previous output as its next input. They never repair the table between moves.

* **BM — one byte, two meanings.** The bottom two bits name the species. Moving a particle changes the count field by four at each neighbor. When both endpoints own the same neighbor, it gets both writes, not just one. `apply_rebuild` proves this using 8-bit arithmetic for `L≥3`. `decision_rebuild` needs `L≥4` for the fast legality test; it distinguishes redraw, counted rejection and acceptance. `replay_unpack` composes the two results. `replay_tag_count` says no ID is lost or duplicated, including on an occupied–occupied exchange. Start with a legal inventory; the proof does not certify the input validator or how the packing was generated.
* **NH — merge first, scatter second.** A hop can reach the same owner from both endpoints. Adding the two count changes *before* evaluating the owner's nonlinear energy term matters. `Owner.gather` keeps at most 14 distinct owners. The first loop updates each owner's word and saves its charge change; the second loop sends those saved changes to neighbors. `commitInPlace_eq` proves the ordered writes agree with summing all increments, even when destinations overlap. `commitInPlace_rebuild` then identifies that sum with full reconstruction. These two maintenance results need distinct endpoints but no `L≥4` hypothesis. That restriction enters when the simulation *reads* the fast energy delta.
* **What a trajectory proves.** In `replay_seed`, start with any valid NH species row. The site traversal constructs the occupancy mask; the constructor reads its popcount. Supply any finite list of local or nonlocal proposals and any per-draw decision as a function of the integer cost. The fast and slow trajectories agree, including after rejections. For the packaged sides `L≤21`, `energy_driver_bounds` gives `0 ≤ H ≤ 231525`, within signed 32-bit range. Neither this bound nor trajectory agreement shows that a rounded threshold samples a real-valued Gibbs law exactly. No theorem here models a C++ pointer, compiler, or CUDA kernel.

**Review order (fork only):** [BM bytes and raw decisions](https://github.com/konradha/physlib/commit/91aba05fd0), [NH seed bytes and word layout](https://github.com/konradha/physlib/commit/def3d8bf6e), [owner gathering and additive updates](https://github.com/konradha/physlib/commit/d4d8366f88), [ordered writes and trajectory](https://github.com/konradha/physlib/commit/1ce356c46f). These are implementation-specific proofs on the integration branch, not four small upstream PRs. For theorem exemptions, prefer the two user-facing results `BiroliMezard.Cache.replay_unpack` and `NishikawaHukushima.replay_seed`; the source uses `lemma`.

**Independent CPU check.** The harness reads the actual cache arrays from unmodified C++ headers and compares each complete table with both the maintained Lean table and a fresh reconstruction. The initial state is checkpoint zero; holds, rejections and redraws are retained. The NH runs use explicit thresholds and non-tied draws, not a random trajectory.

| Backend | Compared | Result |
|---|---|---|
| BM, alternate `L=15` | 12 raw candidates: 7 accepted, 2 counted rejections, 3 redraws. At each of 13 checkpoints, all 3,375 bytes and all 3,375 tags. | No mismatch. |
| NH, `L=4,5`, both layouts | 12 proposals per side replayed in both layouts: 48 calls, 52 checkpoints, 4,914 raw words. Each trace includes 4 accepted hops, 3 accepted occupied exchanges, 2 uphill rejections, and 3 holds. | No mismatch in words, flags, delta, acceptance count or running energy. |

[Per-step CPU output](cache-trace-check.log) · [reproduction script and pinned source hashes](check-cache-traces.sh) · [exact Lean statements and `#print axioms` output](CACHE-AXIOMS.md). The full integration audit now covers **155 explicit public lemmas, 166 declarations, 31 modules**. No forbidden token or dependency outside `propext`, `Classical.choice`, and `Quot.sound`.

**Verification at `1ce356c46f`.** The [integrated build](audit/cache-maintenance/build.log), [PhyslibAlpha and QuantumInfo build](audit/cache-maintenance/build-alpha.log), [module documentation](audit/cache-maintenance/module_doc_lint.log), [committed-file style](audit/cache-maintenance/committed-style.log) and auxiliary checks passed. The [full linter log](audit/cache-maintenance/lint-all.log) passes the Physlib and QuantumInfo proof linters. Its transitive-import stage is **not green**: the diagnostics are byte-for-byte identical to the 13 from [pristine upstream](audit/upstream-lint-all.log). No exemption was added.

### Production clock specification (before proof)

* **BM:** `native/cpu/bm.cpp:38–59,71–77` in the alternate sampler computes `sweeps * P`, where `P` is the number of particle tags, not the box volume. On each raw candidate the cursor advances. A redraw does not decrement `left`; an eligible rejection or acceptance decrements it once. Thus in either fixed mode a successful call has exactly `sweeps * P` counted attempts. Under independent uniform raw proposals the counted candidate is uniformly distributed on the current nonempty eligible set. Do not equate this clock with a fixed number of raw RNG draws or assert termination for every deterministic tape.
* **EA:** `models/ea/ea_device.cu:154–156` supplies the absolute completed-sweep counter, including after a restart. In `ea_device_kernels.hpp:45–59,83–88,92–107`, the lower slots within each ladder are `p + 2*j`, with `p = sweep % 2` and `j < (K-p)/2`; each is paired with its successor. CPU tests the upper slot `t>0 && ((t-1)&1)==p`. No wraparound: `K=2` has an empty odd phase. Each pair exchanges spins between fixed temperatures of the same disorder and family according to `ea_device_core.hpp:109–124`. Prove invariance for the ordered exchange phases and any finite run starting at the supplied counter; distinguish ideal independent Metropolis decisions from the source's rounded cutoffs. The object of this result is the exchange schedule, not a proof of independence between disorder lanes.
* **One ideal EA ladder sweep:** in a single family and fixed disorder sample, first update each slot with its own temperature's color-0 then color-1 kernel and independent slot draws; next apply the absolute counter's exchange phase. The GPU orders these stages explicitly. The CPU performs a pair's exchange as soon as both slots have been updated; later slot-local updates touch neither member of that pair. The product law is over spin configurations, not the historical identities of replicas.

### Production schedules: what the proofs buy

**BM has three counters, not one.** A proposal with an empty source in local mode advances the raw cursor only. A proposal from a particle into an occupied neighbor advances the raw and eligible clocks, but moves nothing. A legal hop advances all three clocks. `Cache.consumeBudget` implements that distinction; if the tape ends, `consumeBudget_eq_none_iff` says exactly when the requested budget remains unpaid. In probability terms, sum over zero, one, two, … ineligible raw draws before the counted attempt. `ConditionalProposal.kernel_singleton_eq_firstHits` proves that this sum of independent finite-prefix probabilities gives the existing conditional kernel, **not** a kernel conditioned on acceptance. At fixed inventory `P` is constant, so a call is a fixed power of that kernel. No probability law for Philox or overflow is needed for the finite-tape result.

**EA keeps the temperatures still and changes which neighbors can trade.** At `K=5`, the even phase proposes `(0,1),(2,3)`; the odd phase proposes `(1,2),(3,4)`. A pair never wraps across a ladder boundary. `exchangePairs_upper_iff` identifies the GPU indexing with the CPU's bit test, and `exchangePrefix_inputs` proves that earlier writes cannot change either input to a later decision, for any pair-local test. `slotSweeps_invariant` uses independence only where it is intended: updating the slots of *one* ideal ladder at their individual temperatures. Composing with `exchangePhase_invariant` gives `ladderRun_invariant`, including restarts and zero sweeps. Invariance of this ordered run is not reversibility of the run, nor stationarity for a machine-word cutoff.

**Review stack** (patches relative to the preceding row, starting from the previous integration tip `1ce356c46f`). The branches are for review on the fork; no upstream PR has been opened.

| Branch | Review against | Main result |
|---|---|---|
| [`glass/schedule-first-eligible`](https://github.com/konradha/physlib/tree/glass/schedule-first-eligible) | `1ce356c46f` | Sum out the redraw waiting time; share `Kernel.Invariant.pow` between NH and BM. |
| [`glass/schedule-bm-clock`](https://github.com/konradha/physlib/tree/glass/schedule-bm-clock) | `glass/schedule-first-eligible` | Count particles, not sites; preserve both laws; stop raw replay at the budget. |
| [`glass/schedule-ea-exchange`](https://github.com/konradha/physlib/tree/glass/schedule-ea-exchange) | `glass/schedule-bm-clock` | The adjacent matching, its disjointness, and invariance of consecutive exchange phases. |
| [`glass/schedule-ea-ladder`](https://github.com/konradha/physlib/tree/glass/schedule-ea-ladder) | `glass/schedule-ea-exchange` | Compose the slot checkerboards with the selected exchange phase on the same ladder. |

For theorem exemptions, prefer the user-facing `taggedSweepKernel_invariant` and `ladderRun_invariant`; both are declared as `lemma`. The [statement and axiom annex](SCHEDULE-AXIOMS.md) gives the exact types rather than silently dropping their finite-state, inventory or even-side hypotheses. The [native comparison](audit/schedules/cpu.log) comes from [`bash check-schedules.sh`](check-schedules.sh). For EA it reads attempt counters from `cpu_sweep` itself; it does not reimplement the parity predicate as the oracle. For BM it opens the unmodified C ABI, records final tags and counters, and regenerates *only the raw proposals* from the absolute cursor for Lean. No C++ acceptance verdict is used to drive the Lean replay.

**Observed CPU results.** At `L=15`, `P=10`, both fixed modes started with absolute raw cursor 471 and accepted counter 29. Nonlocal consumed 1,469 raw proposals for 10 counted swaps; local consumed 4,185 raw proposals for 10 counted attempts, only **six** of which moved a tag. Both stopped exactly before the next actual raw proposal and reproduced all 3,375 final tags. On the four `P=1010` checks in `bm15_vectors.cpp`, each mode counted precisely 1,010 attempts despite different raw and accepted counts. For EA, both parities at all `K=2,…,256` matched: 510 CPU phases and 32,640 attempted pairs per family/lane. Counters `2³²+1` and `2³²+2` exercise absolute-counter parity independent of initialization. These are isolated scheduling tests, not measurements of equilibrium or a checkpoint deserialization test.

**Verified integration tip: [`ec5e86daf8`](https://github.com/konradha/physlib/commit/ec5e86daf8).** The [build](audit/schedules/built-commit.log) and [committed-file style check](audit/schedules/committed-style.log) passed. The [full linter](audit/schedules/lint-all.log) passed the Physlib and QuantumInfo proof checks; its only diagnostics are the same 13 inherited transitive-import failures. The [complete axiom audit](SCHEDULE-AXIOMS.md) covers 177 explicit public lemmas and 193 declarations across 35 modules. The main statements and axiom output were also checked on the actual four branch commits: [first draws](audit/schedules/unit-1/axioms.log), [BM clock](audit/schedules/unit-2/axioms.log), [EA pairs](audit/schedules/unit-3/axioms.log), [full EA ladder](audit/schedules/unit-4/axioms.log).

The intermediate branch tips also built and passed the style, module-doc and proof linters in isolated checkouts. Their full lint logs each show exactly the inherited import list: [unit 1](audit/schedules/unit-1/lint-all.log), [unit 2](audit/schedules/unit-2/lint-all.log), [unit 3](audit/schedules/unit-3/lint-all.log). Unit 4 is the integration tip above.

### Original foundation review units

| Review unit | Branch on `konradha/physlib` | Review against | Commit | Added lines |
|---|---|---|---|---:|
| 1. Follow a signed bond across a seam | `glass/periodic-cubic` | upstream baseline | [`62a859eb9f`](https://github.com/konradha/physlib/commit/62a859eb9f) | 113 |
| 2. Turn finite flux balance into invariance of Physlib's canonical measure | `glass/finite-detailed-balance` | upstream baseline | [`3187a770e8`](https://github.com/konradha/physlib/commit/3187a770e8) | 183 |
| 3. Account for rejections in exact Metropolis | `glass/exact-metropolis` | unit 2 | [`994ad73097`](https://github.com/konradha/physlib/commit/994ad73097) | 118 |
| 4. Evaluate the EA energy for fixed disorder | `glass/edwards-anderson` | unit 1 | [`c9b2711f57`](https://github.com/konradha/physlib/commit/c9b2711f57) | 86 |

**Reproduce the CPU comparison.** Check out unit 4, build `Physlib.CondensedMatter.LatticeModels.EdwardsAnderson`, then run `PHYSLIB_ROOT=/path/to/physlib LATTICE_GLASS_ROOT=/path/to/lattice-glass bash crosscheck.sh` from the evidence branch. The header fingerprints below identify the input checkout. Without the C++ headers, replay the saved fixtures from the unit-4 checkout with `lake env lean --run /path/to/evidence/CheckVectors.lean /path/to/evidence/ea-vectors.tsv`; this checks the Lean side against existing CPU outputs without regenerating them.

**Verification outcome.** All four branch snapshots built on the upstream-pinned toolchain. Physlib and QuantumInfo environment linters, the PhyslibAlpha build and environment linter, import and declaration checks, module documentation, API maps, auxiliary scripts, Python style and Alpha Python checks passed locally. `codespell` found no errors in the five new Lean modules. The optional final `lint_all` step remains red on every branch: its complete set of 13 file/import diagnostics matches the clean upstream baseline, including the individual imports. See `audit/` for the logs. No hosted PR checks were run. The 16 audited lemmas below introduce no new axioms; they use only `propext`, `Classical.choice`, and `Quot.sound`.

## Proposed branch order

1. Periodic cubic coordinates and signed axial steps. Use `Fin 3 → ZMod L`; the bond index is a site and a positive axis, not a deduplicated pair of sites. Distinguish `L > 0`, `L ≥ 2`, `L ≥ 3`, and even `L`.
2. A finite singleton-flux criterion for Mathlib’s existing `Kernel.IsReversible`. No new stationary-distribution API.
3. Exact-real symmetric-proposal Metropolis: a Markov kernel including rejection mass, reversible for the supplied positive target. Use Mathlib composition/invariance. This is not a theorem about a rounded threshold or a deterministic seeded tape.
4. Executable integer Edwards–Anderson Hamiltonian and a Physlib finite `CanonicalEnsemble` conditional on one quenched bond field. No parallel Gibbs measure. Use integer CPU comparison vectors at L=3 and L=4, distinguishing energy evaluation from the even-side production sweep.

The initial four-unit pause applied to the foundation branches. The author subsequently authorized implementation on the integration branch, not upstream submissions or Phase 2.

## What is the source of truth?

Unless marked **alternate**, `file:line` below is relative to `/home/fritz/code/lattice-glass/solid-final`. The enclosing checkout is `konradha/lattice-glass`, `feature/three-model-mc`, `753147d80feed6e37eb2f9377659eae9adf09beb`. The EA implementation in `models/ea/` is **untracked**: an upstream commit link does not identify it. SHA-256 fingerprints of the local sources used here:

| `models/ea/` file | SHA-256 |
|---|---|
| `ea_device_core.hpp` | `3a4bd8f114f6565ae0124c8ec3ca40b796830cfe03decbaf7976ae73a11aba1c` |
| `ea_device_storage.hpp` | `ff4772c975f481fe1bc146084721f725676e57f21395a6024cfc0a930caefb51` |
| `ea_device_kernels.hpp` | `451ca47251515a8c5c5b691de273350367deb140b3345a456fc6dfa72aefb4ad` |
| `ea_device.cu` | `56157faf52edd87dae738dd5044c410ff585e760d2136e57ae5033ac324d8cb7` |
| `ea_oracle.cpp` | `2c5435293acb4e8d72509d5830180ba55a95255d9889ccf72035a7114bbaf86a` |

BM is absent from the designated tree: `../ARCHITECTURE.md:3–9` gates it; the `bm` name in `models/nh_cavity/model_interface.py:21` is not a sampler. In particular, the squared-deviation energy in `common/lattice.hpp:41–50` is NH, **not** a soft or hard BM oracle. The separately identified BM implementation below is not a substitute for missing evidence from this checkout.

## Shared geometry and equilibrium convention

Take an integer $L>0$, sites $\Lambda=(\mathbb Z/L\mathbb Z)^3$, volume $V=L^3$, with steps $x\mapsto x\pm e_d$ for three axes. Flat CPU index is $x+L(y+Lz)$; see `common/lattice.hpp:70–86`. Each step's inverse is the opposite step. There are six **directions**, not necessarily six distinct sites. At $L=1$ all are loops; at $L=2$ opposite steps share endpoints; at $L\ge3$ neighbors are distinct; at $L=3$ there are axial triangles; at $L\ge4$ adjacent sites have no common neighbor. Checkerboard parity wraps consistently only for even $L$. `ZMod 0` is not a finite periodic axis. A simple graph or Physlib's [periodic graph](https://github.com/leanprover-community/physlib/blob/d0fd66544a9d230412656f15c2f90395c37bba67/Physlib/CondensedMatter/Crystal/PeriodicGraph.lean) can express adjacency, but would lose the two independent bonds at $L=2$ if used to deduplicate the Hamiltonian.

For a nonempty finite configuration space $S$, counting measure and dimensionless energy $H$, use $\pi_\beta(x)=w(x)/\sum_{y\in S}w(y)$, $w(x)=\exp(-\beta H(x))$. Take positive absolute temperature, with the physical conversion $\beta=1/(k_B T)$; simulation temperatures absorb $k_B$ and the energy scale. Use Physlib's [finite `CanonicalEnsemble`](https://github.com/leanprover-community/physlib/blob/d0fd66544a9d230412656f15c2f90395c37bba67/Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean) with zero continuous degrees of freedom and unit phase-space factor; `μProd` is already its normalized measure. For hard constraints take the **allowed subtype** and zero energy there; do not encode infinity as a real number. No theorem about ergodicity, mixing, or convergence from a chosen initializer follows from invariance.

## EA — quenched Edwards–Anderson spin glass

**State and energy.** Fix the disorder *before* forming the measure: $J:\Lambda\times\{1,2,3\}\to\{-1,1\}$ (the bimodal disorder law draws independent equiprobable signs). A state is $\sigma:\Lambda\to\{-1,1\}$. Each positive bond contributes once:
$$H_J(\sigma)=-\sum_{x,d}J_{x,d}\sigma_x\sigma_{x+e_d}.$$
This is [Janus, §II A, Eq. (1)](https://arxiv.org/pdf/1310.2910); `models/ea/ea_device_core.hpp:93–101` computes $2\,\#\{\text{unsatisfied positive bonds}\}-3V$. The ensemble is conditional on this one $J$, **not** annealed over disorder. Global spin reversal leaves $H_J$ unchanged.

**One flip.** For $L\ge2$ flip only $\sigma_x$. The full energy difference is
$$2\sigma_x\sum_d(J_{x,d}\sigma_{x+e_d}+J_{x-e_d,d}\sigma_{x-e_d})=12-4u,$$
where $u$ counts the six incident unsatisfied bonds before the flip. This follows by cancelling all other terms; it retains both parallel edges at $L=2$ and does **not** apply to self-bonds at $L=1$. See `models/ea/ea_device_core.hpp:48–65` and scalar `ea_oracle.cpp:58–81` under the same directory. With a fixed-site proposal (or a state-independent random site), exact Metropolis accepts with $\min(1,e^{-\beta\Delta H})$.

**Schedules and replicas.** The scalar oracle chooses sites uniformly with replacement, eight attempts per sweep on the $2^3$ torus, no temperature exchange (`models/ea/ea_oracle.cpp:103–123,186`). Production accepts even $2\le L\le32$ and $2\le K\le256$ strictly increasing positive temperatures (`models/ea/ea_device.cu:53–61`). Within each temperature and each of two families, it attempts every site once, color 0 then color 1. Parity is $(x+y+z)\bmod 2$ (`models/ea/ea_device_core.hpp:44–46`; `ea_device_kernels.hpp:92–101`). Under *independent ideal draws at different sites*, same-color updates use unaffected neighbors, so their parallel half-sweep equals a composition of single-site kernels. Invariance composes; reversibility of the ordered two-color sweep is not claimed. A shared acceptance word across disorder lanes couples samples and does not justify product independence (`ea_device_core.hpp:65–84`).

After each sweep propose adjacent temperature-slot transpositions, disjoint pairs beginning at index `sweep % 2`. For neighboring inverse temperatures $\beta_c>\beta_h$ and energies $E_c,E_h$, the product-weight ratio for swapping the configurations is $\exp[(\beta_c-\beta_h)(E_c-E_h)]$. Accept with the minimum of one and this ratio in the **ideal** kernel. The source compares a cutoff and swaps spin arrays, energies and replica labels (`models/ea/ea_device_core.hpp:109–124`, `ea_device_kernels.hpp:102–107`); the disorder is unchanged. The ideal product measure is over temperature slots conditional on their common disorder. Two implementation families, not Janus's four replicas, are used for overlap observables; see [Janus §II B, Eqs. (2)–(9)](https://arxiv.org/pdf/1310.2910). The generic swap theorem would not certify a seeded ladder trajectory.

**Why exact-real invariance cannot be a machine claim.** Production compares a 32-bit uniform word to a host cutoff `floor(ldexp(exp(exponent),32))` for uphill flips and exchanges (`models/ea/ea_device_storage.hpp:70,95–99`). The scalar oracle instead truncates a long-double exponential scaled by $2^{64}$ (`models/ea/ea_oracle.cpp:103–121`). With ideal uniform words the acceptance probability is the *stored integer* divided by $2^b$; even perfect computation of the floor would generally not give $e^{-\beta d}$. A fixed seed is deterministic, not the kernel's probability measure.

For a direct **non-invariance** witness let all bonds and spins be $+1$, take $L=4$, $\beta=4$. Each flip costs 12 and $e^{-48}<2^{-64}<2^{-32}$: both widths give zero uphill probability. Yet the state with a single minus at the proposed site flips downhill back to all-plus with probability one given that site. Under random-site updates that site's probability is $1/V$; under a fixed-site update choose the defect at that site. Thus all-plus retains its entire positive canonical mass and receives additional positive mass. This is failure of stationarity, not merely failure of a balance proof. The 64-bit calculation also applies on the scalar oracle's actual $L=2$ multigraph; the $L=4$ case does not claim that oracle accepts variable sizes.

## NH — Nishikawa–Hukushima lattice glass

**State and energy.** Fix integer inventories $n_1,n_2\ge0$, $n_1+n_2\le V$. A site contains vacancy 0, type 1, or type 2; let $m_x$ count occupied signed neighbors. The CPU energy in units of $A$ is
$$H/A=\sum_{x:s_x\ne0}(m_x-\ell_{s_x})^2,\qquad \ell_1=3,\quad\ell_2=5.$$
This matches [Nishikawa–Hukushima, Eq. (1)](https://arxiv.org/pdf/2003.02872) and [Nishikawa–Berthier, Eq. (1) and text before Eq. (2)](https://arxiv.org/pdf/2307.08110). At density .75 the .30/.45 fractions of *sites* are .4/.6 fractions of *particles*. Do not require these fractions to hold exactly for arbitrary $L$; `driver.py:72–89` rounds each desired count to nearest integer (half up). `common/lattice.hpp:35–61,88–93` sums local energies from species and six occupancy bits.

**One counted attempt.** Nonlocal: draw an ordered pair of uniform sites independently, denominator $V^2$; local: draw a uniform site and one of six uniform directions, denominator $6V$. Propose swapping contents. Equal endpoints or equal species are holding events; *do not redraw until unlike*. Distinct species include vacancy, so both a particle hop and an exchange of types are possible. A sweep is $V$ raw attempts; `both` performs one sweep of each kind. Sources: `common/sweeps_cpu.hpp:42–61,72–95,145–166`, `cpu/fast.hpp:25–42,148–159`. The nonlocal unlike-conditioned law described by a reading of the 2024 paper instead has denominator $V^2-\sum_{s=0}^2n_s^2$; the number of unlike *neighbor* pairs need not even be constant. These are different clocks and kernels. Raw unconditioned proposals are symmetric by reversing a transposition or directed edge; species counts are conserved. With real Metropolis this gives canonical invariance on the fixed-count space. The CPU instead accepts nonpositive delta, otherwise compares to a split 64-bit cutoff, reading the low word only on a high-word tie (`common/efma.hpp:38–47,56–80`). This does not exactly realize the Boltzmann ratio.

**Energy-difference domain.** For a swap, recomputing post-minus-pre local energies on the union of the endpoints and their neighbor sets, counting each site once, is the specification. An occupied–occupied exchange changes only the endpoint energies. For a hop $a\to b$, the optimized `cpu/fast.hpp:123–146` corrects endpoint adjacency or subtracts 2 per occupied common neighbor; these cases are mutually exclusive only when adjacent endpoints do not share neighbors. Packaged trajectories require $4\le L\le21$ (`driver.py:72–78`).

At $L=3$, place type 1 at $a=(0,0,0)$ and $c=(2,0,0)$, all else empty; hop $a$ to $b=(1,0,0)$. Both old and new energies are $2(1-3)^2=8$. Here $m_a=1,m_b=2$ and $c$ neighbors both. In `cpu/fast.hpp:13–20,48–51,123–146`, the two potentials are $-5,-1$: the pre-correction half-delta is $(-1)-(-5)-3\cdot2=-2$. The adjacency branch subtracts $1+2-2\cdot3=-3$ but skips the shared-neighbor decrement; it returns $2(-2+3)=+2$, not zero. This falsifies an unrestricted cached-delta lemma, **not** the Hamiltonian or the supported production driver.

## BM — paper model; alternate implementation only

[Biroli–Mézard, lattice constraint and canonical dynamics](https://arxiv.org/pdf/cond-mat/0106309) bound the number of occupied neighbors by species, not by a quadratic energy. Their binary mixture is not [Darst–Reichman–Biroli, §II's t154 mixture](https://arxiv.org/pdf/0911.0479). In t154, occupied type $s\in\{1,2,3\}$ requires $m_x\le s$. Of $P$ particles, 10%, 50%, 40% are of types 1, 2, 3. At fixed inventory the target is uniform on the **nonempty legal set**. Local translational dynamics are canonical; the grand-canonical insertion/deletion experiments in the papers are different ensembles. Do not attribute a nonlocal preparation clock to physical local dynamics.

**Alternate only: `/home/fritz/code/lattice-exploration` @ [`2a0caa9`](https://github.com/konradha/lattice-exploration/tree/2a0caa9).** This is a fixed $L=15$, $V=3375$ implementation. Sites carry vacancy or a unique tag $1,\ldots,P$; contiguous tag intervals give the three species. $P>0$ is a multiple of ten, $P\le V$; the constructive initializer is limited to $P\le1830$ and is not an equilibrium draw. See [`native/common/bm.hpp:17–24,83–85,101–132`](https://github.com/konradha/lattice-exploration/blob/2a0caa9/native/common/bm.hpp#L17-L132). Its two modes:

* **Nonlocal.** Draw two uniform sites with replacement and redraw the **whole pair** until species differ (vacancy counts as species 0; distinct tags of the same species do not qualify). Given a counted attempt, each eligible ordered pair has probability $1/(V^2-\sum_{s=0}^3 n_s^2)$. Swap tags if the result satisfies all constraints, else hold. The denominator depends only on inventory.
* **Local.** Draw site and uniform direction; redraw if the **source** is vacant. Each occupied source/direction has probability $1/(6P)$. An occupied destination is a counted rejection, even for unlike species. Otherwise hop the tag iff the resulting packing is legal; an illegal hop is a counted rejection, not a redraw.

[`native/common/bm.hpp:26–80`](https://github.com/konradha/lattice-exploration/blob/2a0caa9/native/common/bm.hpp#L26-L80) implements eligibility, legality, tag swap and count updates. [`native/cpu/bm.cpp:38–76`](https://github.com/konradha/lattice-exploration/blob/2a0caa9/native/cpu/bm.cpp#L38-L76) advances the raw cursor even on redraws, but counts **$P$ eligible attempts** per sweep. Each accepted transposition preserves every unique tag, every species count and legality. Its reverse has the same proposal weight in the new state (opposite direction for a hop); holds balance themselves. Hence the ideal eligible-attempt kernels preserve the uniform tagged law, regardless of communicating classes. Forgetting tags gives uniformity on species states: every legal species state has exactly $n_1!n_2!n_3!$ tag assignments. Neither constant is true by merely assuming that each move “chooses an allowed swap”; redrawing until legal would require a new normalization argument.

## Proposed proof boundaries and prior art

| Branch | What a physicist gets | Candidate result and boundary |
|---|---|---|
| 1. Cubic directions | Move across a periodic seam without silently deleting a bond. | Opposite signed steps cancel for any positive side. Keep direction and bond indices even when endpoints coincide. |
| 2. Finite balance | Check a finite table of flows rather than all pairs of measurable sets. | On finite discrete states, singleton balance $\pi(x)K(x,y)=\pi(y)K(y,x)$ implies `Kernel.IsReversible` by finite sums. Reuse [`IsReversible.invariant` and `Invariant.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Invariance.lean); do not introduce a second stationarity predicate. |
| 3. Exact Metropolis | Rejected proposals stay put; probability is neither lost nor created. | Given symmetric stochastic $q$ and positive $w$, set $K(x,y)=q(x,y)\min(1,w(y)/w(x))$ off diagonal, $K(x,x)=1-\sum_{y\ne x}K(x,y)$. Off-diagonal flux is $q(x,y)\min(w(x),w(y))/Z$. Self-proposals need no separate assumption. This proves reversibility for the ideal kernel only. |
| 4. EA energy and ensemble | Compute an integer energy and identify the thermal distribution for that disorder sample. | Use the positive-bond sum above and the existing finite canonical ensemble, not a new measure API. No random-number or equilibration claim. |

[HopfieldNet's `Markov.lean`](https://github.com/mkaratarakis/HopfieldNet/blob/master/HopfieldNet/Markov.lean) treats Gibbs updates, stationarity and detailed balance. Its [`MCMC/Finite/MetropolisHastings.lean`](https://github.com/mkaratarakis/HopfieldNet/blob/master/MCMC/Finite/MetropolisHastings.lean) already contains the more general *matrix* Hastings construction and reversibility; [`toKernel.lean`](https://github.com/mkaratarakis/HopfieldNet/blob/master/MCMC/Finite/toKernel.lean) connects matrix balance to kernels. The proposed branch is a small kernel-native interface at Physlib's Mathlib pin, **not** a claim of the first Lean MH proof. [phasetr's heat-bath invariance](https://github.com/phasetr/ising-model/blob/bb1a2dd19c8b70f33201daf130729ddb4790b66f/IsingModel/Dobrushin/HeatBathInvariance.lean) proves that single-site conditional resampling preserves finite-volume Ising Gibbs expectations. That is relevant prior art but a different update rule from accepting or rejecting a proposed EA flip. Neither external library is a new dependency.

Cavity conditioning, overlap observables, thermodynamic limits and mixing remain outside this implementation.

## Original cross-check protocol (results above)

* Archive input arrays, integer inventories, flattening/sign convention, seed, source revision or file hashes, compiler/toolchain, and **which unchanged CPU routine** supplied each expected output. Compare exact integers and retain any failing case. A reimplementation is a secondary oracle, not a simulator export.
* EA: at **each** of $L=3,4$ use at least 100 configurations with quenched bonds, compare Lean $H$ to CPU `full_energy`; include all-satisfied energy $-3V$, one flipped spin, mixed signs and periodic seams. $L=3$ exercises the energy routine only, not a production checkerboard sweep. At $L=2$ keep the scalar multiedge test. Separate integer comparisons from floating-point ensemble checks.
* NH (later): 100 configurations per size $L=3,4$, full packed Hamiltonian versus recomputation with masks rebuilt from the site types. Include equal types, particle–particle, far, adjacent and shared-neighbor hops. At $L=3$ keep the triangle as a **negative** cached-delta test; no public trajectory claim. Check supported deltas and species conservation at $L=4$.
* BM (later, source designation required): small $L=3,4$ **mathematical** tests can enumerate or recompute packing on selected configurations (at least 100 per size); they cannot come from the fixed-$15$ oracle. For actual alternate-source comparison at $L=15$, use tagged legal and illegal fixtures, full post-swap `native/tests/bm_exact.cpp:43–75`, individual inventories and raw/eligible clocks. Distinguish hand vectors, independent specifications and binary exports.
* For each proposed PR record its exact commit, changed line count (at most 200, aim under 100), build, repository linters and `#print axioms` results before calling it ready. No test counts, execution results, or axiom audits are asserted by this specification.

## Zulip draft — not posted

> I propose a small series on finite periodic Monte Carlo models: cubic directions, a finite detailed-balance bridge, exact symmetric Metropolis, and the quenched EA Hamiltonian using `CanonicalEnsemble.μProd`. The machine sampler's rounded thresholds are explicitly not a claim about invariance of the exact Gibbs measure.
>
> 1. Are proofs that specific finite Monte Carlo moves preserve their equilibrium ensembles in scope for Physlib core?
> 2. Would the finite singleton-balance bridge and exact symmetric-proposal Metropolis result belong in Mathlib instead, with Physlib using its existing kernel API?
> 3. After the EA example, would you prefer the Nishikawa–Hukushima lattice glass in Physlib core or PhyslibAlpha?

## Verified declarations and axiom dependencies

Pinned Lean 4.36.0; the following is actual `#check @…` and `#print axioms …` output, not proposed syntax. Each declaration elaborated. The exact-real comparison is not a simulator claim. The first and fourth review units share the cubic geometry; the second and third share finite detailed balance. Units 1 and 2 have no dependency on each other.

```lean
@Physlib.CondensedMatter.PeriodicCubic.negStep_posStep : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (d : Fin 3), Physlib.CondensedMatter.PeriodicCubic.negStep (Physlib.CondensedMatter.PeriodicCubic.posStep x d) d = x
'Physlib.CondensedMatter.PeriodicCubic.negStep_posStep' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.posStep_negStep : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (d : Fin 3), Physlib.CondensedMatter.PeriodicCubic.posStep (Physlib.CondensedMatter.PeriodicCubic.negStep x d) d = x
'Physlib.CondensedMatter.PeriodicCubic.posStep_negStep' depends on axioms: [propext, Quot.sound]
Physlib.CondensedMatter.PeriodicCubic.card_bondIndex : ∀ (L : ℕ) [inst : NeZero L],
  Fintype.card (Physlib.CondensedMatter.PeriodicCubic.Site L × Fin 3) = L ^ 3 * 3
'Physlib.CondensedMatter.PeriodicCubic.card_bondIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.signedStep_injective : ∀ {L : ℕ},
  3 ≤ L →
    ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Function.Injective (Physlib.CondensedMatter.PeriodicCubic.signedStep x)
'Physlib.CondensedMatter.PeriodicCubic.signedStep_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
@ProbabilityTheory.Kernel.isReversible_iff_singleton : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  {κ : ProbabilityTheory.Kernel α α} {μ : MeasureTheory.Measure α} [Fintype α] [MeasurableSingletonClass α],
  κ.IsReversible μ ↔ ∀ (x y : α), μ {x} * (κ x) {y} = μ {y} * (κ y) {x}
'ProbabilityTheory.Kernel.isReversible_iff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.invariant_of_finite_mixture : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  {κ : ProbabilityTheory.Kernel α α} {μ : MeasureTheory.Measure α} {ι : Type u_2} [inst_1 : Fintype ι]
  (p : ι → ENNReal),
  ∑ i, p i = 1 →
    ∀ (η : ι → ProbabilityTheory.Kernel α α),
      (∀ (i : ι), (η i).Invariant μ) → (∀ (x : α), κ x = ∑ i, p i • (η i) x) → κ.Invariant μ
'ProbabilityTheory.Kernel.invariant_of_finite_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
@CanonicalEnsemble.isReversible_μProd_of_boltzmann_balance : ∀ {ι : Type} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace ι] [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (T : Temperature) {κ : ProbabilityTheory.Kernel ι ι},
  (∀ (i j : ι),
      ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy i)) * (κ i) {j} =
        ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy j)) * (κ j) {i}) →
    κ.IsReversible (CanonicalEnsemble.μProd kB 𝓒 T)
'CanonicalEnsemble.isReversible_μProd_of_boltzmann_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.invariant_μProd_of_boltzmann_balance : ∀ {ι : Type} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace ι] [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (T : Temperature) {κ : ProbabilityTheory.Kernel ι ι} [ProbabilityTheory.IsMarkovKernel κ],
  (∀ (i j : ι),
      ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy i)) * (κ i) {j} =
        ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy j)) * (κ j) {i}) →
    κ.Invariant (CanonicalEnsemble.μProd kB 𝓒 T)
'CanonicalEnsemble.invariant_μProd_of_boltzmann_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
@ProbabilityTheory.Metropolis.accepted_univ_le_one : ∀ {α : Type u_1} [Fintype α] [inst : MeasurableSpace α]
  [MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [ProbabilityTheory.IsMarkovKernel q] (x : α), (ProbabilityTheory.Metropolis.accepted π q x) Set.univ ≤ 1
'ProbabilityTheory.Metropolis.accepted_univ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.kernel_apply_of_ne : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α) {x y : α},
  x ≠ y → ((ProbabilityTheory.Metropolis.kernel π q) x) {y} = ProbabilityTheory.Metropolis.acceptance π x y * (q x) {y}
'ProbabilityTheory.Metropolis.kernel_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.kernel_apply_self : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α) (x : α),
  ((ProbabilityTheory.Metropolis.kernel π q) x) {x} =
    ProbabilityTheory.Metropolis.acceptance π x x * (q x) {x} +
      (1 - (ProbabilityTheory.Metropolis.accepted π q x) Set.univ)
'ProbabilityTheory.Metropolis.kernel_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.mass_mul_acceptance : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  (π : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure π] {x : α},
  0 < π {x} → ∀ (y : α), π {x} * ProbabilityTheory.Metropolis.acceptance π x y = min (π {x}) (π {y})
'ProbabilityTheory.Metropolis.mass_mul_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.isReversible : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [MeasureTheory.IsFiniteMeasure π],
  (∀ (x : α), 0 < π {x}) →
    (∀ (x y : α), (q x) {y} = (q y) {x}) → (ProbabilityTheory.Metropolis.kernel π q).IsReversible π
'ProbabilityTheory.Metropolis.isReversible' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.invariant : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [ProbabilityTheory.IsMarkovKernel q] [MeasureTheory.IsFiniteMeasure π],
  (∀ (x : α), 0 < π {x}) → (∀ (x y : α), (q x) {y} = (q y) {x}) → (ProbabilityTheory.Metropolis.kernel π q).Invariant π
'ProbabilityTheory.Metropolis.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
@Physlib.CondensedMatter.EdwardsAnderson.energy_globalReversal : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  (Physlib.CondensedMatter.EdwardsAnderson.energy J fun x => !σ x) = Physlib.CondensedMatter.EdwardsAnderson.energy J σ
'Physlib.CondensedMatter.EdwardsAnderson.energy_globalReversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.μProd_singleton : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T).real {σ} =
    Real.exp (-↑(Temperature.β kB T) * ↑(Physlib.CondensedMatter.EdwardsAnderson.energy J σ)) /
      ∑ τ, Real.exp (-↑(Temperature.β kB T) * ↑(Physlib.CondensedMatter.EdwardsAnderson.energy J τ))
'Physlib.CondensedMatter.EdwardsAnderson.μProd_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Executable CPU comparison: EA

The C++ fixture calls `ea::full_energy` directly on the unmodified host-side state and bonds. `CheckVectors.lean` uses the shipped `EdwardsAnderson.energy`, not a second Lean energy calculator. For **each** of L=3 and L=4, 128 generated states with quenched disorder and three wraparound-axis probes agreed: **262/262, zero mismatches**. Fixed seed `0x45415f56454354`, x-fastest site indexing, a set bit denotes −1. L=3 runs the integer energy, not an odd-side checkerboard trajectory. The exact exported vectors and their SHA256 are included. No NH or BM agreement count is claimed at this gate.

```text
3a4bd8f114f6565ae0124c8ec3ca40b796830cfe03decbaf7976ae73a11aba1c  ea_device_core.hpp
451ca47251515a8c5c5b691de273350367deb140b3345a456fc6dfa72aefb4ad  ea_device_kernels.hpp
ff4772c975f481fe1bc146084721f725676e57f21395a6024cfc0a930caefb51  ea_device_storage.hpp
7dc2478f534d11a92b3755fd5aabae565d1c1ffc80703b62afef3b684ac8133e  vectors.tsv
EA energy agrees in all 262 cases (128 random + 3 seam probes per side).
```

## Author sign-off requirements

Physlib requires human verification of source references, statements and proofs, and human-only reviewer communications. No PR description has been written and no PR or Zulip message has been posted. Candidate theorem (for maintainers to decide): exact Metropolis invariant measure. All new results use `lemma`; no theorem-list exemption was added.

## Repository lint exception accepted by author

`lake exe lint_all` on the **untouched** upstream revision ends with `redundant_imports` failing on the following existing files. This is an optional additional lint, not an exemption from any required CI lint. The author chose to leave these files unchanged and require identical diagnostics rather than include unrelated import edits. The table names each file and its flagged imports.

| Upstream source | Pre-existing transitive imports |
|---|---|
| `Physlib/ClassicalFieldTheory/GaugeTheory/GlobalGaugeGroup/Basic.lean` | `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs` |
| `Physlib/ClassicalMechanics/HarmonicOscillator/Geometric/PotentialEnergy.lean` | `Physlib.SpaceAndTime.Space.Module` |
| `Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/KineticEnergy.lean` | `Mathlib.Tactic.Ring` |
| `Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/MomentOfInertia.lean` | `Mathlib.Tactic.Ring` |
| `Physlib/ClassicalMechanics/PointParticle/NewtonianSystem/Virial.lean` | `Mathlib.Tactic.Ring` |
| `Physlib/Electromagnetism/Kinematics/EMPotential.lean` | `Physlib.Mathematics.Calculus.ParametricIntegration` |
| `Physlib/QFT/Euclidean/GlimmJaffe/Axioms.lean` | `Mathlib.Analysis.Normed.Module.WeakDual` |
| `Physlib/QFT/Euclidean/GlimmJaffe/FieldConfiguration.lean` | `Mathlib.Analysis.Normed.Lp.MeasurableSpace` |
| `Physlib/Relativity/LorentzAlgebra/Basis.lean` | `Mathlib.LinearAlgebra.Dimension.Finrank` |
| `Physlib/SpaceAndTime/Space/Derivatives/Curl.lean` | `Mathlib.Analysis.Calculus.ParametricIntervalIntegral`, `Mathlib.Tactic.Cases` |
| `Physlib/SpaceAndTime/SpaceTime/TimeSlice.lean` | `Mathlib.Topology.Algebra.Module.Equiv.Basic` |
| `Physlib/SpaceAndTime/TimeAndSpace/ConstantTimeDist.lean` | `Mathlib.Analysis.Calculus.ContDiff.FiniteDimension` |
| `Physlib/SpaceAndTime/TimeAndSpace/TestFunctions/Schwartz.lean` | `Mathlib.Analysis.Calculus.BumpFunction.InnerProduct` |
