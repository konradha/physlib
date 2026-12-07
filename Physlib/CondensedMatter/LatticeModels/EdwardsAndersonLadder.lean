/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.EdwardsAndersonExchange
public import Physlib.CondensedMatter.LatticeModels.EdwardsAndersonSweep

/-!
# One Edwards–Anderson temperature ladder

Alternate local dynamics and replica exchange without changing the product equilibrium law.

## i. Overview

Each temperature slot first completes the two-color sweep at its own temperature. The next
exchange phase uses the resulting states, not the states before the local sweep. The product
on slots assumes independent ideal local draws within one family at fixed disorder. It makes
no assertion of independence between disorder lanes, or about replica tracking labels.

## ii. Key results

- `ladderSweep_invariant` preserves the ladder law through *both* stages of one sweep.
- `ladderRun_invariant` permits any starting counter, including a resumed odd phase.

## iii. Table of contents

- A. Slot updates followed by exchanges

## iv. References

- Janus, §II A, Eq. (1): spin system at fixed disorder. [ref: baity_jesi_critical_2013]
- Hukushima–Nemoto, §II, steps 1 and 2. [ref: hukushima_exchange_1996]
- `solid-final/models/ea/ea_device_kernels.hpp:73–107` (local sweeps and exchange).
-/

@[expose] public section

namespace Physlib.CondensedMatter.EdwardsAnderson

open PeriodicCubic MeasureTheory ProbabilityTheory CanonicalEnsemble.ReplicaExchange

/-! ## A. Slot updates followed by exchanges -/

variable {K L : ℕ} [NeZero L] (J : Site L → Fin 3 → Bool) (kB : BoltzmannConstant)
  (T : Fin K → Temperature) (hL : 2 ∣ L)

/-- Independent checkerboard sweeps at fixed temperatures (Hukushima–Nemoto, §II step 1). -/
noncomputable def slotSweeps : Kernel (Fin K → Site L → Bool) (Fin K → Site L → Bool) where
  toFun x := Measure.pi fun r ↦ checkerboardSweep J kB (T r) hL (x r)
  measurable' := measurable_of_countable _

instance : IsMarkovKernel (slotSweeps J kB T hL) where
  isProbabilityMeasure _ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

lemma slotSweeps_invariant : (slotSweeps J kB T hL).Invariant (ladderTarget (ensemble J) kB T) := by
  classical
  let μ := fun r ↦ (ensemble J).μProd kB (T r)
  let κ := fun r ↦ checkerboardSweep J kB (T r) hL
  have one (r : Fin K) (z : Site L → Bool) : ∑ x, κ r x {z} * μ r {x} = μ r {z} := by
    rw [← lintegral_fintype, ← Measure.bind_apply (measurableSet_singleton _) (κ r).aemeasurable,
      (checkerboardSweep_invariant J kB (T r) hL).def]
  apply Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton _) (slotSweeps J kB T hL).aemeasurable,
    lintegral_fintype]
  change (∑ x, (Measure.pi fun r ↦ κ r (x r)) {y} * Measure.pi μ {x}) = Measure.pi μ {y}
  simp only [Measure.pi_singleton, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r z ↦ κ r z {y r} * μ r {z})]
  simp only [one]

/-- The chronological two stages of `ea_device_kernels.hpp:73–90` (Hukushima–Nemoto, §II). -/
noncomputable abbrev ladderSweep (sweep : ℕ) :=
  exchangePhase J kB T sweep ∘ₖ slotSweeps J kB T hL

lemma ladderSweep_invariant (sweep : ℕ) :
    (ladderSweep J kB T hL sweep).Invariant (ladderTarget (ensemble J) kB T) :=
  (exchangePhase_invariant J kB T sweep).comp (slotSweeps_invariant J kB T hL)

/-- Local sweeps and alternating exchanges over consecutive counters (`ea_device.cu:151–157`). -/
noncomputable def ladderRun (start count : ℕ) :=
  (List.range' start count).foldr (fun s k ↦ k ∘ₖ ladderSweep J kB T hL s) Kernel.id

lemma ladderRun_invariant (start count : ℕ) :
    (ladderRun J kB T hL start count).Invariant (ladderTarget (ensemble J) kB T) := by
  apply List.foldrRecOn (motive := fun k ↦ Kernel.Invariant k (ladderTarget (ensemble J) kB T))
    _ _ Measure.id_comp
  intro k hk s _
  exact hk.comp (ladderSweep_invariant J kB T hL s)

end Physlib.CondensedMatter.EdwardsAnderson
