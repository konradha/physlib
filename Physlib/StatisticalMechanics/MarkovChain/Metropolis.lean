/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.Mathematics.ForMathlib.Kernel.FiniteReversible

/-!
# The finite Metropolis kernel

A symmetric proposal and positive target masses determine an exact Metropolis update.

## i. Overview

From `x`, propose `y` using `q x` and accept with probability `min 1 (π {y} / π {x})`.
On rejection the chain stays at `x`. The target measure `π` need not be normalized:
the accepted flux along an edge is the smaller target mass times the proposal mass.

## ii. Key results

- `ProbabilityTheory.Metropolis.kernel` includes accepted proposals and the mass of all rejections.
- `ProbabilityTheory.Metropolis.isReversible` and `ProbabilityTheory.Metropolis.invariant` hold
  for symmetric Markov proposals and positive finite target masses.

## iii. Table of contents

- A. Acceptance and rejection
- B. Detailed balance

## iv. References

- N. Metropolis et al., “Equation of State Calculations by Fast Computing Machines”,
  J. Chem. Phys. **21** (1953), 1087–1092, §II (acceptance and rejection). [ref: metropolis_1953]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Metropolis

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (π : Measure α) (q : Kernel α α)

/-! ## A. Acceptance and rejection -/

/-- The acceptance probability for a move from `x` to `y`
(Metropolis et al., 1953, §II). [ref: metropolis_1953] -/
noncomputable def acceptance (x y : α) : ℝ≥0∞ := min 1 (π {y} / π {x})

/-- The measure of proposals out of `x` retained by the acceptance test of
Metropolis et al. (1953), §II, before returning rejected mass. [ref: metropolis_1953] -/
noncomputable def accepted (x : α) : Measure α :=
  Measure.sum fun y ↦ (acceptance π x y * q x {y}) • Measure.dirac y

omit [Fintype α] in
lemma accepted_singleton (x y : α) : accepted π q x {y} = acceptance π x y * q x {y} :=
  Measure.sum_smul_dirac_singleton

lemma accepted_univ_le_one [IsMarkovKernel q] (x : α) : accepted π q x Set.univ ≤ 1 := by
  calc
    accepted π q x Set.univ = ∑ y, accepted π q x {y} := by simp
    _ ≤ ∑ y, q x {y} := Finset.sum_le_sum fun y _ ↦ by
      rw [accepted_singleton]
      exact mul_le_of_le_one_left' (min_le_left _ _)
    _ = 1 := by simp

/-- The transition kernel places all rejected mass at the departure state, implementing the
repeated-configuration rule of Metropolis et al. (1953), §II. [ref: metropolis_1953] -/
noncomputable def kernel : Kernel α α where
  toFun x := accepted π q x + (1 - accepted π q x Set.univ) • Measure.dirac x
  measurable' := measurable_of_countable _

instance [IsMarkovKernel q] : IsMarkovKernel (kernel π q) where
  isProbabilityMeasure x := ⟨by
    simpa [kernel, smul_eq_mul] using add_tsub_cancel_of_le (accepted_univ_le_one π q x)⟩

/-- Distinct states communicate only through accepted proposals. -/
lemma kernel_apply_of_ne {x y : α} (h : x ≠ y) :
    kernel π q x {y} = acceptance π x y * q x {y} := by
  classical
  simp [kernel, accepted_singleton, smul_eq_mul, h]

/-- Both an accepted self-proposal and a rejection leave the state unchanged. -/
lemma kernel_apply_self (x : α) : kernel π q x {x} =
    acceptance π x x * q x {x} + (1 - accepted π q x Set.univ) := by
  simp [kernel, accepted_singleton, smul_eq_mul]

/-! ## B. Detailed balance -/

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Weighting the acceptance probability by the source mass gives the smaller endpoint mass. -/
lemma mass_mul_acceptance [IsFiniteMeasure π] {x : α} (hx : 0 < π {x}) (y : α) :
    π {x} * acceptance π x y = min (π {x}) (π {y}) := by
  rw [acceptance, mul_min, mul_one, ENNReal.mul_div_cancel hx.ne' (measure_ne_top π _)]

/-- For symmetric proposals, the off-diagonal flux is unchanged on reversing an edge. -/
lemma isReversible [IsFiniteMeasure π] (hπ : ∀ x : α, 0 < π {x})
    (hq : ∀ x y : α, q x {y} = q y {x}) : (kernel π q).IsReversible π := by
  apply Kernel.isReversible_iff_singleton.mpr
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  · rw [kernel_apply_of_ne π q h, kernel_apply_of_ne π q (Ne.symm h),
      ← mul_assoc, ← mul_assoc, mass_mul_acceptance π (hπ x) y,
      mass_mul_acceptance π (hπ y) x, min_comm (π {x}) (π {y}), hq x y]

/-- A symmetric Markov proposal leaves the supplied target invariant after Metropolis correction. -/
lemma invariant [IsMarkovKernel q] [IsFiniteMeasure π] (hπ : ∀ x : α, 0 < π {x})
    (hq : ∀ x y : α, q x {y} = q y {x}) : (kernel π q).Invariant π :=
  (isReversible π q hπ hq).invariant

end ProbabilityTheory.Metropolis
