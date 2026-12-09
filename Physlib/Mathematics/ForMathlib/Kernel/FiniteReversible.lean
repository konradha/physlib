/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Mathlib.Probability.Kernel.Invariance

/-!
# Finite checks for reversible and invariant kernels

Relate singleton transition masses and finite mixtures to Mathlib's kernel predicates.

## i. Overview

On a finite state space with measurable singletons, the flow between two sets is the sum of
flows between their individual states. Thus detailed balance can be checked one pair at a time.
A different finite sum arises when an update is chosen at random from a fixed family: if the
choice probabilities do not depend on the current state, a common invariant measure is preserved.

## ii. Key results

- `ProbabilityTheory.Kernel.isReversible_iff_singleton`: reversibility is equivalent to equality
  of the two singleton flows for every pair of states.
- `ProbabilityTheory.Kernel.invariant_of_finite_mixture`: a state-independent finite mixture
  preserves a common invariant measure.

## iii. Table of contents

- A. Singleton detailed balance
- B. State-independent mixtures
- C. Repeated attempts

## iv. References

- Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, §§1.5–1.6.
  [ref: levin_peres_wilmer_2009]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {μ : Measure α}

/-! ## A. Singleton detailed balance -/

/-- On a finite state space, balancing each pair of singleton flows balances every pair of sets.
Neither the measure nor the kernel needs to be normalized. -/
lemma isReversible_iff_singleton [Fintype α] [MeasurableSingletonClass α] :
    κ.IsReversible μ ↔ ∀ x y, μ {x} * κ x {y} = μ {y} * κ y {x} := by
  constructor
  · intro h x y
    simpa only [lintegral_singleton, mul_comm] using
      h (measurableSet_singleton x) (measurableSet_singleton y)
  · intro h A B _ _
    classical
    lift A to Finset α using A.toFinite
    lift B to Finset α using B.toFinite
    have flux (s t : Finset α) :
        ∫⁻ x in s, κ x t ∂μ = ∑ x ∈ s, ∑ y ∈ t, μ {x} * κ x {y} := by
      rw [lintegral_finset]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, sum_measure_singleton, mul_comm]
    rw [flux A B, flux B A, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ h x y

/-! ## B. State-independent mixtures -/

/-- A finite mixture of kernels preserving `μ` also preserves `μ` when the mixing probabilities
are independent of the current state. The state space itself need not be finite. -/
lemma invariant_of_finite_mixture {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (hp : ∑ i, p i = 1)
    (η : ι → Kernel α α) (hη : ∀ i, (η i).Invariant μ)
    (hmix : ∀ x, κ x = ∑ i, p i • η i x) : κ.Invariant μ := by
  ext s hs
  have hmass (i : ι) : ∫⁻ x, p i * η i x s ∂μ = p i * μ s := by
    rw [lintegral_const_mul _ ((η i).measurable_coe hs),
      ← Measure.bind_apply hs (η i).aemeasurable, (hη i).def]
  rw [Measure.bind_apply hs κ.aemeasurable]
  calc
    _ = ∫⁻ x, ∑ i, p i * η i x s ∂μ := lintegral_congr fun x ↦ by
      rw [hmix x]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    _ = μ s := by
      rw [lintegral_finsetSum _ (fun i _ ↦ ((η i).measurable_coe hs).const_mul _)]
      simp_rw [hmass]
      rw [← Finset.sum_mul, hp, one_mul]

/-! ## C. Repeated attempts -/

/-- Compose kernels in chronological order, starting with the identity (Levin et al., §1.5). -/
noncomputable def sequence {ι : Type*} (step : ι → Kernel α α) (xs : List ι) : Kernel α α :=
  xs.foldr (fun i rest ↦ rest ∘ₖ step i) Kernel.id

variable {ι : Type*} (step : ι → Kernel α α)

lemma sequence_append (xs ys : List ι) :
    sequence step (xs ++ ys) = sequence step ys ∘ₖ sequence step xs := by
  induction xs with
  | nil => simp [sequence]
  | cons i xs ih => exact (congrArg (· ∘ₖ step i) ih).trans (comp_assoc ..)

instance [∀ i, IsMarkovKernel (step i)] (xs : List ι) : IsMarkovKernel (sequence step xs) :=
  xs.foldrRecOn (motive := IsMarkovKernel) _ (inferInstanceAs (IsMarkovKernel Kernel.id))
    fun _ _ _ _ ↦ inferInstance

lemma invariant_sequence (h : ∀ i, (step i).Invariant μ) (xs : List ι) :
    (sequence step xs).Invariant μ :=
  xs.foldrRecOn (motive := (Invariant · μ)) _ Measure.id_comp fun _ ih i _ ↦ ih.comp (h i)

/-- Invariance survives a fixed number of attempts, including zero (Levin et al., §1.5). -/
lemma Invariant.pow (h : κ.Invariant μ) (k : ℕ) : (κ ^ k).Invariant μ := by
  induction k with
  | zero => rw [pow_zero]; exact Measure.id_comp
  | succ k ih => rw [pow_succ]; exact ih.comp h

end ProbabilityTheory.Kernel
