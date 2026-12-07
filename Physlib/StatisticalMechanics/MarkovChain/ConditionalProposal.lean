/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.Mathematics.ForMathlib.Kernel.FiniteReversible

/-!
# Uniform draws conditioned on eligibility

A counted attempt chooses uniformly among the indices eligible at its departure state.

## i. Overview

Conditioning a uniform raw draw on eligibility changes its denominator to the number of
eligible indices. The set `pool x` contains exactly those indices. Its outcome may still be
`x`: counted rejections belong in `step`, not in the eligibility test. If the denominator is
constant and off-diagonal transition fibers are paired, the uniform state law is invariant.

## ii. Key results

- `kernel_singleton` gives the normalized mass of a transition, counting its eligible indices.
- `invariant` preserves any supplied measure whose singleton masses are equal.

## iii. Table of contents

- A. A counted attempt
- B. Reverse transitions

## iv. References

- Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, §1.6 (detailed balance).
  [ref: levin_peres_wilmer_2009]
- For a redraw-until-eligible clock, see the alternate `lattice-exploration` implementation,
  revision `2a0caa9`, `native/cpu/bm.cpp`, lines 45–56 (eligible and allowed are separate).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.ConditionalProposal

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {I : Type*} (pool : S → Finset I) (step : S → I → S)

/-! ## A. A counted attempt -/

/-- Choose uniformly from `pool x`, the eligible choices at `x`, and take the specified outcome.
This counts an eligible rejection as a hold (`native/cpu/bm.cpp`, lines 45–56). -/
noncomputable def kernel : Kernel S S where
  toFun x := ((pool x).card : ℝ≥0∞)⁻¹ • ∑ i ∈ pool x, Measure.dirac (step x i)
  measurable' := measurable_of_countable _

lemma isMarkovKernel (hne : ∀ x, (pool x).Nonempty) : IsMarkovKernel (kernel pool step) where
  isProbabilityMeasure x := ⟨by
    simp [kernel, _root_.sum_apply, smul_eq_mul, ENNReal.inv_mul_cancel, (hne x).card_pos.ne']⟩

/-- The denominator counts all eligible choices, not just those leading to a change. -/
lemma kernel_singleton [DecidableEq S] (x y : S) : kernel pool step x {y} =
    (((pool x).filter fun i ↦ step x i = y).card : ℝ≥0∞) / (pool x).card := by
  simp [kernel, _root_.sum_apply, Set.indicator, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-! ## B. Reverse transitions -/

/-- Equal eligibility counts and a bijection of off-diagonal transition fibers imply symmetry.
There is no need to identify the individual causes of a hold in the reverse step. -/
lemma singleton_symm (hcard : ∀ x y, (pool x).card = (pool y).card)
    (rev : I → I) (hrev : Function.Involutive rev)
    (hevent : ∀ {x y}, x ≠ y → ∀ i, i ∈ pool x → step x i = y →
      rev i ∈ pool y ∧ step y (rev i) = x)
    (x y : S) : kernel pool step x {y} = kernel pool step y {x} := by
  classical
  by_cases h : x = y
  · subst y
    rfl
  have forward {a b : S} (hab : a ≠ b) (i : I)
      (hi : i ∈ (pool a).filter fun j ↦ step a j = b) :
      rev i ∈ (pool b).filter fun j ↦ step b j = a := by
    obtain ⟨held, reaches⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr (hevent hab i held reaches)
  have hc := Finset.card_nbij' rev rev (forward h) (forward (Ne.symm h))
    (fun i _ ↦ hrev i) (fun i _ ↦ hrev i)
  rw [kernel_singleton, kernel_singleton, hc, hcard x y]

/-- An eligible-attempt kernel with paired reverse fibers and a common positive number of
choices preserves the uniform law, without assumptions on communicating classes (§1.6). -/
lemma invariant (μ : Measure S) (hμ : ∀ x y : S, μ {x} = μ {y})
    (hne : ∀ x, (pool x).Nonempty) (hcard : ∀ x y, (pool x).card = (pool y).card)
    (rev : I → I) (hrev : Function.Involutive rev)
    (hevent : ∀ {x y}, x ≠ y → ∀ i, i ∈ pool x → step x i = y →
      rev i ∈ pool y ∧ step y (rev i) = x) : (kernel pool step).Invariant μ := by
  let := isMarkovKernel pool step hne
  apply Kernel.IsReversible.invariant
  exact Kernel.isReversible_iff_singleton.mpr fun x y ↦
    congrArg₂ (· * ·) (hμ x y) (singleton_symm pool step hcard rev hrev hevent x y)

end ProbabilityTheory.ConditionalProposal
