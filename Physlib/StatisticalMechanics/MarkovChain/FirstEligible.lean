/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.StatisticalMechanics.MarkovChain.ConditionalProposal
public import Mathlib.Probability.UniformOn

/-!
# The first eligible draw

A counted attempt is not a single raw draw: all preceding redraws must be summed out.

## i. Overview

Fix the departure state until the first eligible draw. With independent uniform raw indices,
the event of exactly `k` redraws and an eligible move to `y` is a rectangle: the first `k`
indices miss the pool and the last index hits its fiber over `y`. Its mass is geometric in `k`.
The sum equals the counted transition probability, including eligible rejections when `y = x`.

## ii. Key results

- `kernel_singleton_eq_firstHits` relates the eligible kernel to independent raw prefixes.

## iii. Table of contents

- A. Summing over the raw clock

## iv. References

- Levin, Peres and Wilmer, §1.1 (transition probabilities). [ref: levin_peres_wilmer_2009]
- Alternate BM sampler, `lattice-exploration` revision `2a0caa9`, `native/cpu/bm.cpp:45–56`.
-/

@[expose] public section

namespace ProbabilityTheory.ConditionalProposal

open MeasureTheory
open scoped ENNReal

/-! ## A. Summing over the raw clock -/

/-- Sum over every possible number of failed eligibility tests in `bm.cpp:45–56`. The factor
on the right measures a fresh uniform index; failures leave `x` fixed (Levin et al., §1.1). -/
lemma kernel_singleton_eq_firstHits {I S : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq S] (pool : S → Finset I) (step : S → I → S) (x y : S) (h : (pool x).Nonempty) :
    let μ := uniformOn (Set.univ : Set I)
    kernel pool step x {y} = ∑' k : ℕ, ((Measure.pi fun _ : Fin k ↦ μ).prod μ)
      ((Set.univ.pi fun _ ↦ (pool x : Set I)ᶜ) ×ˢ ↑((pool x).filter (step x · = y))) := by
  obtain ⟨i, _⟩ := h
  let : Nonempty I := ⟨i⟩
  let μ := uniformOn (Set.univ : Set I)
  have mass (f : Finset I) : μ f = (f.card : ℝ≥0∞) / Fintype.card I := by
    simp only [μ, uniformOn_univ, Measure.count_apply_finset]
  have le : μ (pool x) ≤ 1 := (measure_mono (Set.subset_univ _) : μ (pool x) ≤ _).trans_eq
    (measure_univ (μ := μ))
  have hn : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only
  rw [kernel_singleton]
  simp only [Measure.prod_prod, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  change _ = (1 - μ (pool x : Set I)ᶜ)⁻¹ * μ _
  rw [prob_compl_eq_one_sub (pool x).measurableSet, ENNReal.sub_sub_cancel ENNReal.one_ne_top le,
    mass, mass, ENNReal.inv_div (Or.inl (by finiteness)) (Or.inl hn)]
  simp only [div_eq_mul_inv]
  rw [show ∀ a b c : ℝ≥0∞, a * b⁻¹ * (c * a⁻¹) = a * a⁻¹ * (c * b⁻¹) from
    fun _ _ _ ↦ by ac_rfl, ENNReal.mul_inv_cancel hn (by finiteness), one_mul]

end ProbabilityTheory.ConditionalProposal
