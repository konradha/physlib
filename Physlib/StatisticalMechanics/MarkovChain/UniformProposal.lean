/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Physlib.StatisticalMechanics.MarkovChain.Metropolis

/-!
# Uniform proposals for finite canonical ensembles

One uniform index selects a deterministic move; Metropolis rejection completes the update.

## i. Overview

Distinct indices may give the same destination, including the departure state. No index is
redrawn. If each move is an involution, every index contributing to a transition contributes
to its reverse. Metropolis correction then preserves the finite ensemble's `μProd`.
This is the exact Boltzmann acceptance rule, not a rounded random-word test.

## ii. Key results

- `kernel_singleton` counts the indices giving a transition, retaining multiplicities.
- `acceptance_eq` expresses canonical Metropolis acceptance using the energy difference.
- `invariant_canonical` proves invariance for a uniform family of involutions.

## iii. Table of contents

- A. A uniform indexed move
- B. Canonical Metropolis correction

## iv. References

- N. Metropolis et al., *Equation of State Calculations by Fast Computing Machines*,
  §II (symmetric displacements, acceptance and rejection). [ref: metropolis_1953]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.UniformProposal

variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {I : Type*} [Fintype I] (move : I → S → S)

/-! ## A. A uniform indexed move -/

/-- The uniform proposal of Metropolis et al., §II, specialized to a finite family:
choose an index, not a distinct destination. [ref: metropolis_1953] -/
noncomputable def kernel : Kernel S S where
  toFun x := (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (move i x)
  measurable' := measurable_of_countable _

instance [Nonempty I] : IsMarkovKernel (kernel move) where
  isProbabilityMeasure x := ⟨by
    simp [kernel, _root_.sum_apply, smul_eq_mul, ENNReal.inv_mul_cancel,
      Fintype.card_ne_zero]⟩

/-- Proposal mass is the number of reaching indices divided by the size of the index space. -/
lemma kernel_singleton [DecidableEq S] (x y : S) : kernel move x {y} =
    ((Finset.univ.filter fun i ↦ move i x = y).card : ℝ≥0∞) / Fintype.card I := by
  simp [kernel, _root_.sum_apply, Set.indicator, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A single-index family makes a deterministic proposal. -/
lemma kernel_unit (f : S → S) (x : S) : kernel (fun _ : Unit ↦ f) x = Measure.dirac (f x) := by
  simp [kernel]

/-- Applying the same index reverses a transition, even when many indices coincide. -/
lemma singleton_symm (hm : ∀ i, Function.Involutive (move i)) (x y : S) :
    kernel move x {y} = kernel move y {x} := by
  classical
  have heq (i : I) : move i x = y ↔ move i y = x :=
    ⟨fun h ↦ h ▸ hm i x, fun h ↦ h ▸ hm i y⟩
  simp only [kernel_singleton, heq _]

/-! ## B. Canonical Metropolis correction -/

variable [Nonempty S] (C : CanonicalEnsemble S) [C.IsFinite] (kB : BoltzmannConstant)
  (T : Temperature)

/-- The normalization in `μProd` cancels from the ratio in the Metropolis test (§II). -/
lemma mass_ratio (x y : S) : C.μProd kB T {y} / C.μProd kB T {x} =
    ENNReal.ofReal (Real.exp (- T.β kB * (C.energy y - C.energy x))) := by
  rw [← ofReal_measureReal (μ := C.μProd kB T) (s := {y}),
    ← ofReal_measureReal (μ := C.μProd kB T) (s := {x}),
    C.μProd_of_fintype, C.μProd_of_fintype, ← ENNReal.ofReal_div_of_pos (C.probability_pos kB T x),
    CanonicalEnsemble.probability, CanonicalEnsemble.probability,
    div_div_div_cancel_right₀ (C.mathematicalPartitionFunction_pos kB T).ne',
    ← Real.exp_sub, mul_sub]

/-- The acceptance probability expressed in terms of the full energy difference (§II). -/
lemma acceptance_eq (x y : S) : Metropolis.acceptance (C.μProd kB T) x y =
    min 1 (ENNReal.ofReal (Real.exp (- T.β kB * (C.energy y - C.energy x)))) := by
  rw [Metropolis.acceptance, mass_ratio]

/-- The exact Metropolis kernel for a finite canonical ensemble and uniform proposal
indices, retaining all rejected mass at the departure state (§II). [ref: metropolis_1953] -/
noncomputable def canonical (move : I → S → S) : Kernel S S :=
  Metropolis.kernel (C.μProd kB T) (kernel move)

instance [Nonempty I] : IsMarkovKernel (canonical C kB T move) :=
  inferInstanceAs (IsMarkovKernel (Metropolis.kernel _ (kernel move)))

/-- State-independent uniform selection of involutions preserves the finite canonical measure
when corrected by the exact Metropolis rule. -/
lemma invariant_canonical [Nonempty I] (move : I → S → S) (hm : ∀ i, Function.Involutive (move i)) :
    (canonical C kB T move).Invariant (C.μProd kB T) := by
  apply Metropolis.invariant _ _ _ (singleton_symm move hm)
  intro x
  rw [← ofReal_measureReal (μ := C.μProd kB T) (s := {x}), C.μProd_of_fintype]
  exact ENNReal.ofReal_pos.mpr (C.probability_pos kB T x)

end ProbabilityTheory.UniformProposal
