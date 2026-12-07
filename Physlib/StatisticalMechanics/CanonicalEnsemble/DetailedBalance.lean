/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.Mathematics.ForMathlib.Kernel.FiniteReversible
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!
# Detailed balance for a finite canonical ensemble

Unnormalized Boltzmann weights suffice to check detailed balance.

## i. Overview

On a finite counting space, the canonical mass of a microstate is its Boltzmann weight
divided by the partition function. This common factor preserves equality of opposing fluxes.

## ii. Key results

- `isReversible_μProd_of_boltzmann_balance` gives reversibility of the canonical measure.
- `invariant_μProd_of_boltzmann_balance` gives stationarity for a Markov kernel.

## iii. Table of contents

- A. Balance of Boltzmann fluxes

## iv. References

- N. Metropolis et al., [Equation of State Calculations by Fast Computing Machines](
  https://doi.org/10.1063/1.1699114), §II, Eq. (5): net flow between two states.
  [ref: metropolis_1953]
-/

public section

namespace CanonicalEnsemble

open MeasureTheory ProbabilityTheory Temperature

/-! ## A. Balance of Boltzmann fluxes -/

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] (kB : BoltzmannConstant) (T : Temperature)
  {κ : Kernel ι ι}

/-- Balancing the unnormalized flux between each pair of microstates gives detailed balance. -/
lemma isReversible_μProd_of_boltzmann_balance
    (h : ∀ i j, ENNReal.ofReal (Real.exp (- T.β kB * 𝓒.energy i)) * κ i {j} =
      ENNReal.ofReal (Real.exp (- T.β kB * 𝓒.energy j)) * κ j {i}) :
    κ.IsReversible (𝓒.μProd kB T) := by
  apply Kernel.isReversible_iff_singleton.mpr
  intro i j
  have mass (x : ι) : 𝓒.μProd kB T {x} =
      (ENNReal.ofReal (𝓒.mathematicalPartitionFunction kB T))⁻¹ *
      ENNReal.ofReal (Real.exp (- T.β kB * 𝓒.energy x)) := by
    rw [← ofReal_measureReal (μ := 𝓒.μProd kB T) (s := {x}), μProd_of_fintype, probability,
      ENNReal.ofReal_div_of_pos (𝓒.mathematicalPartitionFunction_pos kB T), div_eq_mul_inv]
    exact mul_comm _ _
  simp only [mass, mul_assoc, h i j]

/-- A Markov transition satisfying Boltzmann balance preserves the canonical probability measure. -/
lemma invariant_μProd_of_boltzmann_balance [IsMarkovKernel κ]
    (h : ∀ i j, ENNReal.ofReal (Real.exp (- T.β kB * 𝓒.energy i)) * κ i {j} =
      ENNReal.ofReal (Real.exp (- T.β kB * 𝓒.energy j)) * κ j {i}) :
    κ.Invariant (𝓒.μProd kB T) :=
  (𝓒.isReversible_μProd_of_boltzmann_balance kB T h).invariant

end CanonicalEnsemble
