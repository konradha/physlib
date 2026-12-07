/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.PeriodicCubic
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!
# Edwards–Anderson spin glass

The energy of a spin configuration is an integer for each fixed field of bimodal bonds.

## i. Overview

A bit encodes a sign: `false` is `+1` and `true` is `-1`, for both bonds and spins.
The sum uses the three positive-axis bonds at every site, even when two indexed bonds
have the same endpoints. The canonical ensemble counts spin configurations, not bond fields:
its normalized measure is conditional on the specified disorder.

## ii. Key results

- `energy_globalReversal` proves that reversing every spin preserves the energy.
- `μProd_singleton` gives the normalized Boltzmann weight of one spin configuration.

## iii. Table of contents

- A. Integer Hamiltonian
- B. Finite ensemble at fixed disorder

## iv. References

- Janus Collaboration, §II A, Eq. (1): the nearest-neighbor Hamiltonian for fixed bonds.
  [ref: baity_jesi_critical_2013]
-/

@[expose] public section

namespace Physlib.CondensedMatter.EdwardsAnderson

open PeriodicCubic MeasureTheory Temperature

/-! ## A. Integer Hamiltonian -/

/-- The sign of a bimodal bond or spin in Janus, §II A, Eq. (1), encoded by a bit. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

variable {L : ℕ} [NeZero L] (J : Site L → Fin 3 → Bool)

/-- The negative sum of coupling times both endpoint spins, over all positive-axis bonds
(Janus, §II A, Eq. (1)). -/
def energy (σ : Site L → Bool) : ℤ :=
  -(∑ x : Site L, ∑ d : Fin 3, sign (J x d) * sign (σ x) * sign (σ (posStep x d)))

/-- In zero external field a global reversal changes both signs on every bond. -/
lemma energy_globalReversal (σ : Site L → Bool) : energy J (fun x => !(σ x)) = energy J σ := by
  have sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide
  simp only [energy, sign_not, mul_neg, neg_mul, neg_neg]

/-! ## B. Finite ensemble at fixed disorder -/

/-- The finite counting ensemble for the fixed bonds of Janus, §II A, Eq. (1), with unit
phase-space factor. The spins carry the usual product of discrete Boolean measurable spaces. -/
noncomputable def ensemble : CanonicalEnsemble (Site L → Bool) where
  energy := fun σ => (energy J σ : ℝ)
  dof := 0
  μ := Measure.count
  energy_measurable := measurable_of_countable _

instance : CanonicalEnsemble.IsFinite (ensemble J) where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

/-- The canonical mass of a configuration is normalized over spins at the same fixed bonds. -/
lemma μProd_singleton (kB : BoltzmannConstant) (T : Temperature) (σ : Site L → Bool) :
    ((ensemble J).μProd kB T).real {σ} = Real.exp (-(T.β kB : ℝ) * (energy J σ : ℝ)) /
      ∑ τ : Site L → Bool, Real.exp (-(T.β kB : ℝ) * (energy J τ : ℝ)) := by
  have h (τ : Site L → Bool) : (ensemble J).energy τ = (energy J τ : ℝ) := rfl
  simp only [CanonicalEnsemble.μProd_of_fintype, CanonicalEnsemble.probability,
    CanonicalEnsemble.mathematicalPartitionFunction_of_fintype, h]

end Physlib.CondensedMatter.EdwardsAnderson
