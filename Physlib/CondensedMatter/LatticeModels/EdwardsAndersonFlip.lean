/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.EdwardsAnderson

/-!
# Single-spin energy change in the Edwards–Anderson model

The change in the integer Hamiltonian under one spin flip is determined by six indexed bonds.

## i. Overview

For each axis there is one outgoing bond and one incoming bond. At side length two these
bonds reach the same neighbor but have independent coupling entries. The formula excludes
side length one: reversing the spin at both ends of a loop does not change its energy.

## ii. Key results

- `energy_flip_sub` identifies the full energy difference with twice the spin times its local field.
- `energy_flip_sub_eq_unsatisfied` expresses that difference using the six incident bond bits.

## iii. Table of contents

- A. Flip and local field
- B. Unsatisfied-bond count

## iv. References

- Janus Collaboration, §II A, Eq. (1): the fixed-disorder Hamiltonian.
  [ref: baity_jesi_critical_2013]
- `models/ea/ea_device_core.hpp`, lines 48–65: the six unsatisfied bits and flip cost;
  lines 93–101: the full positive-bond sum. See also `ea_oracle.cpp`, lines 58–81,
  for the two-site-periodic-axis convention.
-/

@[expose] public section

namespace Physlib.CondensedMatter.EdwardsAnderson

open PeriodicCubic

variable {L : ℕ}

/-! ## A. Flip and local field -/

/-- Reverse just the spin at `i` in Janus, §II A, Eq. (1). -/
def flip (i : Site L) (σ : Site L → Bool) (x : Site L) : Bool :=
  if x = i then !(σ x) else σ x

@[simp] lemma flip_flip (i : Site L) (σ : Site L → Bool) : flip i (flip i σ) = σ := by
  funext x
  by_cases hx : x = i <;> simp [flip, hx]

variable (J : Site L → Fin 3 → Bool) (σ : Site L → Bool) (i : Site L)

/-- The field at `i` from the incident bonds of Janus, §II A, Eq. (1). The incoming bond
along `d` is stored at `negStep i d`, not at `i`. -/
def localField : ℤ := ∑ d : Fin 3,
  (sign (J i d) * sign (σ (posStep i d)) + sign (J (negStep i d) d) * sign (σ (negStep i d)))

private lemma bond_flip_sub (hL : 2 ≤ L) (d : Fin 3) (x : Site L) :
    sign (J x d) * sign (σ x) * sign (σ (posStep x d)) -
      sign (J x d) * sign (flip i σ x) * sign (flip i σ (posStep x d)) =
    (if x = i then 2 * sign (σ i) * (sign (J i d) * sign (σ (posStep i d))) else 0) +
    (if x = negStep i d then
      2 * sign (σ i) * (sign (J (negStep i d) d) * sign (σ (negStep i d))) else 0) := by
  have : Fact (1 < L) := ⟨hL⟩
  have hp : posStep i d ≠ i := fun h => by
    simpa [posStep, signedStep] using congrFun h d
  have hend : posStep x d = i ↔ x = negStep i d :=
    ⟨fun h => by rw [← h, negStep_posStep], fun h => by rw [h, posStep_negStep]⟩
  have sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide
  by_cases hx : x = i
  · subst x
    simp [flip, hp, hend.not.mp hp, sign_not]
    ring
  · by_cases he : x = negStep i d
    · subst x
      simp [flip, hx, sign_not]
      ring
    · simp [flip, hx, he, hend.not.mpr he]

/-- The six-term local field gives the change in the full Hamiltonian of Janus, §II A, Eq. (1),
including both parallel bonds when `L = 2`. -/
lemma energy_flip_sub [NeZero L] (hL : 2 ≤ L) :
    energy J (flip i σ) - energy J σ = 2 * sign (σ i) * localField J σ i := by
  simp only [energy, neg_sub_neg, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [bond_flip_sub J σ i hL]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    localField, Finset.mul_sum, mul_add]

/-! ## B. Unsatisfied-bond count -/

/-- Number of incident bonds whose coupling times both spins is negative. The two XORs per
axis are the pre-flip bits in `ea_device_core.hpp`, lines 59–64 (Janus, §II A, Eq. (1)). -/
def incidentUnsatisfied : ℕ := ∑ d : Fin 3,
  ((σ i ^^ J i d ^^ σ (posStep i d)).toNat + (σ i ^^ J (negStep i d) d ^^ σ (negStep i d)).toNat)

private lemma twice_sign_product (a b c : Bool) :
    2 * sign a * (sign b * sign c) = 2 - 4 * ((a ^^ b ^^ c).toNat : ℤ) := by
  cases a <;> cases b <;> cases c <;> decide

/-- If `u` incident bonds were unsatisfied before the flip, its cost is `12 - 4u`, as in
`ea_device_core.hpp`, lines 48–49. This is an integer identity, not an acceptance rule. -/
lemma energy_flip_sub_eq_unsatisfied [NeZero L] (hL : 2 ≤ L) :
    energy J (flip i σ) - energy J σ = 12 - 4 * (incidentUnsatisfied J σ i : ℤ) := by
  rw [energy_flip_sub J σ i hL]
  simp only [localField, incidentUnsatisfied, Nat.cast_sum, Nat.cast_add, Finset.mul_sum,
    mul_add, twice_sign_product]
  simp only [Fin.sum_univ_three]
  ring

end Physlib.CondensedMatter.EdwardsAnderson
