/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.FixedInventory
public import Physlib.CondensedMatter.LatticeModels.PeriodicCubic
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite

/-!
# Three-species Biroli–Mézard packing

The t154 mixture has a hard local packing constraint and a fixed particle inventory.

## i. Overview

A site is empty (`0`) or has species `1`, `2`, or `3`. An occupied site of species `s`
allows at most `s` occupied signed neighbors. A forbidden packing is absent from the sample
space: no infinite real energy is needed. The microstates here record **species**, not
particle tags, so they do not represent tagged trajectories.

## ii. Key results

- `allowedAt` checks a site of a raw configuration, without assuming legality or inventory.
- `t154Inventory` gives the exact 10:50:40 mixture, with no density rounding.
- `μProd_singleton` gives the uniform canonical probability of a legal species configuration.

## iii. Table of contents

- A. Packing and inventory
- B. Uniform canonical target
- C. Legal transpositions

## iv. References

- Darst, Reichman and Biroli, [§II, Model](https://arxiv.org/abs/0911.0479): t154 packing,
  composition and canonical translations. [ref: darst_lattice_2010]
- Biroli and Mézard, p. 1: the hard density constraint. [ref: biroli_lattice_2002]
- Alternate implementation: `lattice-exploration` revision `2a0caa9`, `native/common/bm.hpp`,
  lines 17–24 (particle tags) and 101–122 (full packing check).
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open PeriodicCubic MeasureTheory Temperature

/-! ## A. Packing and inventory -/

variable {L : ℕ}

/-- Occupied signed neighbors in the shell of Darst–Reichman–Biroli, §II. -/
def occupiedNeighbors (σ : Site L → Fin 4) (x : Site L) : ℕ :=
  ∑ v : Fin 3 × Bool, if σ (signedStep x v) = 0 then 0 else 1

/-- Darst–Reichman–Biroli, §II: vacancies are unrestricted; species `s` allows at most
`s` occupied neighbors. -/
def allowedAt (σ : Site L → Fin 4) (x : Site L) : Bool :=
  σ x == 0 || decide (occupiedNeighbors σ x ≤ (σ x).val)

/-- Species of tag `tag` for `10*q` particles, on the source's domain `0 ≤ tag ≤ 10*q`.
The alternate `native/common/bm.hpp`, lines 21–24, reserves tag zero for a vacancy. -/
def speciesOfTag (q tag : ℕ) : Fin 4 :=
  if tag = 0 then 0 else if tag ≤ q then 1 else if tag ≤ 6 * q then 2 else 3

/-- Inventory of the t154 mixture of Darst–Reichman–Biroli, §II, with `10*q` particles in
`L³` sites. The physical parameters satisfy `0 < q` and `10*q ≤ L³`. -/
def t154Inventory (L q : ℕ) : Fin 4 → ℕ := ![L ^ 3 - 10 * q, q, 5 * q, 4 * q]

variable (L) [NeZero L] (n : Fin 4 → ℕ)

/-- Legal, fixed-inventory species configurations for the canonical ensemble of
Darst–Reichman–Biroli, §II; specialize `n` to `t154Inventory L q` for their mixture. -/
abbrev State := {σ : FixedInventory.State (Site L) n // ∀ x, allowedAt σ.val x = true}

/-! ## B. Uniform canonical target -/

/-- Canonical ensemble at zero energy on the legal set (Darst–Reichman–Biroli, §II). -/
noncomputable abbrev ensemble : CanonicalEnsemble (State L n) :=
  CanonicalEnsemble.ofFiniteEnergy (fun _ => 0)

/-- Every legal species state carries the same mass, independent of temperature. -/
lemma μProd_singleton (kB : BoltzmannConstant) (T : Temperature) (σ : State L n) :
    ((ensemble L n).μProd kB T).real {σ} = (Fintype.card (State L n) : ℝ)⁻¹ :=
  CanonicalEnsemble.μProd_zeroEnergy_singleton kB T σ

/-! ## C. Legal transpositions -/

variable {L n}

/-- Keep the post-swap state exactly when it is legal (Darst–Reichman–Biroli, §II). -/
def legalSwap (a b : Site L) (σ : State L n) : State L n :=
  if h : ∀ x, allowedAt (FixedInventory.swap a b σ.val).val x = true then
    ⟨FixedInventory.swap a b σ.val, h⟩ else σ

lemma legalSwap_eq_iff (a b : Site L) {σ τ : State L n} (hne : σ ≠ τ) :
    legalSwap a b σ = τ ↔ FixedInventory.swap a b σ.val = τ.val := by
  unfold legalSwap
  split
  · exact Subtype.ext_iff
  · rename_i h
    refine ⟨fun he => (hne he).elim, fun he => (h ?_).elim⟩
    rw [he]
    exact τ.property

end Physlib.CondensedMatter.BiroliMezard
