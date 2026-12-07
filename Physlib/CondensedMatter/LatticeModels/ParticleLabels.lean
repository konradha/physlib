/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.FixedInventory
public import Mathlib.Data.Fintype.Perm

/-!
# Tracking particles in a three-species mixture

Forgetting particle identifiers gives every species configuration the same multiplicity.

## i. Overview

The t154 mixture has three occupied species and one vacancy label. Number the particles
within each species: these are precisely the contiguous species blocks of the tagged simulator,
with the starting offset of each block subtracted. Empty sites carry no identifier.
Restricting to legal configurations does not change the multiplicity above any legal state.

## ii. Key results

- `card_labels` counts the assignments of unique tags to a species configuration.
- `transport` moves the tags with the particles in a site transposition.

## iii. Table of contents

- A. Enumeration of the occupied sites

## iv. References

- Darst, Reichman and Biroli, §II, for the fixed t154 inventories. [ref: darst_lattice_2010]
-/

@[expose] public section

namespace Physlib.CondensedMatter.ParticleLabels

open FixedInventory

/-! ## A. Enumeration of the occupied sites -/

variable {S : Type} [Fintype S] {n : Fin 4 → ℕ}

/-- A bijective numbering of the particles *within* each occupied species of Darst et al., §II. -/
abbrev Labels (σ : State S n) := (a : Fin 3) → {x : S // σ.val x = a.succ} ≃ Fin (n a.succ)

/-- The number of ways to tag a microscopic t154 packing depends only on the three inventories. -/
lemma card_labels [DecidableEq S] (σ : State S n) :
    Fintype.card (Labels σ) = ∏ a : Fin 3, (n a.succ).factorial := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro a _
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [card_eq])), card_eq]

variable [DecidableEq S]

/-- Swapping two sites also swaps their particle identifiers, without renumbering either species
(Darst et al., §II, for the microscopic particle displacements). -/
def transport (x y : S) (σ : State S n) : Labels σ ≃ Labels (swap x y σ) :=
  Equiv.piCongrRight fun a ↦ Equiv.equivCongr
    ((Equiv.swap x y).subtypeEquiv (p := fun z ↦ σ.val z = a.succ)
      (q := fun z ↦ (swap x y σ).val z = a.succ) (fun z ↦ by simp [swap])) (Equiv.refl _)

/-- Reading a transported tag at the new site reads the old tag at the opposite endpoint. -/
lemma transport_apply (x y : S) (σ : State S n) (ℓ : Labels σ) (a : Fin 3)
    (z : {i : S // (swap x y σ).val i = a.succ}) :
    transport x y σ ℓ a z = ℓ a ⟨Equiv.swap x y z.val, z.property⟩ := rfl

end Physlib.CondensedMatter.ParticleLabels
