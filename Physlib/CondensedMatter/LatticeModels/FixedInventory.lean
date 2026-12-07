/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Mathlib.Data.Fintype.BigOperators

/-!
# Fixed inventories on a finite lattice

Count each species, including vacancies, before constructing the ensemble.

## i. Overview

A permutation of sites transports microscopic labels without changing their multiplicities.
In particular, a proposed transposition stays in the same fixed-composition state space.
This does not require checking energies, testing legality, or assuming that the move is accepted.

## ii. Key results

- `count_comp_equiv` preserves every species count.
- `swap_swap` reverses a site transposition within one inventory.
- `card_unlike` counts eligible ordered pairs for an unlike-conditioned proposal.

## iii. Table of contents

- A. Species counts and transpositions
- B. Eligible sources and pairs

## iv. References

- Darst, Reichman and Biroli, §II (fixed particle mixture). [ref: darst_lattice_2010]
- Nishikawa and Hukushima, below Eq. (1) (fixed species densities). [ref: nishikawa_lattice_2020]
-/

@[expose] public section

namespace Physlib.CondensedMatter.FixedInventory

/-! ## A. Species counts and transpositions -/

variable {S A : Type*} [Fintype S] [DecidableEq A]

/-- Multiplicity of the label `a`, including zero when it denotes a vacancy (Darst et al., §II). -/
def count (σ : S → A) (a : A) : ℕ := ∑ x, if σ x = a then 1 else 0

lemma count_comp_equiv (σ : S → A) (e : S ≃ S) (a : A) : count (σ ∘ e) a = count σ a :=
  e.sum_comp (fun x ↦ if σ x = a then 1 else 0)

/-- Microstates with prescribed counts for all labels (Nishikawa and Hukushima, Eq. (1) and
following paragraph). An inconsistent inventory gives the empty type, not a probability law. -/
abbrev State (S : Type*) [Fintype S] (n : A → ℕ) := {σ : S → A // ∀ a, count σ a = n a}

variable {n : A → ℕ}

/-- Exchange two site contents at fixed composition, whether or not either site is vacant
(Nishikawa and Hukushima, dynamics following Eq. (1)). -/
def swap [DecidableEq S] (x y : S) (σ : State S n) : State S n :=
  ⟨σ.val ∘ Equiv.swap x y, fun a ↦ (count_comp_equiv _ _ _).trans (σ.property a)⟩

@[simp] lemma swap_swap [DecidableEq S] (x y : S) (σ : State S n) :
    swap x y (swap x y σ) = σ := by
  apply Subtype.ext
  funext z
  simp [swap, Function.comp_def]

/-! ## B. Eligible sources and pairs -/

/-- Counting the fiber of one label recovers its prescribed population (Darst et al., §II). -/
lemma card_eq (σ : State S n) (a : A) : Fintype.card {x : S // σ.val x = a} = n a := by
  simpa [Fintype.card_subtype, Finset.card_filter, count] using σ.property a

/-- Number of eligible sources when empty sources are redrawn in the t154 hop dynamics. -/
lemma card_ne (σ : State S n) (a : A) :
    Fintype.card {x : S // σ.val x ≠ a} = Fintype.card S - n a := by
  rw [Fintype.card_subtype_compl, card_eq]

/-- Removing the ordered same-species pairs leaves an inventory-dependent, not a
configuration-dependent, denominator for an unlike-conditioned proposal (Darst et al., §II,
for the fixed mixture). -/
lemma card_unlike [Fintype A] (σ : State S n) :
    Fintype.card {p : S × S // σ.val p.1 ≠ σ.val p.2} = Fintype.card S ^ 2 - ∑ a, n a ^ 2 := by
  let e : {p : S × S // σ.val p.1 = σ.val p.2} ≃
      Σ a, {x : S // σ.val x = a} × {y : S // σ.val y = a} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨σ.val x, ⟨x, rfl⟩, ⟨y, h.symm⟩⟩
      invFun := fun ⟨_, x, y⟩ ↦ ⟨(x, y), x.property.trans y.property.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hx⟩, ⟨_, _⟩⟩ ↦ by cases hx; rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, card_eq, pow_two]

end Physlib.CondensedMatter.FixedInventory
