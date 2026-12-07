/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezard
public import Physlib.CondensedMatter.LatticeModels.ParticleLabels

/-!
# Forgetting the tags of a legal packing

The uniform ensemble on tagged packings projects to the uniform ensemble on species packings.

## i. Overview

Tags distinguish particles in displacement measurements, but the constraint sees only species.
Each legal packing admits the same number of tag assignments because all three inventories are
fixed. Summing over those assignments cancels their contribution to the partition function.

## ii. Key results

- `map_forget_tags` identifies the two equilibrium laws under the forgetful map.

## iii. Table of contents

- A. Tagged equilibrium and its projection

## iv. References

- Darst, Reichman and Biroli, §II, for the fixed t154 mixture. [ref: darst_lattice_2010]
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open MeasureTheory ParticleLabels

/-! ## A. Tagged equilibrium and its projection -/

variable (L : ℕ) [NeZero L] (n : Fin 4 → ℕ)

/-- A legal species packing together with its within-species particle numbers
(Darst et al., §II; compare the fixed tag blocks in `native/common/bm.hpp`, lines 21–24). -/
abbrev TaggedState := (σ : State L n) × Labels σ.val

instance : MeasurableSpace (TaggedState L n) := ⊤
instance : MeasurableSingletonClass (TaggedState L n) := ⟨fun _ ↦ trivial⟩

/-- The counting canonical ensemble for legal tagged t154 packings (Darst et al., §II). -/
noncomputable abbrev taggedEnsemble : CanonicalEnsemble (TaggedState L n) :=
  CanonicalEnsemble.ofFiniteEnergy fun _ ↦ 0

lemma tagged_μProd_singleton (kB : BoltzmannConstant) (T : Temperature) (τ : TaggedState L n) :
    ((taggedEnsemble L n).μProd kB T).real {τ} = (Fintype.card (TaggedState L n) : ℝ)⁻¹ :=
  CanonicalEnsemble.μProd_zeroEnergy_singleton kB T τ

/-- Forgetting particle numbers preserves the equilibrium law, not the information needed for
single-particle trajectories (Darst et al., §II). -/
lemma map_forget_tags (kB : BoltzmannConstant) (T : Temperature) :
    ((taggedEnsemble L n).μProd kB T).map (fun τ : TaggedState L n ↦ τ.1) =
      (ensemble L n).μProd kB T := by
  classical
  apply Measure.ext_of_singleton
  intro σ
  let embed : Labels σ.val ↪ TaggedState L n :=
    Function.Embedding.sigmaMk (β := fun s : State L n ↦ Labels s.val) σ
  let fiber := Finset.univ.map embed
  have hf : (fun τ : TaggedState L n ↦ τ.1) ⁻¹' {σ} = (↑fiber : Set (TaggedState L n)) := by
    apply Set.ext
    rintro ⟨s, ℓ⟩
    change s = σ ↔ (⟨s, ℓ⟩ : TaggedState L n) ∈ Finset.univ.map embed
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨ℓ, rfl⟩
    · rintro ⟨_, h⟩; exact (congrArg Sigma.fst h).symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hf]
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← sum_measureReal_singleton fiber, μProd_singleton]
  simp only [tagged_μProd_singleton, Finset.sum_const, nsmul_eq_mul, fiber, Finset.card_map,
    Finset.card_univ, card_labels]
  have hc : Fintype.card (TaggedState L n) = Fintype.card (State L n) * ∏ a : Fin 3,
      (n a.succ).factorial := by
    rw [Fintype.card_sigma]
    exact Finset.sum_const_nat (fun _ _ ↦ card_labels _)
  rw [hc, Nat.cast_mul, mul_inv_rev]
  have hp : (∏ a : Fin 3, (n a.succ).factorial : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun _ _ ↦ Nat.factorial_ne_zero _
  field_simp

end Physlib.CondensedMatter.BiroliMezard
