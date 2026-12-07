/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.PeriodicCubic

/-!
# Nishikawa–Hukushima lattice glass

The Hamiltonian sums squared coordination errors for two particle species.

## i. Overview

Species `0` denotes a vacancy. The occupation count uses all six signed directions, including
repeated endpoints on small tori. In contrast, the affected set of a swap counts each site once.
Energies are integers in units of the coupling `A`.

## ii. Key results

- `energy` evaluates Eq. (1) on site species.
- `energy_swap_sub` localizes the energy change to the endpoints and their neighbors.

## iii. Table of contents

- A. Hamiltonian
- B. Local energy change

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- Nishikawa and Berthier, Eq. (1) and the swap dynamics preceding Eq. (2),
  [ref: nishikawa_collective_2024].
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

/-! ## A. Hamiltonian -/

/-- Occupation variable in Nishikawa and Hukushima, Eq. (1). -/
def occupation (t : Fin 3) : ℤ := if t = 0 then 0 else 1

/-- Preferred coordination in Eq. (1): three for type 1, five for type 2.
The value at a vacancy is immaterial. -/
def preferred (t : Fin 3) : ℤ := if t = 2 then 5 else 3

variable {L : ℕ} [NeZero L]

/-- Number of occupied signed neighbors in Eq. (1), with multiplicity. -/
def coordination (σ : Site L → Fin 3) (x : Site L) : ℤ :=
  ∑ v : Fin 3 × Bool, occupation (σ (signedStep x v))

/-- A site's summand in Eq. (1) for the supplied species and coordination. -/
def ownEnergy (t : Fin 3) (m : ℤ) : ℤ := occupation t * (m - preferred t) ^ 2

/-- Energy contribution of a site in Eq. (1). -/
def siteEnergy (σ : Site L → Fin 3) (x : Site L) : ℤ := ownEnergy (σ x) (coordination σ x)

/-- Total energy `H/A` from Nishikawa and Hukushima, Eq. (1). -/
def energy (σ : Site L → Fin 3) : ℤ := ∑ x, siteEnergy σ x

/-! ## B. Local energy change -/

/-- Distinct sites in the signed neighbor shell of Eq. (1). -/
def neighbors (x : Site L) : Finset (Site L) := Finset.univ.image (signedStep x)

omit [NeZero L] in
lemma mem_neighbors_comm {x y : Site L} : x ∈ neighbors y ↔ y ∈ neighbors x := by
  suffices h : ∀ a b : Site L, a ∈ neighbors b → b ∈ neighbors a from ⟨h x y, h y x⟩
  intro a b hab
  obtain ⟨⟨d, s⟩, -, rfl⟩ := Finset.mem_image.mp hab
  cases s
  · exact Finset.mem_image.mpr ⟨(d, true), Finset.mem_univ _, posStep_negStep b d⟩
  · exact Finset.mem_image.mpr ⟨(d, false), Finset.mem_univ _, negStep_posStep b d⟩

/-- Union of both endpoints and their neighbor shells for a swap in Eq. (1). -/
def affected (a b : Site L) : Finset (Site L) := insert a (insert b (neighbors a ∪ neighbors b))

/-- Post-minus-pre sum on the deduplicated affected set for Eq. (1). -/
def affectedDelta (σ : Site L → Fin 3) (a b : Site L) : ℤ :=
  ∑ x ∈ affected a b, (siteEnergy (σ ∘ Equiv.swap a b) x - siteEnergy σ x)

omit [NeZero L] in
/-- A site outside both shells and endpoints reads exactly the same data after the swap. -/
lemma siteEnergy_swap_of_notMem (σ : Site L → Fin 3) {a b x : Site L} (hx : x ∉ affected a b) :
    siteEnergy (σ ∘ Equiv.swap a b) x = siteEnergy σ x := by
  simp only [affected, Finset.mem_insert, Finset.mem_union, not_or] at hx
  have away (v : Fin 3 × Bool) : signedStep x v ≠ a ∧ signedStep x v ≠ b := by
    have hv : signedStep x v ∈ neighbors x := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    exact ⟨fun h => hx.2.2.1 (mem_neighbors_comm.mp (h ▸ hv)),
      fun h => hx.2.2.2 (mem_neighbors_comm.mp (h ▸ hv))⟩
  simp [siteEnergy, coordination, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1,
    fun v => Equiv.swap_apply_of_ne_of_ne (away v).1 (away v).2]

/-- Exact localized energy change of any species swap, including on an axial triangle. -/
lemma energy_swap_sub (σ : Site L → Fin 3) (a b : Site L) :
    energy (σ ∘ Equiv.swap a b) - energy σ = affectedDelta σ a b := by
  rw [energy, energy, ← Finset.sum_sub_distrib]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    sub_eq_zero.mpr (siteEnergy_swap_of_notMem σ hx)

end Physlib.CondensedMatter.NishikawaHukushima
