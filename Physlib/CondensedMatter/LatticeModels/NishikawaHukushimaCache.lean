/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushima
public import Physlib.CondensedMatter.LatticeModels.PeriodicCubicShell
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cached swap energies for the Nishikawa–Hukushima glass

The potential-difference calculation agrees with the Hamiltonian on the supported geometry.

## i. Overview

The CPU hop formula treats adjacent endpoints and occupied common neighbors as mutually exclusive.
This is sound at `4 ≤ L`, but fails on axial triangles at `L = 3`. We analyze the integer formula
when the cached counts and potentials represent the current species field, not register packing,
cache maintenance, random words, or acceptance thresholds.

## ii. Key results

- `energy_exchange_sub` needs only the two endpoint energies for an occupied–occupied exchange.
- `energy_hop_sub` gives the cached potential difference with the appropriate correction.
- `cachedSwapDelta_eq_affectedDelta` covers both hop orientations, particle exchanges and holds.

## iii. Table of contents

- A. Cache quantities
- B. Update identities
- C. Cached energy change

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU algorithm: `solid-final/cpu/fast.hpp:13–20,48–51,107–119,123–146`;
  packaged side-length restrictions: `solid-final/driver.py:72–78`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

/-! ## A. Cache quantities -/

/-- The CPU `qvalue`, occupation times coordination excess in Eq. (1) (`fast.hpp:17`). -/
def charge (t : Fin 3) (m : ℤ) := occupation t * (m - preferred t)

/-- On-site part of the CPU potential (`fast.hpp:14–16`). -/
def cacheBase (t : Fin 3) (m : ℤ) := m * (m + 1) / 2 - occupation t * (preferred t + 1) * m

variable {L : ℕ} [NeZero L] (σ : Site L → Fin 3)

/-- CPU `potential` when the cache represents the current species (`fast.hpp:49–51,109–117`). -/
def potential (x : Site L) : ℤ := cacheBase (σ x) (coordination σ x) +
  ∑ v : Fin 3 × Bool, charge (σ (signedStep x v)) (coordination σ (signedStep x v))

/-- Occupied sites common to both endpoint shells, counted by `fast.hpp:139–143` for `L ≥ 4`. -/
def commonCount (a b : Site L) : ℤ := ∑ x ∈ neighbors a ∩ neighbors b, occupation (σ x)

/-- Cached CPU delta for an occupied `a` hopping to a vacant `b` (`fast.hpp:129–146`). -/
def cachedHopDelta (a b : Site L) : ℤ := 2 * (potential σ b - potential σ a -
  preferred (σ a) * coordination σ b - if b ∈ neighbors a then
    coordination σ a + coordination σ b - 2 * preferred (σ a) else commonCount σ a b)

/-! ## B. Update identities -/

/-- Adjacency indicator for expanding the neighboring charges in the CPU potential. -/
private def edge (a x : Site L) : ℤ := if x ∈ neighbors a then 1 else 0

omit [NeZero L] in
private lemma edge_comm (a b : Site L) : edge a b = edge b a := by
  simp only [edge, mem_neighbors_comm (x := b) (y := a)]

private lemma shell_sum (hL : 3 ≤ L) (x : Site L) (f : Site L → ℤ) :
    ∑ v : Fin 3 × Bool, f (signedStep x v) = ∑ z, edge x z * f z := by
  have h (z : Site L) : edge x z * f z = if z ∈ neighbors x then f z else 0 := by
    by_cases hz : z ∈ neighbors x <;> simp [edge, hz]
  simp only [h]
  rw [Fintype.sum_ite_mem (neighbors x) f, neighbors,
    Finset.sum_image (signedStep_injective hL x).injOn]

private lemma coordination_sum (hL : 3 ≤ L) (x : Site L) :
    coordination σ x = ∑ z, edge x z * occupation (σ z) := shell_sum hL x (occupation ∘ σ)

omit [NeZero L] in
private lemma edge_self (hL : 2 ≤ L) (a : Site L) : edge a a = 0 := by
  have h : a ∉ neighbors a := fun ha => by
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp ha
    exact signedStep_ne_self hL a v h
  simp [edge, h]

private lemma common_sum (a b : Site L) :
    ∑ x, edge a x * edge b x * occupation (σ x) = commonCount σ a b := by
  unfold commonCount
  rw [← Fintype.sum_ite_mem (neighbors a ∩ neighbors b)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : x ∈ neighbors a <;> by_cases hb : x ∈ neighbors b <;> simp [edge, ha, hb]

omit [NeZero L] in
private lemma common_eq_zero (hL : 4 ≤ L) {a b : Site L} (hab : b ∈ neighbors a) :
    commonCount σ a b = 0 := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hab
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hy
  exact (signedStep_signedStep_ne hL a d e f hf).elim

private lemma coordination_hop (hL : 3 ≤ L) {a b : Site L} (ha : σ a ≠ 0) (hb : σ b = 0)
    (x : Site L) :
    coordination (σ ∘ Equiv.swap a b) x = coordination σ x + edge b x - edge a x := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have occ (z : Site L) : occupation (σ (Equiv.swap a b z)) =
      occupation (σ z) + (if z = b then 1 else 0) - (if z = a then 1 else 0) := by
    by_cases h : z = a
    · subst z; simp [ha, hb, hab, occupation]
    by_cases k : z = b
    · subst z; simp [ha, hb, hab.symm, occupation]
    simp [h, k, Equiv.swap_apply_of_ne_of_ne h k]
  rw [coordination_sum _ hL, coordination_sum σ hL]
  simp [Function.comp_apply, occ, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, edge_comm x b, edge_comm x a]

/-- The contribution from changing only the coordination (and not yet the species) at a site. -/
private def coordDelta (a b x : Site L) : ℤ :=
  2 * (edge b x * charge (σ x) (coordination σ x)) -
    2 * (edge a x * charge (σ x) (coordination σ x)) +
    (edge b x * occupation (σ x) + edge a x * occupation (σ x)) -
    2 * (edge a x * edge b x * occupation (σ x))

omit [NeZero L] in
private lemma ownEnergy_coord_sub (a b x : Site L) :
    ownEnergy (σ x) (coordination σ x + edge b x - edge a x) - siteEnergy σ x =
      coordDelta σ a b x := by
  by_cases ha : x ∈ neighbors a <;> by_cases hb : x ∈ neighbors b <;>
    simp only [ownEnergy, coordDelta, siteEnergy, charge, edge, ha, hb, ite_true, ite_false] <;>
      ring

private lemma site_hop_sub (hL : 4 ≤ L) {a b : Site L} (ha : σ a ≠ 0) (hb : σ b = 0)
    (x : Site L) : siteEnergy (σ ∘ Equiv.swap a b) x - siteEnergy σ x = coordDelta σ a b x +
      (if x = b then (coordination σ b - edge a b - preferred (σ a)) ^ 2 else 0) -
      (if x = a then (coordination σ a + edge b a - preferred (σ a)) ^ 2 else 0) := by
  rw [← ownEnergy_coord_sub]
  unfold siteEnergy
  rw [coordination_hop σ (by omega) ha hb]
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  by_cases hx : x = a
  · subst x; simp [ownEnergy, occupation, ha, hb, hab, edge_self (by omega : 2 ≤ L)]
  by_cases hy : x = b
  · subst x; simp [ownEnergy, occupation, ha, hb, hab.symm, edge_self (by omega : 2 ≤ L)]
  simp [hx, hy, Equiv.swap_apply_of_ne_of_ne hx hy]

private lemma sum_coordDelta (hL : 3 ≤ L) (a b : Site L) :
    ∑ x, coordDelta σ a b x =
      2 * (potential σ b - cacheBase (σ b) (coordination σ b)) -
      2 * (potential σ a - cacheBase (σ a) (coordination σ a)) +
      (coordination σ b + coordination σ a) - 2 * commonCount σ a b := by
  have h (x : Site L) := shell_sum hL x (fun z => charge (σ z) (coordination σ z))
  simp only [potential, add_sub_cancel_left, coordDelta, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, common_sum]
  rw [h a, h b, ← coordination_sum σ hL a, ← coordination_sum σ hL b]

/-! ## C. Cached energy change -/

/-- Occupied–occupied swaps do not change any occupancy mask (`fast.hpp:125–128`). -/
lemma energy_exchange_sub {a b : Site L} (ha : σ a ≠ 0) (hb : σ b ≠ 0) :
    energy (σ ∘ Equiv.swap a b) - energy σ =
      ownEnergy (σ b) (coordination σ a) + ownEnergy (σ a) (coordination σ b) -
      siteEnergy σ a - siteEnergy σ b := by
  by_cases hab : a = b
  · subst b; simp [siteEnergy]
  have occ (x : Site L) : occupation (σ (Equiv.swap a b x)) = occupation (σ x) := by
    by_cases hx : x = a
    · simp [hx, occupation, ha, hb]
    by_cases hy : x = b
    · simp [hy, occupation, ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  have coord (x : Site L) : coordination (σ ∘ Equiv.swap a b) x = coordination σ x := by
    simp only [coordination, Function.comp_apply, occ]
  have h (x : Site L) : siteEnergy (σ ∘ Equiv.swap a b) x - siteEnergy σ x =
      (if x = a then ownEnergy (σ b) (coordination σ a) - siteEnergy σ a else 0) +
      (if x = b then ownEnergy (σ a) (coordination σ b) - siteEnergy σ b else 0) := by
    by_cases hx : x = a
    · simp [hx, siteEnergy, coord, hab]
    by_cases hy : x = b
    · simp [hy, siteEnergy, coord, Ne.symm hab]
    simp [hx, hy, siteEnergy, coord, Equiv.swap_apply_of_ne_of_ne hx hy]
  simp only [energy, ← Finset.sum_sub_distrib, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

private lemma twice_cacheBase (t : Fin 3) (m : ℤ) : 2 * cacheBase t m =
    m * (m + 1) - 2 * occupation t * (preferred t + 1) * m := by
  have h := Int.ediv_mul_cancel (Int.two_dvd_mul_add_one m)
  unfold cacheBase
  linear_combination h

/-- The potential formula in `fast.hpp:129–146` gives the full hop energy difference for
`L ≥ 4`. It is not asserted for `L = 3`, where adjacent sites can share a neighbor. -/
lemma energy_hop_sub (hL : 4 ≤ L) {a b : Site L} (ha : σ a ≠ 0) (hb : σ b = 0) :
    energy (σ ∘ Equiv.swap a b) - energy σ = cachedHopDelta σ a b := by
  rw [energy, energy, ← Finset.sum_sub_distrib]
  simp only [site_hop_sub σ hL ha hb, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_coordDelta σ (by omega)]
  have h₁ := twice_cacheBase (σ a) (coordination σ a)
  have h₂ := twice_cacheBase (σ b) (coordination σ b)
  simp [occupation, ha, hb] at h₁ h₂
  unfold cachedHopDelta
  rw [edge_comm b a]
  by_cases h : b ∈ neighbors a
  · simp only [h, ite_true, edge, common_eq_zero σ hL h, hb]; linear_combination h₁ - h₂
  · simp only [h, ite_false, edge, hb]; linear_combination h₁ - h₂

/-- Integer delta before the CPU acceptance test (`fast.hpp:123–153`), including equal-type
holds and orientation of the occupied endpoint for a hop. -/
def cachedSwapDelta (a b : Site L) : ℤ :=
  if σ a = σ b then 0
  else if σ a = 0 then cachedHopDelta σ b a
  else if σ b = 0 then cachedHopDelta σ a b
  else ownEnergy (σ b) (coordination σ a) + ownEnergy (σ a) (coordination σ b) -
    siteEnergy σ a - siteEnergy σ b

/-- Every branch of the integer calculation gives the deduplicated affected-set delta on
the supported geometry. Counts and potentials refer to the current configuration. -/
lemma cachedSwapDelta_eq_affectedDelta (hL : 4 ≤ L) (a b : Site L) :
    cachedSwapDelta σ a b = affectedDelta σ a b := by
  rw [← energy_swap_sub]
  by_cases hab : σ a = σ b
  · have hs : σ ∘ Equiv.swap a b = σ := funext (Equiv.apply_swap_eq_self hab)
    simp [cachedSwapDelta, hab, hs]
  by_cases ha : σ a = 0
  · have hb : σ b ≠ 0 := fun h => hab (ha.trans h.symm)
    rw [cachedSwapDelta, ite_eq_right hab, ite_eq_left ha, Equiv.swap_comm a b]
    exact (energy_hop_sub σ hL hb ha).symm
  by_cases hb : σ b = 0
  · simpa [cachedSwapDelta, hab, ha, hb] using (energy_hop_sub σ hL ha hb).symm
  simpa [cachedSwapDelta, hab, ha, hb] using (energy_exchange_sub σ ha hb).symm

end Physlib.CondensedMatter.NishikawaHukushima
