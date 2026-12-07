/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCache
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Distance guard for the cached hop correction

A wrapped coordinate-distance prefilter cannot skip an adjacent endpoint or a common neighbor.

## i. Overview

On unpacked periodic coordinates the CPU guard adds three distances, each the smaller of an
absolute coordinate difference and its complement in `L`. A distance greater than two rules out
both branches of the hop correction. A local proposal is known to be adjacent without testing
its distance. As in the cache energy theorem, counts and potentials represent the current state.
The theorem does not verify packing, cache maintenance, machine arithmetic or random draws.

## ii. Key results

- `wrappedL1_le_two_of_common` certifies the nonlocal prefilter.
- `guardedSwapDelta_eq_affectedDelta` includes both the local shortcut and the nonlocal guard.

## iii. Table of contents

- A. Wrapped coordinate distance
- B. Guarded energy difference

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU coordinate prefilter: `solid-final/common/lattice.hpp:95–109`;
  hop correction and local shortcut: `solid-final/cpu/fast.hpp:129–146`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

variable {L : ℕ} [NeZero L]

/-! ## A. Wrapped coordinate distance -/

/-- Torus Manhattan distance in the CPU `nearPair` test (`lattice.hpp:98–108`), using site
coordinates directly rather than extracting the coordinates from a packed word. -/
def wrappedL1 (a b : Site L) : ℕ := ∑ d, let gap := Nat.dist (a d).val (b d).val; min gap (L - gap)

private lemma axis_distance (a b : ZMod L) :
    min (Nat.dist a.val b.val) (L - Nat.dist a.val b.val) = (a - b).valMinAbs.natAbs := by
  rcases le_total b.val a.val with h | h
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h, Nat.dist_eq_sub_of_le_right h]
  · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_sub h, Nat.dist_eq_sub_of_le h]

omit [NeZero L] in
private lemma wrappedL1_comm (a b : Site L) : wrappedL1 a b = wrappedL1 b a := by
  simp only [wrappedL1, Nat.dist_comm (a _).val (b _).val]

private lemma wrappedL1_triangle (a b c : Site L) :
    wrappedL1 a c ≤ wrappedL1 a b + wrappedL1 b c := by
  simp only [wrappedL1, axis_distance, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  calc
    _ = ((a d - b d) + (b d - c d)).valMinAbs.natAbs := by rw [sub_add_sub_cancel]
    _ ≤ _ := (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

private lemma wrappedL1_step (hL : 2 ≤ L) (x : Site L) (v : Fin 3 × Bool) :
    wrappedL1 (signedStep x v) x = 1 := by
  have : Fact (1 < L) := ⟨hL⟩
  have hone : (1 : ZMod L).valMinAbs.natAbs = 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one]; omega
  have hd (i : Fin 3) : (signedStep x v i - x i).valMinAbs.natAbs = if i = v.1 then 1 else 0 := by
    by_cases h : i = v.1 <;> cases hv : v.2 <;> simp [signedStep, h, hv, hone]
  simp [wrappedL1, axis_distance, hd]

lemma wrappedL1_eq_one_of_adjacent (hL : 2 ≤ L) {a b : Site L} (h : b ∈ neighbors a) :
    wrappedL1 a b = 1 := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
  rw [wrappedL1_comm, wrappedL1_step hL]

lemma wrappedL1_le_two_of_common (hL : 2 ≤ L) {a b x : Site L}
    (ha : x ∈ neighbors a) (hb : x ∈ neighbors b) : wrappedL1 a b ≤ 2 := by
  have h := wrappedL1_triangle a x b
  rwa [wrappedL1_eq_one_of_adjacent hL ha, wrappedL1_comm x b,
    wrappedL1_eq_one_of_adjacent hL hb] at h

/-! ## B. Guarded energy difference -/

/-- Coherent-cache hop formula including the `local` and `nearPair` checks (`fast.hpp:131–146`). -/
def guardedHopDelta (σ : Site L → Fin 3) (isLocal : Bool) (a b : Site L) : ℤ :=
  2 * (potential σ b - potential σ a - preferred (σ a) * coordination σ b -
    if isLocal = true ∨ wrappedL1 a b ≤ 2 then
      if isLocal = true ∨ b ∈ neighbors a then coordination σ a + coordination σ b -
        2 * preferred (σ a) else commonCount σ a b
    else 0)

private lemma guardedHopDelta_eq (hL : 4 ≤ L) (σ : Site L → Fin 3) {isLocal : Bool}
    {a b : Site L} (hl : isLocal = true → b ∈ neighbors a) :
    guardedHopDelta σ isLocal a b = cachedHopDelta σ a b := by
  have h₂ : 2 ≤ L := by omega
  by_cases hab : b ∈ neighbors a
  · simp [guardedHopDelta, cachedHopDelta, hab, wrappedL1_eq_one_of_adjacent h₂ hab]
  have hn := mt hl hab
  by_cases h : wrappedL1 a b ≤ 2
  · simp [guardedHopDelta, cachedHopDelta, hab, hn, h]
  have hc : commonCount σ a b = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    exact (h (wrappedL1_le_two_of_common h₂ ha hb)).elim
  simp [guardedHopDelta, cachedHopDelta, hab, hn, h, hc]

/-- Raw integer delta from `fast.hpp:123–153`, including orientation, holds, and `nearPair`.
Only the unpacked mathematics of the branch is modeled. -/
def guardedSwapDelta (σ : Site L → Fin 3) (isLocal : Bool) (a b : Site L) : ℤ :=
  if σ a = σ b then 0
  else if σ a = 0 then guardedHopDelta σ isLocal b a
  else if σ b = 0 then guardedHopDelta σ isLocal a b
  else ownEnergy (σ b) (coordination σ a) + ownEnergy (σ a) (coordination σ b) -
    siteEnergy σ a - siteEnergy σ b

/-- With coherent input potentials/counts and actual neighbor endpoints for a local attempt,
the guarded CPU integer formula gives the affected-set delta. No bit-packing claim is made. -/
lemma guardedSwapDelta_eq_affectedDelta (hL : 4 ≤ L) (σ : Site L → Fin 3) (isLocal : Bool)
    (a b : Site L) (hl : isLocal = true → b ∈ neighbors a) :
    guardedSwapDelta σ isLocal a b = affectedDelta σ a b := by
  rw [← cachedSwapDelta_eq_affectedDelta σ hL]
  simp only [guardedSwapDelta, cachedSwapDelta, guardedHopDelta_eq hL σ hl,
    guardedHopDelta_eq hL σ (fun h => mem_neighbors_comm.mp (hl h))]

end Physlib.CondensedMatter.NishikawaHukushima
