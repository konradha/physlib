/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezardMoves

/-!
# Cached legality test for the t154 mixture

The alternate CPU sampler's local packing check agrees with full post-swap legality.

## i. Overview

On a legal packing with correct cached occupied-neighbor counts, an occupied exchange only
needs checks at its endpoints. A hop can violate the bound at the destination or at an
occupied saturated neighbor gaining a bond. A common neighbor gains no bond. When the
endpoints touch, there are no common neighbors for `L ≥ 4`, including the CPU side `15`.
A local move into an occupied site is always rejected, even if a species swap would be legal.

## ii. Key results

- `cachedAllowed` implements the alternate sampler's test on decoded species and counts.
- `cachedAllowed_iff` equates its result for a counted attempt with the full packing test
  and the local vacancy requirement.

## iii. Table of contents

- A. Cached test
- B. Effect on neighbor counts
- C. Equivalence with full legality

## iv. References

- Darst, Reichman and Biroli, §II (t154 packing constraint). [ref: darst_lattice_2010]
- Alternate implementation `lattice-exploration`, revision `2a0caa9`, `native/common/bm.hpp`,
  lines 35–40, 47–65 and 116–121 (adjacency, eligibility, cached test and count initialization).
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open PeriodicCubic

variable {L : ℕ}

/-! ## A. Cached test -/

/-- Signed-neighbor adjacency used in `bm.hpp`, lines 35–40 and 57–62. -/
def adjacent (x y : Site L) : Bool := decide (∃ d : Fin 3 × Bool, signedStep x d = y)

/-- The oriented hop test (`bm.hpp`, lines 56–65): inspect the destination's count and the
six neighbors that might gain a bond. `a` is occupied and `b` is vacant. -/
def cachedHopAllowed (σ : Site L → Fin 4) (m : Site L → ℕ) (a b : Site L)
    (touching : Bool) : Bool :=
  decide (m b - (if touching then 1 else 0) ≤ (σ a).val ∧ ∀ d : Fin 3 × Bool,
    let q := signedStep b d
    σ q ≠ 0 → q ≠ a → touching = true ∨ adjacent q a = false → m q ≠ (σ q).val)

/-- Packing check on the species and neighbor-count fields of `bm.hpp`, lines 53–65. Local
pairs are constructed by a signed step, so the hop branch uses `touching = true` directly. -/
def cachedAllowed (mode : Mode) (σ : Site L → Fin 4) (m : Site L → ℕ) (a b : Site L) : Bool :=
  if σ a ≠ 0 ∧ σ b ≠ 0 then
    match mode with
    | .nonlocal => decide (m a ≤ (σ b).val ∧ m b ≤ (σ a).val)
    | .hop => false
  else
    let (u, v) := if σ a = 0 then (b, a) else (a, b)
    cachedHopAllowed σ m u v (match mode with | .hop => true | .nonlocal => adjacent u v)

/-! ## B. Effect on neighbor counts -/

lemma adjacent_comm (a b : Site L) : adjacent a b = adjacent b a := by
  unfold adjacent
  congr 1
  apply propext
  constructor <;> rintro ⟨d, rfl⟩ <;> exact ⟨_, signedStep_reverse _ d⟩

private lemma adjacent_step (a : Site L) (d : Fin 3 × Bool) :
    adjacent a (signedStep a d) = true := decide_eq_true ⟨d, rfl⟩

private lemma adjacent_self (hL : 2 ≤ L) (a : Site L) : adjacent a a = false := by
  simpa [adjacent] using fun d ↦ signedStep_ne_self hL a d

private lemma adjacent_no_triangle (hL : 4 ≤ L) {a b : Site L} (hab : adjacent a b = true)
    (d : Fin 3 × Bool) : adjacent (signedStep b d) a = false := by
  obtain ⟨e, rfl⟩ := of_decide_eq_true hab
  rw [adjacent_comm]
  simp only [adjacent, decide_eq_false_iff_not, not_exists]
  exact fun f h ↦ signedStep_signedStep_ne hL a e f d h.symm

lemma sum_hit (hL : 3 ≤ L) (x z : Site L) :
    (∑ d : Fin 3 × Bool, if signedStep x d = z then 1 else 0) =
      (if adjacent x z then 1 else 0 : ℕ) := by
  by_cases hz : ∃ d, signedStep x d = z
  · obtain ⟨v, rfl⟩ := hz
    simp [adjacent_step, (signedStep_injective hL x).eq_iff]
  · simp [adjacent, fun d ↦ not_exists.mp hz d]

/-- Moving an occupied site to a vacancy transfers one count between their shells, including
the case where both shells reach the same site (`native/common/bm.hpp`, §`apply`). -/
lemma counts_hop (hL : 3 ≤ L) {σ : Site L → Fin 4} {a b : Site L} (ha : σ a ≠ 0)
    (hb : σ b = 0) (x : Site L) :
    occupiedNeighbors (σ ∘ Equiv.swap a b) x + (if adjacent x a then 1 else 0) =
      occupiedNeighbors σ x + (if adjacent x b then 1 else 0) := by
  have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
  have balance (z : Site L) :
      (if σ (Equiv.swap a b z) = 0 then 0 else 1) + (if z = a then 1 else 0) =
        (if σ z = 0 then 0 else 1) + (if z = b then 1 else 0 : ℕ) := by
    by_cases h : z = a
    · subst z; simp [ha, hb, hab]
    by_cases k : z = b
    · subst z; simp [ha, hb, h]
    simp [h, k, Equiv.swap_apply_of_ne_of_ne h k]
  simp only [occupiedNeighbors, Function.comp_apply, ← sum_hit hL, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ balance _

/-- Exchanging two occupied sites does not affect the occupation field (Darst et al., §II). -/
lemma counts_exchange {σ : Site L → Fin 4} {a b : Site L} (ha : σ a ≠ 0) (hb : σ b ≠ 0)
    (x : Site L) : occupiedNeighbors (σ ∘ Equiv.swap a b) x = occupiedNeighbors σ x := by
  apply Finset.sum_congr rfl
  intro d _
  by_cases hx : signedStep x d = a
  · simp [hx, ha, hb]
  by_cases hy : signedStep x d = b
  · simp [hy, ha, hb]
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

/-! ## C. Equivalence with full legality -/

private lemma allowedAt_iff (σ : Site L → Fin 4) (x : Site L) :
    allowedAt σ x = true ↔ (σ x ≠ 0 → occupiedNeighbors σ x ≤ (σ x).val) := by
  by_cases h : σ x = 0 <;> simp [allowedAt, h]

private lemma exchange_iff {σ : Site L → Fin 4} (legal : ∀ x, allowedAt σ x = true)
    {a b : Site L} (ha : σ a ≠ 0) (hb : σ b ≠ 0) :
    (∀ x, allowedAt (σ ∘ Equiv.swap a b) x = true) ↔
      occupiedNeighbors σ a ≤ (σ b).val ∧ occupiedNeighbors σ b ≤ (σ a).val := by
  simp only [allowedAt_iff, counts_exchange ha hb, Function.comp_apply] at *
  refine ⟨fun h ↦ ⟨by simpa [hb] using h a, by simpa [ha] using h b⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ x
  by_cases hx : x = a
  · subst x; simpa [hb] using h₁
  by_cases hy : x = b
  · subst x; simpa [ha] using h₂
  simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using legal x

private lemma hop_iff (hL : 4 ≤ L) {σ : Site L → Fin 4} (legal : ∀ x, allowedAt σ x = true)
    {a b : Site L} (ha : σ a ≠ 0) (hb : σ b = 0) :
    cachedHopAllowed σ (occupiedNeighbors σ) a b (adjacent a b) = true ↔
      ∀ x, allowedAt (σ ∘ Equiv.swap a b) x = true := by
  let τ := σ ∘ Equiv.swap a b
  have balance := counts_hop (by omega : 3 ≤ L) ha hb
  have dest : occupiedNeighbors τ b = occupiedNeighbors σ b - (if adjacent a b then 1 else 0) := by
    have h := balance b
    rw [adjacent_self (by omega) b, adjacent_comm b a] at h
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    change occupiedNeighbors τ b + (if adjacent a b then 1 else 0) = occupiedNeighbors σ b at h
    omega
  simp only [cachedHopAllowed, decide_eq_true_eq, allowedAt_iff]
  change _ ↔ ∀ x, τ x ≠ 0 → occupiedNeighbors τ x ≤ (τ x).val
  have ta : τ a = 0 := by simp [τ, hb]
  have tb : τ b = σ a := by simp [τ]
  have same {x : Site L} (hx : x ≠ a) (hy : x ≠ b) : τ x = σ x := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hx hy]
  constructor
  · rintro ⟨hbound, hs⟩ x hx
    by_cases hxa : x = a
    · subst x; exact (hx ta).elim
    by_cases hxb : x = b
    · subst x; simpa [dest, tb] using hbound
    have he := same hxa hxb
    rw [he] at hx ⊢
    have hold := (allowedAt_iff σ x).mp (legal x) hx
    have hnew := balance x
    change occupiedNeighbors τ x + _ = _ at hnew
    have strict (hf : adjacent x a = false) (ht : adjacent x b = true) :
        occupiedNeighbors σ x ≠ (σ x).val := by
      rw [adjacent_comm] at ht
      obtain ⟨d, rfl⟩ := of_decide_eq_true ht
      exact hs d hx hxa (Or.inr hf)
    cases hf : adjacent x a <;> cases ht : adjacent x b <;>
      simp [hf, ht] at hnew strict <;> omega
  · intro h
    refine ⟨by simpa [dest, tb] using h b (tb ▸ ha), ?_⟩
    intro d hocc hne guard
    let q := signedStep b d
    have hf : adjacent q a = false := guard.elim (fun h ↦ adjacent_no_triangle hL h d) id
    have ht : adjacent q b = true := (adjacent_comm q b).trans (adjacent_step b d)
    have he : τ q = σ q := same hne (signedStep_ne_self (by omega) b d)
    have hlegal := h q (he ▸ hocc)
    have hnew := balance q
    change occupiedNeighbors τ q + _ = _ at hnew
    rw [he] at hlegal
    simp [hf, ht] at hnew
    change occupiedNeighbors σ q ≠ (σ q).val
    omega

variable [NeZero L] {n : Fin 4 → ℕ}

/-- On valid cached counts, the alternate CPU test accepts exactly the eligible swaps satisfying
full post-swap legality, with an additional vacancy requirement for local hops (`bm.hpp`, §allowed).
The lower bound excludes the periodic triangles of side three. -/
lemma cachedAllowed_iff (hL : 4 ≤ L) (mode : Mode) (σ : State L n) (i : mode.Index L)
    (hi : i ∈ candidates mode σ) (m : Site L → ℕ) (hm : ∀ x, m x = occupiedNeighbors σ.val.val x) :
    cachedAllowed mode σ.val.val m (endpoints mode i).1 (endpoints mode i).2 = true ↔
      (mode = .hop → σ.val.val (endpoints mode i).2 = 0) ∧
      ∀ x, allowedAt (FixedInventory.swap (endpoints mode i).1
        (endpoints mode i).2 σ.val).val x = true := by
  obtain rfl : m = occupiedNeighbors σ.val.val := funext hm
  cases mode with
  | nonlocal =>
    obtain ⟨a, b⟩ := i
    have hunlike : σ.val.val a ≠ σ.val.val b := by simpa [candidates] using hi
    by_cases ha : σ.val.val a = 0
    · have hb : σ.val.val b ≠ 0 := fun h ↦ hunlike (ha.trans h.symm)
      simpa [cachedAllowed, endpoints, ha, FixedInventory.swap, Equiv.swap_comm a b] using
        hop_iff hL σ.property hb ha
    by_cases hb : σ.val.val b = 0
    · simpa [cachedAllowed, endpoints, ha, hb, FixedInventory.swap] using
        hop_iff hL σ.property ha hb
    simp [cachedAllowed, endpoints, ha, hb, FixedInventory.swap]
    exact decide_eq_true_iff.trans (exchange_iff σ.property ha hb).symm
  | hop =>
    obtain ⟨a, d⟩ := i
    have ha : σ.val.val a ≠ 0 := by simpa [candidates] using hi
    by_cases hb : σ.val.val (signedStep a d) = 0
    · simpa [cachedAllowed, endpoints, ha, hb, FixedInventory.swap, adjacent_step] using
        hop_iff hL σ.property ha hb
    simp [cachedAllowed, endpoints, ha, hb]

end Physlib.CondensedMatter.BiroliMezard
