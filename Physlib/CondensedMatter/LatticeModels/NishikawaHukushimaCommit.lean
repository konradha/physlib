/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaPacked
public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaOwners
import Mathlib.Tactic.Ring

/-!
# Incremental packed updates for the Nishikawa–Hukushima glass

## i. Overview

On acceptance the CPU updates stored words, rather than rebuilding the table. Occupied exchanges
need just two owner writes; hops first merge the signed count changes in the endpoint shells.
Each owner's charge difference is then added to all six signed neighbors. We aggregate additions
at their destinations modulo `2^16`: their order, including interleavings on overlapping shells,
does not change the result. This is a word-level identity, not a C++ memory-safety theorem.

## ii. Key results

- `commitWords_rebuild` proves that both incremental branches preserve both packed layouts.

## iii. Table of contents

- A. Owner writes and outgoing scatters
- B. Preservation of the table

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU update and acceptance gate: `solid-final/cpu/fast.hpp:53–102,148–159`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

variable {L : ℕ}

/-! ## A. Owner writes and outgoing scatters -/

/-- The change to an owner's type/count and optional base fields (`fast.hpp:93–95`). -/
def ownIncrement (K : Bool) (t u : Fin 3) (m n : ℤ) : ℤ :=
  ((u.val : ℤ) + 4 * n) - ((t.val : ℤ) + 4 * m) +
    32 * (if K then cacheBase u n - cacheBase t m else 0)

/-- At an observed word, sum the owner write and all outgoing charge additions addressed to that
word (`fast.hpp:65–74,87–102`), with arithmetic modulo the CPU's word size. -/
def writes (w : Site L → PackedWord) (rows : List (Site L × ℤ))
    (own dq : Site L → ℤ → ℤ) (x : Site L) : PackedWord :=
  w x + (Owner.net (rows.map fun p => (p.1, own p.1 p.2)) x : PackedWord) +
    ((32 * Owner.scatter rows dq x : ℤ) : PackedWord)

/-- Occupied exchange (`fast.hpp:62–75`): endpoint charges change by opposite amounts and
the number of occupied neighbors at every site stays fixed. -/
def exchangeWords (K : Bool) (w : Site L → PackedWord) (t : Site L → Fin 3)
    (m : Site L → ℤ) (a b : Site L) : Site L → PackedWord :=
  let d := preferred (t a) - preferred (t b)
  writes w [(a, d), (b, -d)]
    (fun s q => ((t (Equiv.swap a b s)).val : ℤ) - (t s).val +
      (if K then m s * q * 32 else 0)) (fun _ q => q)

/-- Hop (`fast.hpp:77–102`): after merging the count changes, compute the charge and base
differences once for each owner, then scatter its charge difference. -/
def hopWords (K : Bool) (w : Site L → PackedWord) (t : Site L → Fin 3)
    (m : Site L → ℤ) (a b : Site L) : Site L → PackedWord :=
  let rows := Owner.gather a b (occupation (t b) - occupation (t a))
  let u := t ∘ Equiv.swap a b
  writes w rows (fun s dn => ownIncrement K (t s) (u s) (m s) (m s + dn))
    (fun s dn => charge (u s) (m s + dn) - charge (t s) (m s))

/-- The two update paths of `Fast::commit` (`fast.hpp:60–102`), reading types and counts from
pre-commit words. Duplicate hop owners are merged before computing their nonlinear base changes. -/
def commitWords (K : Bool) (w : Site L → PackedWord) (a b : Site L) : Site L → PackedWord :=
  let t := fun x => wordSpecies (w x)
  let m := fun x => wordCount (w x)
  if t a ≠ 0 ∧ t b ≠ 0 then exchangeWords K w t m a b else hopWords K w t m a b

/-! ## B. Preservation of the table -/

private lemma coordination_swap_gather (σ : Site L → Fin 3) {a b : Site L} (hab : a ≠ b)
    (x : Site L) : coordination (σ ∘ Equiv.swap a b) x = coordination σ x +
      Owner.net (Owner.gather a b (occupation (σ b) - occupation (σ a))) x := by
  rw [Owner.net_gather, coordination, coordination, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : signedStep x v = a
  · simp [ha, hab]
  by_cases hb : signedStep x v = b
  · simp [hb, hab.symm]
  simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

private lemma writes_rebuild (K : Bool) (σ τ : Site L → Fin 3) (rows : List (Site L × ℤ))
    (own dq : Site L → ℤ → ℤ) (hn : (rows.map Prod.fst).Nodup)
    (hon : ∀ p ∈ rows, own p.1 p.2 =
        ownIncrement K (σ p.1) (τ p.1) (coordination σ p.1) (coordination τ p.1) ∧
      dq p.1 p.2 = charge (τ p.1) (coordination τ p.1) - charge (σ p.1) (coordination σ p.1))
    (hoff : ∀ x, x ∉ rows.map Prod.fst → τ x = σ x ∧ coordination τ x = coordination σ x) :
    writes (rebuildWord K σ) rows own dq = rebuildWord K τ := by
  funext x
  have owned := Owner.net_map_eq rows own
    (fun s => ownIncrement K (σ s) (τ s) (coordination σ s) (coordination τ s)) hn
    (fun p hp => (hon p hp).1) (fun s hs => by
      obtain ⟨ht, hc⟩ := hoff s hs
      simp [ownIncrement, ht, hc]) x
  have incoming := Owner.scatter_eq rows dq
    (fun s => charge (τ s) (coordination τ s) - charge (σ s) (coordination σ s)) hn
    (fun p hp => (hon p hp).2) (fun s hs => by
      obtain ⟨ht, hc⟩ := hoff s hs
      simp [ht, hc]) x
  rw [Finset.sum_sub_distrib] at incoming
  unfold writes
  rw [owned, incoming, add_assoc, ← Int.cast_add]
  apply Eq.trans _ (packWord_add K (σ x) (τ x) (coordination σ x) (coordination τ x)
    (shellCharge σ x) (shellCharge τ x))
  congr 2
  unfold ownIncrement shellCharge
  ring

private lemma hopWords_rebuild (K : Bool) (σ : Site L → Fin 3) {a b : Site L} (hab : a ≠ b) :
    hopWords K (rebuildWord K σ) σ (coordination σ) a b = rebuildWord K (σ ∘ Equiv.swap a b) := by
  let d := occupation (σ b) - occupation (σ a)
  unfold hopWords
  apply writes_rebuild K σ _ _ _ _ (Owner.gather_nodup a b d)
  · intro p hp
    have hc := coordination_swap_gather σ hab p.1
    rw [← Owner.dn_eq_net hp] at hc
    simp only [← hc, and_self]
  · intro x hx
    have ha : x ≠ a := fun e => hx (e ▸ Owner.mem_gather_left a b d)
    have hb : x ≠ b := fun e => hx (e ▸ Owner.mem_gather_right a b d)
    refine ⟨by simp [Equiv.swap_apply_of_ne_of_ne ha hb], ?_⟩
    calc
      _ = coordination σ x + Owner.net (Owner.gather a b d) x := coordination_swap_gather σ hab x
      _ = _ := by rw [Owner.net_eq_zero_of_notMem _ x hx, add_zero]

private lemma exchangeWords_rebuild (K : Bool) (σ : Site L → Fin 3) {a b : Site L} (hab : a ≠ b)
    (ha : σ a ≠ 0) (hb : σ b ≠ 0) :
    exchangeWords K (rebuildWord K σ) σ (coordination σ) a b =
      rebuildWord K (σ ∘ Equiv.swap a b) := by
  have occ (x : Site L) : occupation (σ (Equiv.swap a b x)) = occupation (σ x) := by
    by_cases hx : x = a
    · simp [hx, occupation, ha, hb]
    by_cases hy : x = b
    · simp [hy, occupation, ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  have hc (x : Site L) : coordination (σ ∘ Equiv.swap a b) x = coordination σ x := by
    simp only [coordination, Function.comp_apply, occ]
  unfold exchangeWords
  apply writes_rebuild K σ _ _ _ _ (by simpa using hab)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases K <;>
      simp [ownIncrement, hc, cacheBase, charge, occupation, ha, hb] <;> ring
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hx
    exact ⟨by simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2], hc x⟩

/-- Starting from coherent words, the two branches of `fast.hpp:60–102` produce exactly the
freshly packed table after the transposition, for either layout and all distinct endpoints.
No triangle or shell-disjointness hypothesis is needed for the update itself. -/
lemma commitWords_rebuild (K : Bool) (σ : Site L → Fin 3) {a b : Site L} (hab : a ≠ b) :
    commitWords K (rebuildWord K σ) a b = rebuildWord K (σ ∘ Equiv.swap a b) := by
  simp only [commitWords, wordSpecies_rebuildWord, wordCount_rebuildWord]
  split
  · rename_i h
    exact exchangeWords_rebuild K σ hab h.1 h.2
  · exact hopWords_rebuild K σ hab

end Physlib.CondensedMatter.NishikawaHukushima
