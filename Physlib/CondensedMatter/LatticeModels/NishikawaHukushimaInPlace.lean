/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCommit
import Mathlib.Tactic.Ring

/-!
# Ordered word writes in the Nishikawa–Hukushima cache

## i. Overview

A hop reads each owner from the partially updated table, saves its charge change, and only then
scatters the saved charges in order. An occupied exchange interleaves its two scatters one
direction at a time. Every write narrows to a 16-bit word before the next write. We identify
these loops with the additive description, including collisions, without modeling C++ pointers.

## ii. Key results

- `commitInPlace_eq` identifies the ordered writes with `commitWords` on distinct endpoints.
- `commitInPlace_rebuild` proves that the resulting table represents the transposed species.

## iii. Table of contents

- A. Ordered writes
- B. Equivalence with the additive description

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU update: `solid-final/cpu/fast.hpp:60–102`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

variable {L : ℕ}

namespace InPlace

/-! ## A. Ordered writes -/

/-- Read, increment, narrow, and write exactly one cell (`fast.hpp:65–73,94–100`). -/
def bump (w : Site L → PackedWord) (s : Site L) (n : ℤ) (x : Site L) : PackedWord :=
  if s = x then w x + (n : PackedWord) else w x

/-- One high-field addition per signed direction (`fast.hpp:98–101`). -/
def shellWrites (ds : List (Fin 3 × Bool)) (s : Site L) (q : ℤ) (w : Site L → PackedWord) :=
  ds.foldl (fun tab v => bump tab (signedStep s v) (32 * q)) w

/-- The nonzero-charge guard and six-word loop (`fast.hpp:97–101`). -/
def send (s : Site L) (q : ℤ) (w : Site L → PackedWord) :=
  if q = 0 then w else shellWrites Owner.directions s q w

/-- First owner loop (`fast.hpp:87–96`). The callback reads the **current** word; each returned
charge change is saved for the later scatter, in the same order as the owner table. -/
def ownerPass (fields : Site L → ℤ → PackedWord → ℤ × ℤ) :
    List (Site L × ℤ) → (Site L → PackedWord) → (Site L → PackedWord) × List (Site L × ℤ)
  | [], w => (w, [])
  | p :: ps, w =>
    let (own, dq) := fields p.1 p.2 (w p.1)
    let (tab, saved) := ownerPass fields ps (bump w p.1 own)
    (tab, (p.1, dq) :: saved)

/-- Hop owner fields from `fast.hpp:89–95`. Endpoint types were captured before the first write. -/
def hopFields (K : Bool) (a b : Site L) (ta tb : Fin 3) (s : Site L) (dn : ℤ)
    (word : PackedWord) : ℤ × ℤ :=
  let t := wordSpecies word
  let u := if s = a then tb else if s = b then ta else t
  let m := wordCount word
  (ownIncrement K t u m (m + dn), charge u (m + dn) - charge t m)

/-- Hop with separate gather, owner writes, and saved-charge scatter (`fast.hpp:77–102`). -/
def hop (K : Bool) (w : Site L → PackedWord) (a b : Site L) : Site L → PackedWord :=
  let ta := wordSpecies (w a)
  let tb := wordSpecies (w b)
  let rows := Owner.gather a b (occupation tb - occupation ta)
  let (tab, saved) := ownerPass (hopFields K a b ta tb) rows w
  saved.foldl (fun acc p => send p.1 p.2 acc) tab

/-- Occupied exchange with the two endpoint writes followed by *paired* direction writes,
exactly in the order of `fast.hpp:64–74`. The second count is read after the first write. -/
def exchange (K : Bool) (w : Site L → PackedWord) (a b : Site L) : Site L → PackedWord :=
  let ta := wordSpecies (w a)
  let tb := wordSpecies (w b)
  let d := preferred ta - preferred tb
  let wa := bump w a ((tb.val : ℤ) - ta.val + (if K then wordCount (w a) * d * 32 else 0))
  let wb := bump wa b ((ta.val : ℤ) - tb.val - (if K then wordCount (wa b) * d * 32 else 0))
  Owner.directions.foldl (fun tab v =>
    bump (bump tab (signedStep a v) (32 * d)) (signedStep b v) (32 * -d)) wb

/-! ## B. Equivalence with the additive description -/

private lemma bump_eval (w : Site L → PackedWord) (s : Site L) (n : ℤ) (x : Site L) :
    bump w s n x = w x + ((if s = x then n else 0 : ℤ) : PackedWord) := by
  by_cases h : s = x <;> simp [bump, h]

private lemma ownerPass_spec (fields : Site L → ℤ → PackedWord → ℤ × ℤ)
    (rows : List (Site L × ℤ)) (w ref : Site L → PackedWord) (hn : (rows.map Prod.fst).Nodup)
    (hr : ∀ p ∈ rows, w p.1 = ref p.1) :
    ownerPass fields rows w =
      (fun x => w x + (Owner.net (rows.map fun p => (p.1, (fields p.1 p.2 (ref p.1)).1)) x :
        PackedWord), rows.map fun p => (p.1, (fields p.1 p.2 (ref p.1)).2)) := by
  induction rows generalizing w with
  | nil => simp [ownerPass, Owner.net]
  | cons p ps ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    have he := hr p (.head _)
    have rem (y) (hy : y ∈ ps) : bump w p.1 (fields p.1 p.2 (ref p.1)).1 y.1 = ref y.1 := by
      have hne : p.1 ≠ y.1 := fun e => hnot (e ▸ List.mem_map_of_mem hy)
      simp [bump, hne, hr y (.tail _ hy)]
    simp only [ownerPass, he, ih _ htail rem, List.map_cons, Owner.net, Int.cast_add]
    congr 1
    funext x
    rw [bump_eval, add_assoc]

/-- The observed word tracks the scalar scatter accumulator in units of 32 modulo `2^16`. -/
private abbrev Tracks (x : Site L) (base : PackedWord) (w : Site L → PackedWord) (z : ℤ) : Prop :=
  w x = base + ((32 * z : ℤ) : PackedWord)

private lemma send_tracks (s x : Site L) (q z : ℤ) (w : Site L → PackedWord) (base : PackedWord)
    (hw : Tracks x base w z) : Tracks x base (send s q w) (Owner.send x s q z) := by
  by_cases hq : q = 0
  · simpa only [send, Owner.send, ite_eq_left hq] using hw
  simp only [send, Owner.send, ite_eq_right hq, shellWrites]
  apply List.foldl_rel (r := Tracks x base) hw
  intro v _ tab acc h
  by_cases hit : signedStep s v = x <;> simp [Tracks, bump, hit, h, mul_add, add_assoc]

private lemma scatter_saved (rows : List (Site L × ℤ)) (dq : Site L → ℤ → ℤ)
    (w : Site L → PackedWord) (x : Site L) :
    ((rows.map fun p => (p.1, dq p.1 p.2)).foldl (fun tab p => send p.1 p.2 tab) w) x =
      w x + ((32 * Owner.scatter rows dq x : ℤ) : PackedWord) := by
  rw [List.foldl_map, Owner.scatter]
  exact List.foldl_rel (r := Tracks x (w x)) (by simp [Tracks])
    (fun p _ tab z h => send_tracks p.1 x (dq p.1 p.2) z tab (w x) h)

private lemma hop_eq (K : Bool) (w : Site L → PackedWord) (a b : Site L) :
    hop K w a b = hopWords K w (wordSpecies ∘ w) (wordCount ∘ w) a b := by
  let t := wordSpecies ∘ w
  let rows := Owner.gather a b (occupation (t b) - occupation (t a))
  let f := hopFields K a b (t a) (t b)
  change (ownerPass f rows w).2.foldl _ (ownerPass f rows w).1 = _
  rw [ownerPass_spec f rows w w (Owner.gather_nodup _ _ _) (fun _ _ => rfl)]
  funext x
  rw [scatter_saved rows (fun s dn => (f s dn (w s)).2)]
  simp only [hopWords, writes, rows, f, hopFields, t, Function.comp_apply,
    Equiv.swap_apply_def, apply_ite w, apply_ite wordSpecies]

private lemma bump_comm (w : Site L → PackedWord) (s r : Site L) (n m : ℤ) :
    bump (bump w s n) r m = bump (bump w r m) s n := by
  funext x
  simp only [bump_eval, add_right_comm]

private lemma bump_shell (ds : List (Fin 3 × Bool)) (s r : Site L) (q m : ℤ)
    (w : Site L → PackedWord) :
    shellWrites ds s q (bump w r m) = bump (shellWrites ds s q w) r m := by
  exact List.foldl_hom (fun tab => bump tab r m) (fun tab v => bump_comm tab r _ m _)

private lemma paired (ds : List (Fin 3 × Bool)) (a b : Site L) (d : ℤ) (w : Site L → PackedWord) :
    ds.foldl (fun tab v => bump (bump tab (signedStep a v) (32 * d)) (signedStep b v) (32 * -d)) w =
      shellWrites ds b (-d) (shellWrites ds a d w) := by
  induction ds generalizing w with
  | nil => rfl
  | cons v ds ih =>
    change _ = shellWrites ds b (-d) (bump (shellWrites ds a d (bump w _ _)) _ _)
    rw [List.foldl_cons, ih, bump_shell]

private lemma shell_eq_send (s : Site L) (q : ℤ) (w : Site L → PackedWord) :
    shellWrites Owner.directions s q w = send s q w := by
  by_cases hq : q = 0 <;> simp [send, hq, shellWrites]
  exact List.foldl_fixed' (fun v => funext fun x => by simp [bump]) _

private lemma exchange_eq (K : Bool) (w : Site L → PackedWord) {a b : Site L} (hab : a ≠ b) :
    exchange K w a b = exchangeWords K w (wordSpecies ∘ w) (wordCount ∘ w) a b := by
  let t := wordSpecies ∘ w
  let m := wordCount ∘ w
  let d := preferred (t a) - preferred (t b)
  let na := ((t b).val : ℤ) - (t a).val + (if K then m a * d * 32 else 0)
  let nb := ((t a).val : ℤ) - (t b).val - (if K then m b * d * 32 else 0)
  let tab := bump (bump w a na) b nb
  have second (n : ℤ) : wordCount (bump w a n b) = wordCount (w b) := by simp [bump, hab]
  simp only [exchange]
  rw [second, paired, shell_eq_send, shell_eq_send]
  funext x
  have he := scatter_saved [(a, d), (b, -d)] (fun _ q => q) tab x
  change send b (-d) (send a d tab) x = _
  rw [show send b (-d) (send a d tab) x = _ from he]
  change tab x + _ = (w x + (_ : ℤ)) + _
  congr 1
  simp only [tab, bump_eval, ← Int.cast_add, add_assoc, Owner.net, List.map_cons, List.map_nil,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases hx : a = x <;> by_cases hy : b = x <;> cases K <;>
    simp [hx, hy, na, nb, t, m, d]
  ring

end InPlace

/-- The two branches of `fast.hpp:60–102` using sequential 16-bit writes to the current table. -/
def commitInPlace (K : Bool) (w : Site L → PackedWord) (a b : Site L) : Site L → PackedWord :=
  if wordSpecies (w a) ≠ 0 ∧ wordSpecies (w b) ≠ 0 then InPlace.exchange K w a b
  else InPlace.hop K w a b

/-- The ordered owner/charge loops implement the additive update (`fast.hpp:60–102`). -/
lemma commitInPlace_eq (K : Bool) (w : Site L → PackedWord) {a b : Site L} (hab : a ≠ b) :
    commitInPlace K w a b = commitWords K w a b := by
  simp only [commitInPlace, commitWords, InPlace.exchange_eq K w hab, InPlace.hop_eq,
    Function.comp_def]

/-- The ordered writes preserve both packed layouts for distinct endpoints (`fast.hpp:60–102`). -/
lemma commitInPlace_rebuild (K : Bool) (σ : Site L → Fin 3) {a b : Site L} (hab : a ≠ b) :
    commitInPlace K (rebuildWord K σ) a b = rebuildWord K (σ ∘ Equiv.swap a b) :=
  (commitInPlace_eq K _ hab).trans (commitWords_rebuild K σ hab)

end Physlib.CondensedMatter.NishikawaHukushima
