/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezardCache

/-!
# Replaying the t154 cache over raw candidates

The optimized decision, tag row, and cached counts agree with a full packing check at every step.

## i. Overview

A trace starts at a legal tagged packing and may interleave local and nonlocal candidates.
Ineligible draws are distinguished from counted rejections even though both leave storage intact.
No assumption about the source or independence of the supplied candidates is needed.

## ii. Key results

- `decision_rebuild` proves agreement of all three verdicts, including eligibility.
- `replay_rebuild` shows that updating one cache is equivalent to reconstructing it after replay.

## iii. Table of contents

- A. Raw attempt decisions
- B. Preserving the cache over a trace

## iv. References

- Darst, Reichman and Biroli, §II, t154 packing. [ref: darst_lattice_2010]
- Alternate implementation `native/common/bm.hpp`, §§`eligible`, `allowed`, `apply`;
  `native/cpu/bm.cpp`, §§`step` and raw/eligible clocks.
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard.Cache

open PeriodicCubic

variable {L : ℕ} [NeZero L]

/-! ## A. Raw attempt decisions -/

/-- A raw proposal, including its mode and (in local mode) a genuine signed neighbor direction
(`bm.hpp`, §`candidate`). -/
abbrev Raw (L : ℕ) := (m : Mode) × m.Index L

/-- Eligibility in `bm.hpp`, §`eligible`, before any legality or destination check. -/
def eligible (m : Mode) (s t : Fin 4) : Bool := match m with
  | .nonlocal => s != t
  | .hop => s != 0

/-- `none` is a redraw, `some false` a counted rejection, `some true` an accepted proposal
(`bm.cpp`, §`step`). This path reads both fields from the actual cache words. -/
def decision (p : Packed L) (r : Raw L) : Option Bool :=
  let ⟨m, i⟩ := r
  let (a, b) := endpoints m i
  let σ := fun x ↦ cellSpecies (p.cells x)
  if eligible m (σ a) (σ b) then some (cachedAllowed m σ (fun x ↦ cellCount (p.cells x)) a b)
  else none

/-- Reference decision from the full post-swap legality constraint of Darst et al., §II,
including the occupied-destination rejection for local hops (`bm.hpp`, §`allowed`). -/
def referenceDecision (σ : Site L → Fin 4) (r : Raw L) : Option Bool :=
  let ⟨m, i⟩ := r
  let (a, b) := endpoints m i
  if eligible m (σ a) (σ b) then some (decide ((m = .hop → σ b = 0) ∧
    ∀ x, allowedAt (σ ∘ Equiv.swap a b) x = true)) else none

private lemma mem_candidates_of_eligible {m : Mode} {n : Fin 4 → ℕ} (σ : State L n)
    (i : m.Index L) (h : eligible m (σ.val.val (endpoints m i).1)
      (σ.val.val (endpoints m i).2) = true) : i ∈ candidates m σ := by
  cases m <;> simpa [eligible, endpoints, candidates] using h

/-- At a legal packing, the bit fields and full reference agree even on redraws
(`bm.hpp`, §§`eligible`, `allowed`). -/
lemma decision_rebuild (hL : 4 ≤ L) (q : ℕ) (labels : Site L → ℕ)
    (legal : ∀ x, allowedAt (speciesOfTag q ∘ labels) x = true) (r : Raw L) :
    decision (rebuild q labels) r = referenceDecision (speciesOfTag q ∘ labels) r := by
  obtain ⟨m, i⟩ := r
  let σ := speciesOfTag q ∘ labels
  let s : State L (FixedInventory.count σ) := ⟨⟨σ, fun _ ↦ rfl⟩, legal⟩
  simp only [decision, referenceDecision, cellSpecies_rebuild, cellCount_rebuild,
    Function.comp_apply]
  split <;> rename_i h
  · congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    exact cachedAllowed_iff hL m s i (mem_candidates_of_eligible s i h) _ (fun _ ↦ rfl)
  · rfl

/-! ## B. Preserving the cache over a trace -/

/-- Raw tag states with legal species packings. Inventories need not be rounded or re-inferred to
replay moves: all accepted steps merely permute the existing identifiers (`bm.hpp`, §`apply`). -/
abbrev LegalTags (L q : ℕ) := {labels : Site L → ℕ // ∀ x, allowedAt (speciesOfTag q ∘ labels) x}

/-- An accepted raw candidate has distinct species and a legal successor (Darst et al., §II). -/
lemma accepted_spec {σ : Site L → Fin 4} {r : Raw L}
    (h : referenceDecision σ r = some true) :
    σ (endpoints r.1 r.2).1 ≠ σ (endpoints r.1 r.2).2 ∧
    ∀ x, allowedAt (σ ∘ Equiv.swap (endpoints r.1 r.2).1 (endpoints r.1 r.2).2) x := by
  obtain ⟨m, i⟩ := r
  simp only [referenceDecision] at h
  split at h <;> simp only [Option.some.injEq, decide_eq_true_eq, reduceCtorEq] at h
  rename_i he
  refine ⟨?_, h.2⟩
  cases m with
  | nonlocal => simpa [eligible] using he
  | hop =>
    simpa [h.1 rfl] using (show σ (endpoints .hop i).1 ≠ 0 from by simpa [eligible] using he)

/-- Complete decision by scanning the reference packing, followed by swapping the labels only
on acceptance (Darst et al., §II; `bm.hpp`, §`apply`). -/
def referenceAttempt {q : ℕ} (s : LegalTags L q) (r : Raw L) : LegalTags L q :=
  if h : referenceDecision (speciesOfTag q ∘ s.val) r = some true then
    ⟨s.val ∘ Equiv.swap (endpoints r.1 r.2).1 (endpoints r.1 r.2).2, (accepted_spec h).2⟩
  else s

/-- Reuse an already-read verdict: only an accepted proposal writes cells and tags
(`bm.cpp`, §`advance`). The clock can inspect the same verdict without rechecking legality. -/
@[inline] def applyDecision (p : Packed L) (r : Raw L) (d : Option Bool) : Packed L :=
  if d = some true then apply p (endpoints r.1 r.2).1 (endpoints r.1 r.2).2 else p

/-- A step reading and updating the same packed storage (`bm.hpp`, §§`allowed`, `apply`). -/
def packedAttempt (p : Packed L) (r : Raw L) : Packed L :=
  applyDecision p r (decision p r)

/-- Agreement after any finite list of *raw* candidates; specializing to a prefix also proves
coherence before the very next read of the cache (`bm.cpp`, §`step`). -/
lemma replay_rebuild (hL : 4 ≤ L) (q : ℕ) (s : LegalTags L q) (rs : List (Raw L)) :
    rs.foldl packedAttempt (rebuild q s.val) = rebuild q (rs.foldl referenceAttempt s).val := by
  apply List.foldl_hom (fun s : LegalTags L q ↦ rebuild q s.val)
  intro t r
  simp only [packedAttempt, applyDecision, referenceAttempt, decision_rebuild hL q t.val t.property]
  split <;> rename_i h
  · simp [apply_rebuild (by omega : 3 ≤ L) q t.val _ _ (accepted_spec h).1]
  · simp

/-- Starting with the successful `bm.hpp` unpack traversal, all later bytes and particle tags
agree with the result of deciding each candidate by a full legality scan (Darst et al., §II). -/
lemma replay_unpack (hL : 4 ≤ L) (q : ℕ) (s : LegalTags L q) (sites : List (Site L))
    (hn : sites.Nodup) (hc : ∀ x, x ∈ sites) (rs : List (Raw L)) :
    rs.foldl packedAttempt (unpack q s.val sites) =
      rebuild q (rs.foldl referenceAttempt s).val := by
  rw [unpack_eq_rebuild q s.val sites hn hc, replay_rebuild hL]

/-- Every tag multiplicity is preserved, including vacancies and labels outside the original
inventory. In particular, uniqueness of the CPU particle IDs need only be checked at unpack. -/
lemma replay_tag_count (hL : 4 ≤ L) (q : ℕ) (s : LegalTags L q) (rs : List (Raw L)) (tag : ℕ) :
    FixedInventory.count (rs.foldl packedAttempt (rebuild q s.val)).labels tag =
      FixedInventory.count s.val tag := by
  rw [replay_rebuild hL]
  change FixedInventory.count (rs.foldl referenceAttempt s).val tag = _
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    unfold referenceAttempt
    split
    · exact FixedInventory.count_comp_equiv _ _ _
    · rfl

end Physlib.CondensedMatter.BiroliMezard.Cache
