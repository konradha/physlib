/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaPacked

/-!
# In-place construction of the Nishikawa–Hukushima seed bytes

## i. Overview

The CPU starts with particle types, then packs neighbor masks in the very same array. Neighbors
read later in the pass can already carry masks. Only the low two bits contribute to those reads.
No random placement law or assumption about the old high bits is needed.

## ii. Key results

- `seedBytePass_correct` permits any traversal covering the sites, even with repeated writes.
- `initByteWord_seedBytePass` obtains either fast-cache layout directly from this prepared input.

## iii. Table of contents

- A. Packing a single byte
- B. Traversal of the species row

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU seed construction: `solid-final/common/lattice.hpp:35–39,77–82,122–129`.
- CPU cache initialization: `solid-final/cpu/fast.hpp:109–119`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

/-! ## A. Packing a single byte -/

/-- `packSite` with the six independent mask bits in the CPU's direction order
(`common/lattice.hpp:35–39,77–82,125–129`). -/
def seedPack (b : BitVec 8) (bits : Fin 3 × Bool → Bool) : BitVec 8 :=
  let mask : BitVec 8 := BitVec.ofBoolListLE [bits (0, true), bits (0, false), bits (1, true),
    bits (1, false), bits (2, true), bits (2, false), false, false]
  (b &&& 3) ||| (mask <<< 2)

lemma seedPack_type (b : BitVec 8) (bits : Fin 3 × Bool → Bool) :
    (seedPack b bits).toNat % 4 = b.toNat % 4 := by
  unfold seedPack
  rw [BitVec.toNat_or]
  change (_ ||| _) % 2 ^ 2 = _
  rw [Nat.or_mod_two_pow, BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have low := Nat.and_two_pow_sub_one_eq_mod b.toNat 2
  change b.toNat &&& 3 = b.toNat % 4 at low
  change (b.toNat &&& 3) % 4 ||| _ = b.toNat % 4
  rw [low]
  simp

lemma inputMask_seedPack (b : BitVec 8) (bits : Fin 3 × Bool → Bool) (v : Fin 3 × Bool) :
    inputMask (seedPack b bits) v = bits v := by
  obtain ⟨axis, sign⟩ := v
  fin_cases axis <;> cases sign <;>
    simp [inputMask, seedPack] <;> rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBoolListLE]
  all_goals rfl

/-! ## B. Traversal of the species row -/

variable {L : ℕ}

/-- One write to the current byte row, consulting only the low type bits of neighbors
(`common/lattice.hpp:125–129`). -/
def seedByteWrite (bytes : Site L → BitVec 8) (x : Site L) : Site L → BitVec 8 :=
  Function.update bytes x (seedPack (bytes x) fun v => decide ((bytes (signedStep x v)).toNat % 4 ≠ 0))

lemma seedByteWrite_type (bytes : Site L → BitVec 8) (x y : Site L) :
    (seedByteWrite bytes x y).toNat % 4 = (bytes y).toNat % 4 := by
  by_cases h : y = x <;> simp [seedByteWrite, h, seedPack_type]

/-- The mask pass over an ordered sequence, not a simultaneous map (`common/lattice.hpp:125–129`). -/
def seedBytePass (bytes : Site L → BitVec 8) (order : List (Site L)) : Site L → BitVec 8 :=
  order.foldl seedByteWrite bytes

private lemma seedBytePass_at (order : List (Site L)) (bytes : Site L → BitVec 8) (x : Site L) :
    (seedBytePass bytes order x).toNat % 4 = (bytes x).toNat % 4 ∧
    ∀ v, inputMask (seedBytePass bytes order x) v = if x ∈ order then
      decide ((bytes (signedStep x v)).toNat % 4 ≠ 0) else inputMask (bytes x) v := by
  induction order generalizing bytes with
  | nil => simp [seedBytePass]
  | cons y ys ih =>
    rw [show seedBytePass bytes (y :: ys) = seedBytePass (seedByteWrite bytes y) ys by rfl]
    obtain ⟨ht, hb⟩ := ih (seedByteWrite bytes y)
    refine ⟨ht.trans (seedByteWrite_type bytes y x), fun v => ?_⟩
    rw [hb, seedByteWrite_type]
    by_cases h : x ∈ ys
    · simp [h]
    · by_cases he : x = y <;> simp [h, he, seedByteWrite, inputMask_seedPack]

lemma seedBytePass_correct (bytes : Site L → BitVec 8) (order : List (Site L)) (σ : Site L → Fin 3)
    (types : ∀ x, (bytes x).toNat % 4 = (σ x).val) (covers : ∀ x, x ∈ order) :
    (∀ x, (seedBytePass bytes order x).toNat % 4 = (σ x).val) ∧
    CorrectMask σ (fun x => inputMask (seedBytePass bytes order x)) := by
  refine ⟨fun x => (seedBytePass_at order bytes x).1.trans (types x), fun x v => ?_⟩
  change inputMask (seedBytePass bytes order x) v = _
  rw [(seedBytePass_at order bytes x).2, ite_eq_left (covers x), types]
  simp

lemma initByteWord_seedBytePass (K : Bool) (σ : Site L → Fin 3) (x : Site L)
    (bytes : Site L → BitVec 8) (order : List (Site L))
    (types : ∀ z, (bytes z).toNat % 4 = (σ z).val) (covers : ∀ z, z ∈ order) :
    initByteWord K (seedBytePass bytes order)
      (fun z => (seedBytePass_correct bytes order σ types covers).1 z ▸ (σ z).isLt) x =
      rebuildWord K σ x := by
  obtain ⟨ht, hm⟩ := seedBytePass_correct bytes order σ types covers
  exact initByteWord_eq_rebuildWord K σ x _ _ (fun z => Fin.ext (ht z)) hm

end Physlib.CondensedMatter.NishikawaHukushima
