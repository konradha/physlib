/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCache
import Mathlib.Tactic.IntervalCases

/-!
# Packed words of the Nishikawa–Hukushima CPU cache

## i. Overview

Each `uint16_t` contains a species, its occupied-neighbor count, and a biased upper field.
The upper field stores the sum of neighboring charges alone (`K = false`) or that sum plus
the on-site base (`K = true`). All counts and charge sums retain directional multiplicity.

## ii. Key results

- `wordPotential_rebuildWord` decodes the same physical potential from either layout.
- `packWord_add` implements a signed field update modulo the CPU word size.
- `initByteWord_eq_rebuildWord` connects six-bit mask popcounts in the input bytes to a fresh cache.

## iii. Table of contents

- A. Layouts and modular arithmetic
- B. Bounds and field extraction
- C. Masked initialization

## iv. References

- Nishikawa and Hukushima, Eq. (1): [ref: nishikawa_lattice_2020].
- CPU cache: `solid-final/cpu/fast.hpp:13–20,45–51,60–122`.
- Input bytes: `solid-final/common/lattice.hpp:23–39,74–86,125–129`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

/-! ## A. Layouts and modular arithmetic -/

/-- The CPU's `uint16_t` ring (`fast.hpp:47,65–73,94–100`). -/
abbrev PackedWord := ZMod 65536

/-- Sum of the six neighboring coordination excesses of Eq. (1) (`fast.hpp:112–116`). -/
def shellCharge {L : ℕ} (σ : Site L → Fin 3) (x : Site L) : ℤ :=
  ∑ v : Fin 3 × Bool, charge (σ (signedStep x v)) (coordination σ (signedStep x v))

/-- Biased upper field including the optional on-site contribution (`fast.hpp:117`). -/
def upperField (K : Bool) (t : Fin 3) (m S : ℤ) := S + (if K then cacheBase t m + 64 else 32)

/-- Site type, coordination and biased charge field narrowed to 16 bits (`fast.hpp:117–118`). -/
def packWord (K : Bool) (t : Fin 3) (m S : ℤ) : PackedWord :=
  (((t.val : ℤ) + 4 * m + 32 * upperField K t m S : ℤ) : PackedWord)

/-- Fresh reconstruction using the actual species field of Eq. (1) (`fast.hpp:109–119`). -/
def rebuildWord {L : ℕ} (K : Bool) (σ : Site L → Fin 3) (x : Site L) : PackedWord :=
  packWord K (σ x) (coordination σ x) (shellCharge σ x)

/-- The sum of the signed low-field, scatter and base changes gives the new word modulo
`2^16`, without any bound on individual additions (`fast.hpp:65–73,93–100`). -/
lemma packWord_add (K : Bool) (t u : Fin 3) (m n S T : ℤ) :
    packWord K t m S + (((u.val : ℤ) + 4 * n - ((t.val : ℤ) + 4 * m) +
      32 * ((T - S) + (if K then cacheBase u n - cacheBase t m else 0)) : ℤ) : PackedWord) =
      packWord K u n T := by
  unfold packWord
  rw [← Int.cast_add]
  congr 1
  cases K <;> simp [upperField] <;> omega

/-! ## B. Bounds and field extraction -/

private lemma sum_six_bounds (f : Fin 3 × Bool → ℤ) (a b : ℤ) (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    6 * a ≤ ∑ v, f v ∧ ∑ v, f v ≤ 6 * b := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (hf v).1)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (hf v).2)
  simpa [Fintype.card_prod] using And.intro ha hb

/-- Coordination in Eq. (1) counts at most six directions, even with repeated sites. -/
lemma coordination_bounds {L : ℕ} (σ : Site L → Fin 3) (x : Site L) :
    0 ≤ coordination σ x ∧ coordination σ x ≤ 6 := by
  have h (v : Fin 3 × Bool) : 0 ≤ occupation (σ (signedStep x v)) ∧
      occupation (σ (signedStep x v)) ≤ 1 := by unfold occupation; split <;> decide
  simpa [coordination] using sum_six_bounds _ 0 1 h

/-- Bound on the CPU charge including vacancies (`fast.hpp:13,17`). -/
lemma charge_bounds (t : Fin 3) {m : ℤ} (hm : 0 ≤ m ∧ m ≤ 6) :
    -5 ≤ charge t m ∧ charge t m ≤ 3 := by
  fin_cases t <;> simp [charge, occupation, preferred] <;> omega

/-- The CPU base ranges from `-15` (type two at count five) to `21` (vacant at count six)
(`fast.hpp:13–16`). -/
lemma cacheBase_bounds (t : Fin 3) {m : ℤ} (hm : 0 ≤ m ∧ m ≤ 6) :
    -15 ≤ cacheBase t m ∧ cacheBase t m ≤ 21 := by
  obtain ⟨hl, hu⟩ := hm
  interval_cases m <;> fin_cases t <;> decide

/-- Six charge contributions bound the unbiased CPU field (`fast.hpp:112–117`). -/
lemma shellCharge_bounds {L : ℕ} (σ : Site L → Fin 3) (x : Site L) :
    -30 ≤ shellCharge σ x ∧ shellCharge σ x ≤ 18 := by
  exact sum_six_bounds _ (-5) 3 fun v => charge_bounds _ (coordination_bounds σ (signedStep x v))

/-- Bounds for each complete upper field (`fast.hpp:117`). -/
lemma upperField_bounds (K : Bool) (t : Fin 3) {m S : ℤ} (hm : 0 ≤ m ∧ m ≤ 6)
    (hS : -30 ≤ S ∧ S ≤ 18) :
    (if K then 19 else 2) ≤ upperField K t m S ∧ upperField K t m S ≤ (if K then 103 else 50) := by
  have h := cacheBase_bounds t hm
  cases K <;> simp only [upperField, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Two least-significant bits (`fast.hpp:121`), as an integer code even on malformed words. -/
def wordType (w : PackedWord) : ℕ := w.val % 4

/-- Species in a valid CPU word (`fast.hpp:121`); the unused code three is mapped to zero. -/
def wordSpecies (w : PackedWord) : Fin 3 := Fin.ofNat 3 (wordType w)

/-- Bits two through four, `(cell >> 2) & 7` (`fast.hpp:122`). -/
def wordCount (w : PackedWord) : ℤ := ↑((w.val / 4) % 8)

/-- Upper eleven bits minus the layout bias (`fast.hpp:48`). -/
def wordCached (K : Bool) (w : PackedWord) : ℤ := ↑(w.val / 32) - (if K then 64 else 32)

/-- Reconstructed potential; the false layout adds the on-site base on read (`fast.hpp:49–51`). -/
def wordPotential (K : Bool) (w : PackedWord) : ℤ := wordCached K w +
  (if K then 0 else cacheBase (wordSpecies w) (wordCount w))

/-- The decoder equals the literal unsigned shifts and masks even on a malformed word
(`fast.hpp:48,121–122`); only the subsequent physical interpretation needs consistency. -/
lemma wordFields_eq_bitwise (K : Bool) (w : PackedWord) :
    wordType w = (w.val &&& 3) ∧ wordCount w = ((w.val >>> 2 &&& 7 : ℕ) : ℤ) ∧
    wordCached K w = ((w.val >>> 5 : ℕ) : ℤ) - (if K then 64 else 32) := by
  have low := Nat.and_two_pow_sub_one_eq_mod w.val 2
  have count := Nat.and_two_pow_sub_one_eq_mod (w.val / 4) 3
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact ⟨low.symm, congrArg Nat.cast count.symm, rfl⟩

/-- All physically possible field values fit before the cast (`fast.hpp:117–118`). -/
lemma packWord_val (K : Bool) (t : Fin 3) {m S : ℤ} (hm : 0 ≤ m ∧ m ≤ 6)
    (hS : -30 ≤ S ∧ S ≤ 18) :
    ((packWord K t m S).val : ℤ) = (t.val : ℤ) + 4 * m + 32 * upperField K t m S := by
  have hh := upperField_bounds K t hm hS
  have ht := t.isLt
  unfold packWord
  rw [ZMod.val_intCast, Int.emod_eq_of_lt] <;> cases K <;> simp at hh <;> omega

/-- Independent field extraction, including the biased upper component (`fast.hpp:48,121–122`). -/
lemma packWord_fields (K : Bool) (t : Fin 3) {m S : ℤ} (hm : 0 ≤ m ∧ m ≤ 6)
    (hS : -30 ≤ S ∧ S ≤ 18) :
    wordType (packWord K t m S) = t.val ∧ wordCount (packWord K t m S) = m ∧
    (((packWord K t m S).val / 32 : ℕ) : ℤ) = upperField K t m S := by
  have hv := packWord_val K t hm hS
  have ht := t.isLt
  unfold wordType wordCount
  omega

variable {L : ℕ} (K : Bool) (σ : Site L → Fin 3) (x : Site L)

/-- Numeric bounds for the entire stored `uint16_t` for every species field
(`fast.hpp:117–118`); no no-overflow condition on the configuration is needed. -/
lemma rebuildWord_bounds : (if K then 608 else 64) ≤ (rebuildWord K σ x).val ∧
    (rebuildWord K σ x).val ≤ (if K then 3322 else 1626) := by
  have hm := coordination_bounds σ x
  have hS := shellCharge_bounds σ x
  have hh := upperField_bounds K (σ x) hm hS
  have ht := (σ x).isLt
  have hv := packWord_val K (σ x) hm hS
  unfold rebuildWord
  cases K <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> omega

@[simp] lemma wordType_rebuildWord : wordType (rebuildWord K σ x) = (σ x).val :=
  (packWord_fields K _ (coordination_bounds σ x) (shellCharge_bounds σ x)).1

@[simp] lemma wordSpecies_rebuildWord : wordSpecies (rebuildWord K σ x) = σ x := by
  apply Fin.ext
  simp [wordSpecies]

@[simp] lemma wordCount_rebuildWord : wordCount (rebuildWord K σ x) = coordination σ x :=
  (packWord_fields K _ (coordination_bounds σ x) (shellCharge_bounds σ x)).2.1

@[simp] lemma wordCached_rebuildWord : wordCached K (rebuildWord K σ x) = shellCharge σ x +
    (if K then cacheBase (σ x) (coordination σ x) else 0) := by
  unfold wordCached rebuildWord
  rw [(packWord_fields K _ (coordination_bounds σ x) (shellCharge_bounds σ x)).2.2]
  cases K <;> simp [upperField]
  omega

@[simp] lemma wordPotential_rebuildWord : wordPotential K (rebuildWord K σ x) = potential σ x := by
  cases K <;> simp [wordPotential, potential, shellCharge, add_comm]

/-! ## C. Masked initialization -/

/-- Popcount of the six input occupancy bits, labeled by signed direction (`fast.hpp:110–115`). -/
def maskCount (bits : Fin 3 × Bool → Bool) : ℤ := ∑ v, (bits v).toInt

/-- Consistency of each input mask bit with the species at the corresponding neighbor
(`common/lattice.hpp:125–129`). -/
def CorrectMask (σ : Site L → Fin 3) (mask : Site L → Fin 3 × Bool → Bool) : Prop :=
  ∀ x v, mask x v = decide (σ (signedStep x v) ≠ 0)

/-- The CPU initializer obtains *all* counts from the supplied masks, not by inspecting the
surrounding species (`fast.hpp:109–119`). -/
def initWord (K : Bool) (σ : Site L → Fin 3) (mask : Site L → Fin 3 × Bool → Bool)
    (x : Site L) : PackedWord := packWord K (σ x) (maskCount (mask x))
  (∑ v : Fin 3 × Bool, charge (σ (signedStep x v)) (maskCount (mask (signedStep x v))))

lemma maskCount_eq_coordination {σ : Site L → Fin 3} {mask : Site L → Fin 3 × Bool → Bool}
    (h : CorrectMask σ mask) (x : Site L) : maskCount (mask x) = coordination σ x := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : σ (signedStep x v) = 0 <;> simp [h x v, occupation, hv]

lemma initWord_eq_rebuildWord (mask : Site L → Fin 3 × Bool → Bool) (h : CorrectMask σ mask) :
    initWord K σ mask x = rebuildWord K σ x := by
  simp [initWord, rebuildWord, shellCharge, maskCount_eq_coordination h]

/-- Two-bit input species, excluding the unused code three (`common/lattice.hpp:26–29,38`). -/
def inputSpecies (b : BitVec 8) (valid : b.toNat % 4 < 3) : Fin 3 := ⟨b.toNat % 4, valid⟩

/-- Input mask bits are ordered `+x,-x,+y,-y,+z,-z` above the type field
(`common/lattice.hpp:35–39,77–82,125–129`). -/
def inputMask (b : BitVec 8) (v : Fin 3 × Bool) : Bool :=
  b.getLsbD (2 + 2 * v.1.val + (!v.2).toNat)

/-- Summing the directional bits is precisely the constructor's popcount of the shifted byte
(`fast.hpp:111,115`), for every possible input byte. -/
lemma maskCount_inputMask :
    ∀ b : BitVec 8, maskCount (inputMask b) = ((b >>> 2).cpop.toNat : ℤ) := by
  decide

/-- Initialize from literal input bytes using their own and neighboring mask popcounts
(`fast.hpp:107–119`). No species array is used to repair an inconsistent mask. -/
def initByteWord (K : Bool) (bytes : Site L → BitVec 8) (valid : ∀ x, (bytes x).toNat % 4 < 3)
    (x : Site L) : PackedWord :=
  let t := fun z => inputSpecies (bytes z) (valid z)
  let m := fun z => (((bytes z >>> 2).cpop.toNat) : ℤ)
  packWord K (t x) (m x) (∑ v : Fin 3 × Bool, charge (t (signedStep x v)) (m (signedStep x v)))

lemma initByteWord_eq_rebuildWord (bytes : Site L → BitVec 8)
    (valid : ∀ z, (bytes z).toNat % 4 < 3) (species : ∀ z, inputSpecies (bytes z) (valid z) = σ z)
    (bits : CorrectMask σ (fun z => inputMask (bytes z))) :
    initByteWord K bytes valid x = rebuildWord K σ x := by
  simpa only [initByteWord, initWord, species, maskCount_inputMask] using
    initWord_eq_rebuildWord K σ x _ bits

end Physlib.CondensedMatter.NishikawaHukushima
