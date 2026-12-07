/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezardLegality

/-!
# Byte cache of the tagged t154 packing

## i. Overview

The alternate CPU implementation stores a tag array alongside bytes `4*m + s`: `s` is the
species of the tag, `m` the number of occupied signed neighbors. The model below operates on
bytes modulo 256, not saturating natural subtraction. Tags are represented by their unsigned
values. The accepted update neither tests legality nor rebuilds counts. For a hop it folds the
six *ordered* neighbor-write pairs at each observed address: an address in both shells sees
both writes. An exchange changes only the endpoint species and tags.

## ii. Key results

- `unpack_eq_rebuild` identifies the result of the two packing passes after validation.
- `apply_rebuild` identifies an in-place accepted update with a fresh packing of swapped tags.

## iii. Table of contents

- A. Byte layout and reconstruction
- B. Initialization passes
- C. Endpoint and shell writes
- D. Agreement with a full reconstruction

## iv. References

- Darst, Reichman and Biroli, §II: the t154 mixture. [ref: darst_lattice_2010]
- Alternate implementation `lattice-exploration` revision `2a0caa9`, `native/common/bm.hpp`,
  lines 21–24, 68–81, 101–122. The compiled side is 15. This is a functional model of the
  successful packing and update paths, not a proof of pointer validity or constructive seeding.
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard.Cache

open PeriodicCubic

variable {L : ℕ}

/-! ## A. Byte layout and reconstruction -/

/-- The two arrays in `bm.hpp`, lines 68–81; labels denote the values of the unsigned tags. -/
structure Packed (L : ℕ) where
  /-- Species and occupied-neighbor count byte. -/
  cells : Site L → BitVec 8
  /-- Zero for a vacancy, otherwise the particle identifier. -/
  labels : Site L → ℕ

/-- Species in the low two bits (`bm.hpp`, line 69). -/
def cellSpecies (w : BitVec 8) : Fin 4 := Fin.ofNat 4 w.toNat

/-- Occupied signed-neighbor count in the high six bits (`bm.hpp`, lines 55, 118–120). -/
def cellCount (w : BitVec 8) : ℕ := (w >>> 2).toNat

/-- Fresh count and species byte (`bm.hpp`, lines 113–120). -/
def encode (s : Fin 4) (m : ℕ) : BitVec 8 := BitVec.ofNat 8 m * 4 + BitVec.ofNat 8 s.val

/-- Reference reconstruction from tag species and their occupied-neighbor counts
(`bm.hpp`, lines 101–122); the particle inventory is `10*q`. -/
def rebuild (q : ℕ) (labels : Site L → ℕ) : Packed L :=
  let σ := speciesOfTag q ∘ labels
  ⟨fun x ↦ encode (σ x) (occupiedNeighbors σ x), labels⟩

private lemma mask_nat (w : BitVec 8) : (w &&& 3).toNat = w.toNat % 4 := by
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 2

/-- The arithmetic decoder reads precisely the source's unsigned mask (`bm.hpp`, line 69). -/
lemma cellSpecies_val (w : BitVec 8) : (cellSpecies w).val = (w &&& 3).toNat :=
  (mask_nat w).symm

private lemma count_bound (σ : Site L → Fin 4) (x : Site L) : occupiedNeighbors σ x ≤ 6 := by
  calc
    _ ≤ ∑ _ : Fin 3 × Bool, 1 := Finset.sum_le_sum fun d _ ↦ by split <;> decide
    _ = 6 := by decide

private lemma encode_nat (s : Fin 4) (m : ℕ) (hm : m ≤ 6) :
    (encode s m).toNat = m * 4 + s.val := by
  have h : m * 4 + s.val < 2 ^ 8 := by have := s.isLt; omega
  have e : encode s m = BitVec.ofNat 8 (m * 4 + s.val) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]
    rfl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private lemma species_encode (s : Fin 4) (m : ℕ) (hm : m ≤ 6) : cellSpecies (encode s m) = s := by
  apply Fin.ext
  change (encode s m).toNat % 4 = _
  rw [encode_nat _ _ hm]
  have := s.isLt
  omega

@[simp] lemma cellSpecies_rebuild (q : ℕ) (labels : Site L → ℕ) (x : Site L) :
    cellSpecies ((rebuild q labels).cells x) = speciesOfTag q (labels x) :=
  species_encode _ _ (count_bound _ _)

@[simp] lemma cellCount_rebuild (q : ℕ) (labels : Site L → ℕ) (x : Site L) :
    cellCount ((rebuild q labels).cells x) = occupiedNeighbors (speciesOfTag q ∘ labels) x := by
  simp only [rebuild, cellCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    encode_nat _ _ (count_bound _ _)]
  have := (speciesOfTag q (labels x)).isLt
  simp only [Function.comp_apply, Nat.reducePow]
  omega

/-! ## B. Initialization passes -/

private lemma masked_encode (s : Fin 4) (m : ℕ) : encode s m &&& 3 = BitVec.ofNat 8 s.val := by
  unfold encode
  generalize BitVec.ofNat 8 m = w
  revert s w
  decide

private lemma or_count (s : Fin 4) (m : ℕ) :
    BitVec.ofNat 8 s.val ||| (BitVec.ofNat 8 m <<< 2) = encode s m := by
  unfold encode
  generalize BitVec.ofNat 8 m = w
  revert s w
  decide

/-- Successful count pass, `bm.hpp`, lines 116–121. Each iteration reads the *current* bytes,
masked for occupancy, and writes the count field of its owner. -/
def unpackAt (c : Site L → BitVec 8) (x : Site L) : Site L → BitVec 8 :=
  let m := occupiedNeighbors (cellSpecies ∘ c) x
  Function.update c x (c x ||| (BitVec.ofNat 8 m <<< 2))

/-- The two passes of `bm.hpp`, lines 106–121, on the successful validation path. `sites` is the
second pass's traversal of the box; labels have already passed range, inventory and uniqueness
checks, and the species packing is legal. No failed validation or exception is modeled. -/
def unpack (q : ℕ) (labels : Site L → ℕ) (sites : List (Site L)) : Packed L :=
  ⟨sites.foldl unpackAt (fun x ↦ BitVec.ofNat 8 (speciesOfTag q (labels x)).val), labels⟩

private lemma fold_unpack (σ : Site L → Fin 4) (sites : List (Site L)) (doneSites : Set (Site L))
    [DecidablePred (· ∈ doneSites)] (hn : sites.Nodup) (hd : ∀ x ∈ sites, x ∉ doneSites) :
    sites.foldl unpackAt (fun x ↦ encode (σ x)
      (if x ∈ doneSites then occupiedNeighbors σ x else 0)) =
      fun x ↦ encode (σ x) (if x ∈ sites ∨ x ∈ doneSites then occupiedNeighbors σ x else 0) := by
  induction sites generalizing doneSites with
  | nil => simp
  | cons a sites ih =>
    have ha := hd a (by simp)
    have hσ : (cellSpecies ∘ fun x ↦ encode (σ x)
        (if x ∈ doneSites then occupiedNeighbors σ x else 0)) = σ := by
      funext x
      apply species_encode
      split <;> first | exact count_bound _ _ | decide
    have step : unpackAt (fun x ↦ encode (σ x)
        (if x ∈ doneSites then occupiedNeighbors σ x else 0)) a =
        fun x ↦ encode (σ x) (if x ∈ insert a doneSites then occupiedNeighbors σ x else 0) := by
      funext x
      by_cases hx : x = a
      · subst x
        simp only [unpackAt, hσ, Function.update_self, ha, Set.mem_insert_iff, true_or,
          ↓reduceIte]
        simpa [encode] using or_count (σ a) (occupiedNeighbors σ a)
      · simp [unpackAt, hx]
    rw [List.foldl_cons, step, ih (insert a doneSites) hn.of_cons]
    · funext x
      simp [or_left_comm, or_assoc]
    · intro x hx
      exact fun he ↦ (Set.mem_insert_iff.mp he).elim (fun e ↦ hn.notMem (e ▸ hx))
        (hd x (by simp [hx]))

/-- After validation, visiting each site once gives exactly the fresh count and tag arrays
(`bm.hpp`, lines 101–122), in any order even though earlier neighbors already have high bits. -/
lemma unpack_eq_rebuild (q : ℕ) (labels : Site L → ℕ) (sites : List (Site L))
    (hn : sites.Nodup) (hc : ∀ x, x ∈ sites) : unpack q labels sites = rebuild q labels := by
  unfold unpack rebuild
  congr 1
  simpa [encode, hc] using fold_unpack (speciesOfTag q ∘ labels) sites ∅ hn (by simp)

/-! ## C. Endpoint and shell writes -/

/-- The native direction order, `ea_updates.hpp`, lines 97–100 (`bm.hpp`, line 21). -/
def directions : List (Fin 3 × Bool) :=
  [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- The two endpoint XOR writes of `bm.hpp`, lines 69–71. -/
def xorCells (c : Site L → BitVec 8) (a b : Site L) (x : Site L) : BitVec 8 :=
  let mask := (c a &&& 3) ^^^ (c b &&& 3)
  let w := if x = a then c x ^^^ mask else c x
  if x = b then w ^^^ mask else w

/-- Projection of a single direction's pair of byte writes (`bm.hpp`, lines 77–80). -/
def shellWrite (a b x : Site L) (w : BitVec 8) (d : Fin 3 × Bool) : BitVec 8 :=
  let w := if signedStep a d = x then w - 4 else w
  if signedStep b d = x then w + 4 else w

/-- Accepted transaction, `bm.hpp`, lines 68–81. Both tag writes and both XORs use the old
endpoints. A hop applies `-=4; +=4` in each direction (`+x,-x,+y,-y,+z,-z`); evaluating at
`x` is the projection of all twelve writes onto that address, without deduplication. -/
def apply (p : Packed L) (a b : Site L) : Packed L :=
  let c := xorCells p.cells a b
  let sa := cellSpecies (p.cells a)
  let sb := cellSpecies (p.cells b)
  ⟨if sa ≠ 0 ∧ sb ≠ 0 then c else
    let (u, v) := if sa = 0 then (b, a) else (a, b)
    fun x ↦ directions.foldl (shellWrite u v x) (c x), p.labels ∘ Equiv.swap a b⟩

/-! ## D. Agreement with a full reconstruction -/

private lemma xor_encode (s t : Fin 4) (m : ℕ) :
    encode s m ^^^ (BitVec.ofNat 8 s.val ^^^ BitVec.ofNat 8 t.val) = encode t m := by
  unfold encode
  generalize BitVec.ofNat 8 m = w
  revert s t w
  decide

private lemma xorCells_eq (σ : Site L → Fin 4) (m : Site L → ℕ) (a b x : Site L) (hab : a ≠ b) :
    xorCells (fun y ↦ encode (σ y) (m y)) a b x = encode (σ (Equiv.swap a b x)) (m x) := by
  by_cases hx : x = a
  · subst x
    simp only [xorCells, hab, ↓reduceIte, masked_encode, xor_encode, Equiv.swap_apply_left]
  by_cases hy : x = b
  · subst x
    simp only [xorCells, hx, ↓reduceIte, masked_encode, Equiv.swap_apply_right]
    rw [BitVec.xor_comm (BitVec.ofNat 8 (σ a).val), xor_encode]
  simp [xorCells, hx, hy, Equiv.swap_apply_of_ne_of_ne hx hy]

private def visits (a x : Site L) : List (Fin 3 × Bool) → ℕ
  | [] => 0
  | d :: ds => (if signedStep a d = x then 1 else 0) + visits a x ds

open scoped Fin.CommRing in
private lemma fold_balance (a b x : Site L) (ds : List (Fin 3 × Bool)) (w : BitVec 8) :
    ds.foldl (shellWrite a b x) w + BitVec.ofNat 8 (visits a x ds) * 4 =
      w + BitVec.ofNat 8 (visits b x ds) * 4 := by
  induction ds generalizing w with
  | nil => simp [visits]
  | cons d ds ih =>
    simp only [List.foldl_cons, visits, BitVec.ofNat_add]
    have h := ih (shellWrite a b x w d)
    generalize ds.foldl (shellWrite a b x) (shellWrite a b x w d) = r at h ⊢
    by_cases ha : signedStep a d = x <;> by_cases hb : signedStep b d = x <;>
      simp only [shellWrite, ha, hb, ↓reduceIte] at h ⊢ <;>
      rw [← BitVec.toFin_inj] at h ⊢ <;>
      simp only [BitVec.toFin_add, BitVec.toFin_mul, BitVec.toFin_sub, BitVec.toFin_ofNat,
        Fin.ofNat_eq_cast, Nat.cast_one, Nat.cast_zero] at h ⊢ <;>
      linear_combination h

private lemma visits_eq (hL : 3 ≤ L) (a x : Site L) :
    visits a x directions = (if adjacent x a then 1 else 0) := by
  rw [adjacent_comm x a, ← sum_hit hL, Fintype.sum_prod_type]
  simp only [directions, visits, Fintype.sum_bool, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  omega

open scoped Fin.CommRing in
private lemma balance_word (w m n u v s : BitVec 8) (h : n + u = m + v)
    (hw : w + u * 4 = m * 4 + s + v * 4) : w = n * 4 + s := by
  rw [← BitVec.toFin_inj] at h hw ⊢
  simp only [BitVec.toFin_add, BitVec.toFin_mul] at h hw ⊢
  linear_combination hw - (4#8).toFin * h

private lemma fold_hop (hL : 3 ≤ L) (σ : Site L → Fin 4) (a b x : Site L)
    (ha : σ a ≠ 0) (hb : σ b = 0) :
    let τ := σ ∘ Equiv.swap a b
    directions.foldl (shellWrite a b x) (encode (τ x) (occupiedNeighbors σ x)) =
      encode (τ x) (occupiedNeighbors τ x) := by
  have h := congrArg (BitVec.ofNat 8) (counts_hop hL ha hb x)
  simp only [BitVec.ofNat_add] at h
  apply balance_word _ _ _ _ _ _ h
  simpa only [visits_eq hL, encode] using fold_balance a b x directions
    (encode ((σ ∘ Equiv.swap a b) x) (occupiedNeighbors σ x))

/-- Any unlike-species transaction on a coherent pair of arrays yields the reconstruction of
its swapped tags (`bm.hpp`, lines 68–81). This includes either hop orientation and occupied
exchanges. Count maintenance needs only `3 ≤ L`; the legality test uses `4 ≤ L`. -/
lemma apply_rebuild (hL : 3 ≤ L) (q : ℕ) (labels : Site L → ℕ) (a b : Site L)
    (hunlike : speciesOfTag q (labels a) ≠ speciesOfTag q (labels b)) :
    apply (rebuild q labels) a b = rebuild q (labels ∘ Equiv.swap a b) := by
  let σ := speciesOfTag q ∘ labels
  have hab : a ≠ b := fun e ↦ hunlike (e ▸ rfl)
  have hxor := xorCells_eq σ (occupiedNeighbors σ) a b
  unfold apply
  simp only [cellSpecies_rebuild]
  change (⟨_, _⟩ : Packed L) = ⟨_, _⟩
  congr 1
  funext x
  let c := xorCells (fun y ↦ encode (σ y) (occupiedNeighbors σ y)) a b
  change ((if σ a ≠ 0 ∧ σ b ≠ 0 then c else
    let (u, v) := if σ a = 0 then (b, a) else (a, b)
    fun y ↦ directions.foldl (shellWrite u v y) (c y)) x) =
      encode ((σ ∘ Equiv.swap a b) x) (occupiedNeighbors (σ ∘ Equiv.swap a b) x)
  have hc : c x = _ := hxor x hab
  by_cases ha : σ a = 0
  · have hb : σ b ≠ 0 := fun h ↦ hunlike (ha.trans h.symm)
    simp only [ha, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hc]
    simpa only [Equiv.swap_comm b a, Function.comp_apply] using fold_hop hL σ b a x hb ha
  by_cases hb : σ b = 0
  · simp only [ha, hb, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hc]
    exact fold_hop hL σ a b x ha hb
  rw [ite_eq_left ⟨ha, hb⟩, hc, counts_exchange ha hb]
  rfl

end Physlib.CondensedMatter.BiroliMezard.Cache
