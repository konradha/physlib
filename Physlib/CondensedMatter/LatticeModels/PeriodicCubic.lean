/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Periodic simple cubic lattice

Sites have three coordinates modulo the side length; a nearest-neighbor step changes one coordinate.

## i. Overview

On a finite box (`L > 0`), a site and a positive axis index one interaction bond. These indices
remain distinct even when their unordered endpoint pairs coincide. At `L = 2`, for example,
positive and negative steps along one axis reach the same site. At `L ≥ 3` all six neighbors
are distinct. We do not regard `L = 0` as a finite box: `ZMod 0` is the ring of integers.

## ii. Key results

- `card_bondIndex` counts the positive-axis bond indices of a finite box.
- `signedStep_injective` distinguishes the six neighbors of each site for `L ≥ 3`.

## iii. Table of contents

- A. Sites and nearest-neighbor steps

## iv. References

* Janus Collaboration, §II A, Eq. (1): cubic periodic nearest-neighbor bonds.
  [ref: baity_jesi_critical_2013]
* Nishikawa and Hukushima, Eq. (1): the nearest-neighbor shell of a site.
  [ref: nishikawa_lattice_2020]
-/

@[expose] public section

namespace Physlib.CondensedMatter.PeriodicCubic

/-! ## A. Sites and nearest-neighbor steps -/

/-- Site of the periodic cubic box of side `L` (Janus, §II A, Eq. (1)). -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L

variable {L : ℕ}

/-- The neighbor in the given axis and sign (`true` means positive), in the shell of
Nishikawa and Hukushima, Eq. (1). -/
def signedStep (x : Site L) (v : Fin 3 × Bool) : Site L := fun i =>
  if i = v.1 then x i + (if v.2 then 1 else -1) else x i

/-- Endpoint of the positive `d`-bond from `x` (Janus, §II A, Eq. (1)). -/
def posStep (x : Site L) (d : Fin 3) : Site L := signedStep x (d, true)

/-- Site whose positive `d`-bond ends at `x` (Janus, §II A, Eq. (1)). -/
def negStep (x : Site L) (d : Fin 3) : Site L := signedStep x (d, false)

@[simp] lemma negStep_posStep (x : Site L) (d : Fin 3) : negStep (posStep x d) d = x := by
  funext i
  by_cases h : i = d <;> simp [posStep, negStep, signedStep, h, add_assoc]

@[simp] lemma posStep_negStep (x : Site L) (d : Fin 3) : posStep (negStep x d) d = x := by
  funext i
  by_cases h : i = d <;> simp [posStep, negStep, signedStep, h, add_assoc]

/-- Counting indexed interactions in Janus, §II A, Eq. (1), does not require distinct neighbors. -/
lemma card_bondIndex (L : ℕ) [NeZero L] : Fintype.card (Site L × Fin 3) = L ^ 3 * 3 := by
  simp only [Site, Fintype.card_prod, Fintype.card_pi_const, ZMod.card, Fintype.card_fin]

/-- For `L ≥ 3`, the six terms of the nearest-neighbor sum in Nishikawa and Hukushima,
Eq. (1), read six different sites. -/
lemma signedStep_injective (hL : 3 ≤ L) (x : Site L) : Function.Injective (signedStep x) := by
  rintro ⟨d, s⟩ ⟨e, t⟩ h
  have hc := congrFun h d
  have : Fact (1 < L) := ⟨by omega⟩
  obtain rfl : d = e := by
    by_contra hd
    cases s <;> simp [signedStep, hd] at hc
  have hs : (if s then 1 else -1 : ZMod L) = (if t then 1 else -1) := by
    simpa [signedStep] using hc
  have hn : (-1 : ZMod L) ≠ 1 := fun he => by
    rcases ZMod.neg_one_eq_one_iff.mp he with he | he <;> omega
  cases s <;> cases t
  · rfl
  · exact (hn hs).elim
  · exact (hn hs.symm).elim
  · rfl

end Physlib.CondensedMatter.PeriodicCubic
