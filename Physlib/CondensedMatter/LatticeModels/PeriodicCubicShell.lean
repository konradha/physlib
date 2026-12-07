/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.PeriodicCubic

/-!
# Cubic nearest-neighbor shells

Two adjacent sites have no common neighbor on any periodic cubic box of side at least four.

## i. Overview

Every signed step is reversed by changing its sign. For `L ≥ 2` a step never returns to its
source, and for `L ≥ 3` the six shell sites are distinct (`signedStep_injective`). The stronger
bound `L ≥ 4` excludes axial triangles that wrap around a side of length three. It does not
require a checkerboard coloring: the result applies to odd as well as even sides.

## ii. Key results

- `signedStep_reverse` proves symmetry of the signed nearest-neighbor relation.
- `signedStep_signedStep_ne` excludes an intersection between the shells of adjacent sites.

## iii. Table of contents

- A. Reversing a step
- B. No triangles

## iv. References

- Nishikawa and Hukushima, Eq. (1): the nearest-neighbor coordination shell on the periodic box.
  [ref: nishikawa_lattice_2020]
- `common/lattice.hpp`, lines 74–83: the six periodic neighbors. `cpu/fast.hpp`, lines 131–144:
  the adjacent and common-neighbor cases of a hop.
-/

@[expose] public section

namespace Physlib.CondensedMatter.PeriodicCubic

variable {L : ℕ}

/-! ## A. Reversing a step -/

/-- The opposite signed direction takes a shell site back to its center. -/
@[simp] lemma signedStep_reverse (x : Site L) (v : Fin 3 × Bool) :
    signedStep (signedStep x v) (v.1, !v.2) = x := by
  obtain ⟨d, b⟩ := v
  cases b
  · exact posStep_negStep x d
  · exact negStep_posStep x d

/-- Self-bonds are absent once the side length is at least two. -/
lemma signedStep_ne_self (hL : 2 ≤ L) (x : Site L) (v : Fin 3 × Bool) : signedStep x v ≠ x := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  have hd := congrFun h v.1
  cases hb : v.2 <;> simp [signedStep, hb] at hd

/-! ## B. No triangles -/

/-- A signed step changes the modular sum of coordinates by its sign, including at a seam. -/
lemma sum_signedStep (x : Site L) (v : Fin 3 × Bool) :
    ∑ d, signedStep x v d = (∑ d, x d) + ((if v.2 then 1 else -1 : ℤ) : ZMod L) := by
  have h (d : Fin 3) : signedStep x v d = x d +
      (if d = v.1 then ((if v.2 then 1 else -1 : ℤ) : ZMod L) else 0) := by
    by_cases hd : d = v.1 <;> cases hb : v.2 <;> simp [signedStep, hd, hb]
  simp [h, Finset.sum_add_distrib]

/-- A neighbor of `x` and a neighbor of `signedStep x d` cannot coincide for `L ≥ 4`.
Otherwise the signed coordinate increments around the triangle would sum to zero modulo `L`. -/
lemma signedStep_signedStep_ne (hL : 4 ≤ L) (x : Site L) (d e f : Fin 3 × Bool) :
    signedStep (signedStep x d) f ≠ signedStep x e := by
  intro h
  have hs := congrArg (fun y : Site L => ∑ j, y j) h
  simp only [sum_signedStep, add_assoc, add_right_inj] at hs
  let k := (if d.2 then 1 else -1 : ℤ) + (if f.2 then 1 else -1) - (if e.2 then 1 else -1)
  have hz : (k : ZMod L) = 0 := by
    simpa only [k, Int.cast_sub, Int.cast_add, sub_eq_zero] using hs
  have hd : L ∣ k.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd k L).mp hz)
  have hk : k.natAbs = 1 ∨ k.natAbs = 3 := by
    dsimp [k]
    cases d.2 <;> cases f.2 <;> cases e.2 <;> decide
  have := Nat.le_of_dvd (by omega : 0 < k.natAbs) hd
  omega

end Physlib.CondensedMatter.PeriodicCubic
