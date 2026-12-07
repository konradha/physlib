/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezardTaggedMoves
public import Physlib.CondensedMatter.LatticeModels.BiroliMezardTrace

/-!
# The production sweep clock for the t154 mixture

## i. Overview

A sweep counts one eligible attempt per particle, not one raw draw per site or one accepted
move per particle. For either fixed mode we iterate the ideal kernel on this clock. Separately,
on a supplied finite raw tape we stop at the requested budget or report exhaustion. This
pathwise statement does not model a generator, machine-counter overflow or termination on an
arbitrary tape.

## ii. Key results

- `taggedSweepKernel_invariant` and `sweepKernel_invariant` preserve the two canonical laws.
- `map_taggedSweepKernel` forgets tags throughout any number of sweeps.
- `Cache.consumeBudget_spec` identifies the consumed prefix and its exact eligible count.

## iii. Table of contents

- A. The ideal particle clock
- B. Stopping a finite packed replay

## iv. References

- Darst–Reichman–Biroli, §II: canonical local translations. [ref: darst_lattice_2010]
- Alternate `lattice-exploration` revision `2a0caa9`, `native/cpu/bm.cpp`, lines 38–59
  (raw cursor, counted attempts and acceptances), 71–77 (particle sweep budget).
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open MeasureTheory ProbabilityTheory

/-! ## A. The ideal particle clock -/

/-- Occupied species blocks only: vacancy zero has no tag (`native/common/bm.hpp`, §§`unpack`,
`species`). -/
def particleCount (n : Fin 4 → ℕ) : ℕ := ∑ a : Fin 3, n a.succ

lemma card_particleTags (n : Fin 4 → ℕ) :
    Fintype.card ((a : Fin 3) × Fin (n a.succ)) = particleCount n := by
  simp [particleCount, Fintype.card_sigma]

@[simp] lemma particleCount_t154 (L q : ℕ) : particleCount (t154Inventory L q) = 10 * q := by
  simp [particleCount, t154Inventory, Fin.sum_univ_succ]
  omega

section Ideal

variable {L : ℕ} [NeZero L] {n : Fin 4 → ℕ}

/-- The species law of `sweeps * particles` ideal counted attempts (`bm.cpp`, §`step`). -/
noncomputable def sweepKernel (m : Mode) (sweeps : ℕ) : Kernel (State L n) (State L n) :=
  kernel m ^ (sweeps * particleCount n)

/-- The same fixed-mode clock with the particle numbers retained (`bm.cpp`, §`step`). -/
noncomputable def taggedSweepKernel (m : Mode) (sweeps : ℕ) :
    Kernel (TaggedState L n) (TaggedState L n) :=
  taggedKernel m ^ (sweeps * particleCount n)

private lemma markov_pow {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (k : ℕ) : IsMarkovKernel (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ k ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((κ ^ k) ∘ₖ κ))

instance (m : Mode) [NeZero (choices L n m)] (sweeps : ℕ) :
    IsMarkovKernel (sweepKernel (L := L) (n := n) m sweeps) := markov_pow _ _

instance (m : Mode) [NeZero (choices L n m)] (sweeps : ℕ) :
    IsMarkovKernel (taggedSweepKernel (L := L) (n := n) m sweeps) := markov_pow _ _

/-- Invariance for the species clock, assuming counted attempts exist. -/
lemma sweepKernel_invariant (m : Mode) [NeZero (choices L n m)] (sweeps : ℕ)
    (kB : BoltzmannConstant) (T : Temperature) :
    (sweepKernel m sweeps).Invariant ((ensemble L n).μProd kB T) :=
  (invariant m kB T).pow _

/-- Invariance for the tagged clock, without any mixing assumption. -/
lemma taggedSweepKernel_invariant (m : Mode) [NeZero (choices L n m)] (sweeps : ℕ)
    (kB : BoltzmannConstant) (T : Temperature) :
    (taggedSweepKernel m sweeps).Invariant ((taggedEnsemble L n).μProd kB T) :=
  (taggedKernel_invariant m kB T).pow _

/-- Projection from every initial labeling, not only from equilibrium. -/
lemma map_taggedSweepKernel (m : Mode) (sweeps : ℕ) (σ : TaggedState L n) :
    (taggedSweepKernel m sweeps σ).map (fun τ : TaggedState L n ↦ τ.1) =
      sweepKernel m sweeps σ.1 := by
  let f := fun τ : TaggedState L n ↦ τ.1
  have hf : Measurable f := measurable_of_countable _
  let π := Kernel.deterministic f hf
  have step_eq : π ∘ₖ taggedKernel m = kernel m ∘ₖ π := by
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]
    ext1 τ
    exact (Kernel.map_apply _ hf τ).trans (map_taggedKernel m τ)
  have iterate_eq (k : ℕ) : π ∘ₖ (taggedKernel m ^ k) = (kernel m ^ k) ∘ₖ π := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (Kernel.comp_id π).trans (Kernel.id_comp π).symm
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change π ∘ₖ ((taggedKernel m ^ k) ∘ₖ taggedKernel m) =
        ((kernel m ^ k) ∘ₖ kernel m) ∘ₖ π
      rw [← Kernel.comp_assoc, ih, Kernel.comp_assoc, step_eq, Kernel.comp_assoc]
  have h := iterate_eq (sweeps * particleCount n)
  rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap] at h
  exact (Kernel.map_apply _ hf σ).symm.trans (congrArg (fun κ : Kernel _ _ ↦ κ σ) h)

end Ideal

/-! ## B. Stopping a finite packed replay -/

namespace Cache

variable {L : ℕ}

/-- Advance the raw cursor on every candidate but spend one unit only on `some` (both rejection
and acceptance). Return the final packed state and the unread suffix. A zero budget reads
nothing; exhaustion with a positive budget returns `none` (`bm.cpp`, §`advance`). -/
def consumeBudget (p : Packed L) : ℕ → List (Raw L) → Option (Packed L × List (Raw L))
  | 0, rs => some (p, rs)
  | _ + 1, [] => none
  | k + 1, r :: rs =>
    let d := decision p r
    let p' := if d = some true then apply p (endpoints r.1 r.2).1 (endpoints r.1 r.2).2 else p
    consumeBudget p' (if d.isSome then k else k + 1) rs

/-- Count eligible decisions against the *evolving* cache, including rejections (`bm.cpp`,
lines 48–56). -/
def eligibleCount (p : Packed L) : List (Raw L) → ℕ
  | [] => 0
  | r :: rs => (if (decision p r).isSome then 1 else 0) + eligibleCount (packedAttempt p r) rs

private lemma consumeBudget_cons (p : Packed L) (k : ℕ) (r : Raw L) (rs : List (Raw L)) :
    consumeBudget p (k + 1) (r :: rs) =
      consumeBudget (packedAttempt p r) (if (decision p r).isSome then k else k + 1) rs := rfl

/-- A successful call consumes exactly its budget of eligible attempts. Its state is the packed
replay of that prefix, and the rest of the supplied tape is untouched. -/
lemma consumeBudget_spec (p : Packed L) (k : ℕ) (rs : List (Raw L)) (p' : Packed L)
    (rest : List (Raw L)) (h : consumeBudget p k rs = some (p', rest)) :
    ∃ used, rs = used ++ rest ∧ eligibleCount p used = k ∧ used.foldl packedAttempt p = p' := by
  induction rs generalizing p k with
  | nil =>
    cases k <;> simp [consumeBudget] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl⟩
  | cons r rs ih =>
    cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ := by simpa [consumeBudget] using h
      exact ⟨[], rfl, rfl, rfl⟩
    | succ k =>
      rw [consumeBudget_cons] at h
      obtain ⟨used, hu, hc, hp⟩ := ih _ _ h
      refine ⟨r :: used, congrArg (r :: ·) hu, ?_, hp⟩
      simp only [eligibleCount, hc]
      split <;> omega

/-- Finite-tape truncation is failure precisely when the supplied prefix is too short in
*eligible* time. In particular a tape of redraws cannot pay a positive budget. -/
lemma consumeBudget_eq_none_iff (p : Packed L) (k : ℕ) (rs : List (Raw L)) :
    consumeBudget p k rs = none ↔ eligibleCount p rs < k := by
  induction rs generalizing p k with
  | nil => cases k <;> simp [consumeBudget, eligibleCount]
  | cons r rs ih =>
    cases k with
    | zero => simp [consumeBudget]
    | succ k => rw [consumeBudget_cons, ih, eligibleCount]; split <;> omega

/-- On a t154 sweep budget, replay from unpack performs `sweeps * (10*q)` eligible attempts.
Its final bytes and tags agree with a full packing check on exactly the consumed raw prefix. -/
lemma consume_t154_spec [NeZero L] (hL : 4 ≤ L) (q sweeps : ℕ) (s : LegalTags L q)
    (sites : List (PeriodicCubic.Site L)) (hn : sites.Nodup) (hc : ∀ x, x ∈ sites)
    (rs rest : List (Raw L)) (p' : Packed L)
    (h : consumeBudget (unpack q s.val sites) (sweeps * particleCount (t154Inventory L q)) rs =
      some (p', rest)) :
    ∃ used, rs = used ++ rest ∧ eligibleCount (unpack q s.val sites) used = sweeps * (10 * q) ∧
      p' = rebuild q (used.foldl referenceAttempt s).val := by
  obtain ⟨used, hu, hcount, hp⟩ := consumeBudget_spec _ _ _ _ _ h
  exact ⟨used, hu, by simpa using hcount, hp.symm.trans (replay_unpack hL q s sites hn hc used)⟩

end Cache

end Physlib.CondensedMatter.BiroliMezard
