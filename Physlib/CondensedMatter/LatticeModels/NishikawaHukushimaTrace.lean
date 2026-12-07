/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaInPlace
public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaNearPair
public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaSeedBytes
import Mathlib.Tactic.IntervalCases

/-!
# Replaying NH moves with a maintained cache

Both packed layouts reproduce the exact integer decisions and running energy on every prefix.

## i. Overview

Replay the same proposals and acceptance tests on the packed state and on a reference state
which computes the change by subtracting two total energies. The acceptance function can use
fixed words and rounded thresholds: it need not have the law of an exact Metropolis draw.
This is a deterministic implementation result, not a stationarity statement.

## ii. Key results

- `wordDelta_rebuild` connects the decoded fast-path branches to the integer Hamiltonian.
- `replay_rebuild` preserves all words and the running energy for any finite proposal sequence.

## iii. Table of contents

- A. Decisions from the maintained words
- B. Replay with a running energy

## iv. References

- Nishikawa and Hukushima, Eq. (1). [ref: nishikawa_lattice_2020]
- `solid-final/cpu/fast.hpp`, §§`delta`, `attempt` (lines 123–160).
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic

variable {L : ℕ} [NeZero L]

/-! ## A. Decisions from the maintained words -/

/-- Oriented hop branch of `fast.hpp`, §`delta`. Read counts and potentials from the stored words,
not by recomputing the configuration. The short-range predicate uses wrapped coordinates. -/
def wordHopDelta (K : Bool) (w : Site L → PackedWord) (localFlag : Bool) (a b : Site L) : ℤ :=
  let t := wordSpecies (w a)
  let m := fun x ↦ wordCount (w x)
  2 * (wordPotential K (w b) - wordPotential K (w a) - preferred t * m b -
    if localFlag = true ∨ wrappedL1 a b ≤ 2 then
      if localFlag = true ∨ b ∈ neighbors a then m a + m b - 2 * preferred t
      else commonCount (wordSpecies ∘ w) a b
    else 0)

/-- Branch on the two stored species as in `fast.hpp`, §§`delta`, `attempt`; a like-species
proposal has zero cost and the caller records it as a hold. -/
def wordDelta (K : Bool) (w : Site L → PackedWord) (localFlag : Bool) (a b : Site L) : ℤ :=
  let t := fun x ↦ wordSpecies (w x)
  let m := fun x ↦ wordCount (w x)
  if t a = t b then 0 else if t a = 0 then wordHopDelta K w localFlag b a
  else if t b = 0 then wordHopDelta K w localFlag a b
  else ownEnergy (t b) (m a) + ownEnergy (t a) (m b) - ownEnergy (t a) (m a) - ownEnergy (t b) (m b)

/-- Coherent packed reads, including the near-pair guard, yield the change of Eq. (1). -/
lemma wordDelta_rebuild (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3) (localFlag : Bool)
    (a b : Site L) (hl : localFlag = true → b ∈ neighbors a) :
    wordDelta K (rebuildWord K σ) localFlag a b = energy (σ ∘ Equiv.swap a b) - energy σ := by
  rw [energy_swap_sub, ← guardedSwapDelta_eq_affectedDelta hL σ localFlag a b hl]
  have hs : wordSpecies ∘ rebuildWord K σ = σ := funext fun _ ↦ by simp [Function.comp_apply]
  simp [wordDelta, wordHopDelta, guardedSwapDelta, guardedHopDelta, hs, siteEnergy]

/-! ## B. Replay with a running energy -/

/-- A raw draw in `fast.hpp`, §`draw64`: local draws always pick a signed neighbor;
nonlocal self-draws are invalid. The test is supplied with each draw, not assumed exact. -/
inductive Draw (L : ℕ) where
  | near (a : Site L) (d : Fin 3 × Bool) (accept : ℤ → Bool)
  | far (a b : Site L) (accept : ℤ → Bool)

/-- Apply a callback to the sites and the acceptance decision of `fast.hpp`, §`attempt`.
Like-species proposals, including a nonlocal self-draw, cannot change the cache or energy. -/
def Draw.run {X : Type*} (p : Draw L) (k : Bool → Site L → Site L → (ℤ → Bool) → X) : X :=
  match p with
  | .near a d f => k true a (signedStep a d) f
  | .far a b f => k false a b f

/-- Full-energy reference update for one raw attempt of the Metropolis sampler for Eq. (1). -/
def referenceAttempt (σ : Site L → Fin 3) (p : Draw L) : Site L → Fin 3 := p.run fun _ a b f ↦
  let τ := σ ∘ Equiv.swap a b
  if σ a ≠ σ b ∧ f (energy τ - energy σ) = true then τ else σ

/-- The stateful `fast.hpp`, §`attempt`: a successful attempt updates the stored words and
increments energy by the fast delta; it does not rebuild or sum energies. -/
def packedAttempt (K : Bool) (s : (Site L → PackedWord) × ℤ) (p : Draw L) :
    (Site L → PackedWord) × ℤ := p.run fun flag a b f ↦
  let δ := wordDelta K s.1 flag a b
  if wordSpecies (s.1 a) ≠ wordSpecies (s.1 b) ∧ f δ = true then
    (commitInPlace K s.1 a b, s.2 + δ) else s

/-- The table and running energy obtained by reconstructing Eq. (1) at a checkpoint. -/
def checkpoint (K : Bool) (σ : Site L → Fin 3) := (rebuildWord K σ, energy σ)

/-- One step reads the same acceptance argument and commutes with reconstruction. -/
lemma packedAttempt_checkpoint (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3) (p : Draw L) :
    packedAttempt K (checkpoint K σ) p = checkpoint K (referenceAttempt σ p) := by
  have one (flag : Bool) (a b : Site L) (f : ℤ → Bool) (hl : flag = true → b ∈ neighbors a) :
      (if wordSpecies (rebuildWord K σ a) ≠ wordSpecies (rebuildWord K σ b) ∧
          f (wordDelta K (rebuildWord K σ) flag a b) = true then
        (commitInPlace K (rebuildWord K σ) a b, energy σ + wordDelta K (rebuildWord K σ) flag a b)
       else checkpoint K σ) = checkpoint K (if σ a ≠ σ b ∧
          f (energy (σ ∘ Equiv.swap a b) - energy σ) = true then σ ∘ Equiv.swap a b else σ) := by
    rw [wordDelta_rebuild hL K σ flag a b hl]
    simp only [wordSpecies_rebuildWord]
    split_ifs with h
    · rw [commitInPlace_rebuild K σ (fun e ↦ h.1 (congrArg σ e))]
      simp [checkpoint]
    · rfl
  cases p with
  | near a d f => exact one true a _ f fun _ ↦ Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  | far a b f => exact one false a b f (by simp)

/-- Every finite prefix of CPU proposals has the correct words and running energy, for either
layout (`fast.hpp`, §§`commit`, `attempt`). No claim about the floating-point test is needed. -/
lemma replay_rebuild (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3) (ps : List (Draw L)) :
    ps.foldl (packedAttempt K) (checkpoint K σ) = checkpoint K (ps.foldl referenceAttempt σ) :=
  List.foldl_hom (checkpoint K) (packedAttempt_checkpoint hL K)

/-- Start directly from the constructor's species and neighbor bits. The initial energy uses
the sum of per-site masked energies, as in `common/lattice.hpp`, §§`packedEnergy`, `energy`. -/
lemma replay_init (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3)
    (mask : Site L → Fin 3 × Bool → Bool) (hm : CorrectMask σ mask) (ps : List (Draw L)) :
    ps.foldl (packedAttempt K) (initWord K σ mask, ∑ x, ownEnergy (σ x) (maskCount (mask x))) =
      checkpoint K (ps.foldl referenceAttempt σ) := by
  have hw : initWord K σ mask = rebuildWord K σ :=
    funext fun x ↦ initWord_eq_rebuildWord K σ x mask hm
  simpa only [hw, maskCount_eq_coordination hm, checkpoint, energy, siteEnergy]
    using replay_rebuild hL K σ ps

/-- Start `Fast` with the literal popcounts used by its constructor and total-energy scan
(`fast.hpp:107–119`, `common/lattice.hpp:packedEnergy`). No ideal random draws are assumed. -/
lemma replay_bytes (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3)
    (bytes : Site L → BitVec 8) (valid : ∀ x, (bytes x).toNat % 4 < 3)
    (types : ∀ x, inputSpecies (bytes x) (valid x) = σ x)
    (bits : CorrectMask σ (fun x ↦ inputMask (bytes x))) (ps : List (Draw L)) :
    ps.foldl (packedAttempt K) (initByteWord K bytes valid,
      ∑ x, ownEnergy (inputSpecies (bytes x) (valid x)) ((bytes x >>> 2).cpop.toNat : ℤ)) =
      checkpoint K (ps.foldl referenceAttempt σ) := by
  have hw := funext fun x ↦ initByteWord_eq_rebuildWord K σ x bytes valid types bits
  simpa only [hw, types, ← maskCount_inputMask, maskCount_eq_coordination bits,
    checkpoint, energy, siteEnergy] using replay_rebuild hL K σ ps

/-- End-to-end replay, starting before `common/lattice.hpp:125–129` fills the mask bits. Initial
high bits need not be correct: every site is visited before `Fast` reads them (NH, Eq. (1)). -/
lemma replay_seed (hL : 4 ≤ L) (K : Bool) (σ : Site L → Fin 3)
    (bytes : Site L → BitVec 8) (order : List (Site L))
    (types : ∀ x, (bytes x).toNat % 4 = (σ x).val) (covers : ∀ x, x ∈ order)
    (ps : List (Draw L)) :
    let b := seedBytePass bytes order
    let valid := fun x ↦ (seedBytePass_correct bytes order σ types covers).1 x ▸ (σ x).isLt
    ps.foldl (packedAttempt K) (initByteWord K b valid,
      ∑ x, ownEnergy (inputSpecies (b x) (valid x)) ((b x >>> 2).cpop.toNat : ℤ)) =
      checkpoint K (ps.foldl referenceAttempt σ) := by
  obtain ⟨ht, hm⟩ := seedBytePass_correct bytes order σ types covers
  exact replay_bytes hL K σ _ _ (fun x ↦ Fin.ext (ht x)) hm ps

/-- On the packaged sides (`driver.py`, §argument validation, `L ≤ 21`), the exact running
energy fits comfortably in the CPU's signed 32-bit accumulator. Each term of Eq. (1) is at
most 25 and there are at most `21³` sites. -/
lemma energy_driver_bounds (hL : L ≤ 21) (σ : Site L → Fin 3) :
    0 ≤ energy σ ∧ energy σ ≤ 231525 := by
  have term (t : Fin 3) (m : ℤ) (hm : 0 ≤ m ∧ m ≤ 6) :
      0 ≤ ownEnergy t m ∧ ownEnergy t m ≤ 25 := by
    obtain ⟨hl, hu⟩ := hm
    interval_cases m <;> fin_cases t <;> decide
  have hb (x : Site L) := term (σ x) _ (coordination_bounds σ x)
  refine ⟨Finset.sum_nonneg fun x _ ↦ (hb x).1, ?_⟩
  have h := Finset.sum_le_card_nsmul Finset.univ (siteEnergy σ) 25 fun x _ ↦ (hb x).2
  have hv : Fintype.card (Site L) = L ^ 3 := by simp [Site]
  have hn : L ^ 3 ≤ 9261 := Nat.pow_le_pow_left hL 3
  simp only [Finset.card_univ, hv, nsmul_eq_mul] at h
  exact h.trans (by omega)

end Physlib.CondensedMatter.NishikawaHukushima
