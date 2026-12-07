/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezard
public import Physlib.CondensedMatter.LatticeModels.PeriodicCubicShell
public import Physlib.StatisticalMechanics.MarkovChain.ConditionalProposal

/-!
# Eligible attempts for three-species hard packing

Two ideal redraw clocks preserve the uniform law on legal species configurations.

## i. Overview

The alternate sampler redraws an entire equal-species pair in the nonlocal mode, but redraws
only for an empty source in the local mode. Once counted, an illegal swap or a local move into
an occupied destination is a hold. Conditioning on legality instead would change the clock.
This describes species states, not the law of a seeded generator or tagged trajectories.

## ii. Key results

- `candidates_card` gives the two inventory-dependent denominators.
- `kernel_singleton` includes counted rejections in the diagonal mass.
- `invariant` proves stationarity for either eligible clock, without assuming ergodicity.

## iii. Table of contents

- A. Eligibility and rejection
- B. Reverse attempts and uniform invariance

## iv. References

- Alternate source `lattice-exploration` at `2a0caa9`, `native/common/bm.hpp`, lines 26–80;
  `native/cpu/bm.cpp`, lines 38–76 (one sweep counts as many eligible attempts as particles).
- Darst–Reichman–Biroli, §II: canonical local translations, not the nonlocal preparation clock.
  [ref: darst_lattice_2010]
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open PeriodicCubic MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## A. Eligibility and rejection -/

/-- The unlike-pair and occupied-source modes of the alternate `bm.hpp`, lines 28–48. -/
inductive Mode | nonlocal | hop
  deriving DecidableEq

/-- Raw choices in `bm.hpp`, lines 28–33: an ordered site pair or a site and signed direction. -/
abbrev Mode.Index (L : ℕ) : Mode → Type
  | .nonlocal => Site L × Site L
  | .hop => Site L × (Fin 3 × Bool)

/-- Candidate endpoints in the alternate `bm.hpp`, lines 28–33. -/
def endpoints {L : ℕ} (m : Mode) : m.Index L → Site L × Site L :=
  match m with
  | .nonlocal => id
  | .hop => fun (a, d) => (a, signedStep a d)

/-- Number of equally likely eligible choices in `bm.hpp`, line 48; vacancies count as a
species in the unlike-pair clock. -/
def choices (L : ℕ) (n : Fin 4 → ℕ) : Mode → ℕ
  | .nonlocal => (L ^ 3) ^ 2 - ∑ a, n a ^ 2
  | .hop => (L ^ 3 - n 0) * 6

/-- Both redraw clocks have a positive denominator for the source's supported t154 inventories. -/
lemma choices_pos_t154 (L q : ℕ) (hq : 0 < q) (hV : 10 * q ≤ L ^ 3) (m : Mode) :
    0 < choices L (t154Inventory L q) m := by
  cases m with
  | hop => simp [choices, t154Inventory, Nat.sub_sub_self hV, hq]
  | nonlocal =>
    apply Nat.sub_pos_of_lt
    simp only [Fin.sum_univ_succ, t154Inventory, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc
      _ < (L ^ 3 - 10 * q + 10 * q) ^ 2 := by
        nlinarith [Nat.zero_le ((L ^ 3 - 10 * q) * q), Nat.mul_pos hq hq]
      _ = _ := by rw [Nat.sub_add_cancel hV]

variable {L : ℕ} [NeZero L] {n : Fin 4 → ℕ}

/-- The redraw filter of `bm.hpp`, line 48. Failed packing tests do not enter this filter. -/
def candidates (m : Mode) (σ : State L n) : Finset (m.Index L) :=
  match m with
  | .nonlocal => Finset.univ.filter (fun p => σ.val.val p.1 ≠ σ.val.val p.2)
  | .hop => (Finset.univ.filter (fun x => σ.val.val x ≠ 0)) ×ˢ Finset.univ

lemma candidates_card (m : Mode) (σ : State L n) : (candidates m σ).card = choices L n m := by
  have vol : Fintype.card (Site L) = L ^ 3 := by simp [Site, ZMod.card]
  cases m with
  | nonlocal => simpa [candidates, choices, Fintype.card_subtype, vol] using
      FixedInventory.card_unlike σ.val
  | hop =>
    have h := FixedInventory.card_ne σ.val 0
    simp only [Fintype.card_subtype, vol] at h
    simp [candidates, choices, h, Fintype.card_prod]

/-- The counted result in `bm.hpp`, lines 53–80, using full post-swap legality rather than
cached neighbor counts. An occupied local destination is a rejection, not a redraw. -/
def step (m : Mode) (σ : State L n) : m.Index L → State L n :=
  match m with
  | .nonlocal => fun (a, b) => legalSwap a b σ
  | .hop => fun (a, d) =>
    if σ.val.val (signedStep a d) = 0 then legalSwap a (signedStep a d) σ else σ

/-- One ideal eligible attempt of `native/cpu/bm.cpp`, lines 45–56. The Markov law requires
a positive `choices` count; an empty eligible pool cannot yield a counted attempt. -/
noncomputable def kernel (m : Mode) : Kernel (State L n) (State L n) :=
  ConditionalProposal.kernel (candidates m) (step m)

private lemma candidates_nonempty (m : Mode) [NeZero (choices L n m)] (σ : State L n) :
    (candidates m σ).Nonempty := Finset.card_pos.mp (by rw [candidates_card]; exact NeZero.pos _)

instance (m : Mode) [NeZero (choices L n m)] : IsMarkovKernel (kernel (L := L) (n := n) m) :=
  ConditionalProposal.isMarkovKernel _ _ (candidates_nonempty m)

/-- Each eligible label contributes one equal share to its output, even if the output is a hold. -/
lemma kernel_singleton (m : Mode) (σ τ : State L n) :
    kernel m σ {τ} = ((candidates m σ).filter (fun i => step m σ i = τ)).card /
      (choices L n m : ℝ≥0∞) := by
  rw [kernel, ConditionalProposal.kernel_singleton, candidates_card]

/-! ## B. Reverse attempts and uniform invariance -/

/-- Every change of packing is exactly the transposition of the two proposed endpoints. -/
lemma step_val_of_ne (m : Mode) (σ : State L n) (i : m.Index L) (h : step m σ i ≠ σ) :
    (step m σ i).val = FixedInventory.swap (endpoints m i).1 (endpoints m i).2 σ.val := by
  apply Eq.symm
  apply (legalSwap_eq_iff _ _ h.symm).mp
  cases m with
  | nonlocal => rfl
  | hop =>
    rcases i with ⟨a, d⟩
    by_cases hb : σ.val.val (signedStep a d) = 0
    · simp [endpoints, step, hb]
    · exact (h (by simp [step, hb])).elim

/-- Reverse choice of an accepted transition (`bm.hpp`, lines 68–79): the same ordered pair
or the opposite direction from the new occupied site. -/
def reverse (m : Mode) : m.Index L → m.Index L :=
  match m with
  | .nonlocal => id
  | .hop => fun (a, d, s) => (signedStep a (d, s), d, !s)

omit [NeZero L] in
lemma reverse_reverse (m : Mode) (i : m.Index L) : reverse m (reverse m i) = i := by
  cases m with
  | nonlocal => rfl
  | hop => rcases i with ⟨a, d, s⟩; simp [reverse, signedStep_reverse a (d, s)]

/-- Reversal pairs the counted choices for each off-diagonal transition. -/
lemma reverse_event (m : Mode) {σ τ : State L n} (hne : σ ≠ τ) (i : m.Index L)
    (hi : i ∈ candidates m σ) (hs : step m σ i = τ) :
    reverse m i ∈ candidates m τ ∧ step m τ (reverse m i) = σ := by
  cases m with
  | nonlocal =>
    rcases i with ⟨a, b⟩
    have he := (legalSwap_eq_iff a b hne).mp hs
    simp only [reverse, id_eq, candidates, Finset.mem_filter, Finset.mem_univ, true_and, step,
      legalSwap_eq_iff _ _ hne.symm, ← he, FixedInventory.swap_swap] at hi ⊢
    simpa [FixedInventory.swap] using hi.symm
  | hop =>
    rcases i with ⟨a, d, s⟩
    have ha : σ.val.val a ≠ 0 := by simpa [candidates] using hi
    by_cases hb : σ.val.val (signedStep a (d, s)) = 0
    · have he := (legalSwap_eq_iff a _ hne).mp (by simpa [step, hb] using hs)
      have hback : FixedInventory.swap (signedStep a (d, s)) a τ.val = σ.val := by
        calc
          _ = FixedInventory.swap a (signedStep a (d, s)) τ.val := by
            apply Subtype.ext
            simp only [FixedInventory.swap, Equiv.swap_comm (signedStep a (d, s)) a]
          _ = σ.val := by rw [← he, FixedInventory.swap_swap]
      simp [reverse, candidates, step, signedStep_reverse a (d, s), legalSwap_eq_iff _ _ hne.symm,
        hback,
        show τ.val.val a = 0 by rw [← he]; simpa [FixedInventory.swap] using hb,
        show τ.val.val (signedStep a (d, s)) ≠ 0 by rw [← he]; simpa [FixedInventory.swap] using ha]
    · exact (hne (by simpa [step, hb] using hs)).elim

/-- Either eligible clock preserves the legal counting ensemble. It is a uniform probability
law when at least one packing exists (Darst et al., §II). -/
lemma invariant (m : Mode) [NeZero (choices L n m)]
    (kB : BoltzmannConstant) (T : Temperature) :
    (kernel m).Invariant ((ensemble L n).μProd kB T) := by
  refine ConditionalProposal.invariant _ _ _ ?_ (candidates_nonempty m)
    (fun x y => (candidates_card m x).trans (candidates_card m y).symm)
    (reverse m) (reverse_reverse m) (reverse_event m)
  intro σ τ
  rw [← ofReal_measureReal (μ := (ensemble L n).μProd kB T) (s := {σ}),
    ← ofReal_measureReal (μ := (ensemble L n).μProd kB T) (s := {τ}),
    μProd_singleton, μProd_singleton]

end Physlib.CondensedMatter.BiroliMezard
