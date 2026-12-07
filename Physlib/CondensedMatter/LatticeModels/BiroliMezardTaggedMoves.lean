/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.BiroliMezardMoves
public import Physlib.CondensedMatter.LatticeModels.BiroliMezardTags

/-!
# Tagged eligible attempts in the t154 mixture

The two eligible-attempt clocks act on individual particle identifiers as well as species.

## i. Overview

On an accepted swap every tag follows its particle. Rejections preserve the whole tagged
state. Crucially, a nonlocal candidate exchanges *unlike species*, not merely distinct tags;
thus no accepted move exchanges two tags while leaving the species packing unchanged. The local
clock redraws an empty source and counts occupied destinations as holds. These are ideal draws
for the alternate sampler, not a law for a seeded tape or a proof of mixing.

## ii. Key results

- `tagSite_taggedStep` locates each particle after an accepted transposition.
- `map_taggedKernel` shows that forgetting tags commutes with either counted attempt.
- `taggedKernel_invariant` preserves the uniform law on legal tagged packings.

## iii. Table of contents

- A. Transport on accepted swaps
- B. Eligible kernels and their projection

## iv. References

- Darst–Reichman–Biroli, §II: canonical local translations. [ref: darst_lattice_2010]
- Alternate `lattice-exploration` revision `2a0caa9`, `native/common/bm.hpp`, lines 43–80
  (eligibility, legality, tag transpositions); `native/cpu/bm.cpp`, lines 38–76 (counted attempts).
-/

@[expose] public section

namespace Physlib.CondensedMatter.BiroliMezard

open PeriodicCubic MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {L : ℕ} [NeZero L] {n : Fin 4 → ℕ}

/-! ## A. Transport on accepted swaps -/

/-- Site of tag `k` in the block of species `a.succ` (`bm.hpp`, §`unpack`). -/
def tagSite (σ : TaggedState L n) (a : Fin 3) (k : Fin (n a.succ)) : Site L :=
  ((σ.2 a).symm k).val

private lemma eq_of_tagSite {σ τ : TaggedState L n} (hs : σ.1 = τ.1)
    (ht : ∀ a k, tagSite σ a k = tagSite τ a k) : σ = τ := by
  obtain ⟨σ, ℓ⟩ := σ
  obtain ⟨τ, ℓ'⟩ := τ
  dsimp only at hs
  subst τ
  congr 1
  funext a
  change ((ℓ a).symm).symm = ((ℓ' a).symm).symm
  apply congrArg Equiv.symm
  apply Equiv.ext fun k ↦ Subtype.ext ?_
  exact ht a k

/-- Attach the transported identifiers to the accepted post-swap species state
(`bm.hpp`, §`apply`, lines 72–74). -/
def withSwap (σ : TaggedState L n) (a b : Site L) (τ : State L n)
    (h : τ.val = FixedInventory.swap a b σ.1.val) : TaggedState L n :=
  ⟨τ, h.symm ▸ ParticleLabels.transport a b σ.1.val σ.2⟩

private lemma tagSite_withSwap (σ : TaggedState L n) (a b : Site L) (τ : State L n)
    (h : τ.val = FixedInventory.swap a b σ.1.val) (c : Fin 3) (k : Fin (n c.succ)) :
    tagSite (withSwap σ a b τ h) c k = Equiv.swap a b (tagSite σ c k) := by
  obtain ⟨τ, ht⟩ := τ
  dsimp only at h
  subst τ
  rfl

/-- Checking just the source species suffices to tell a hold from a transposition
of unlike species (`bm.hpp`, §§`eligible`, `apply`). -/
lemma source_unchanged_iff (m : Mode) (σ : State L n) (i : m.Index L) :
    (step m σ i).val.val (endpoints m i).1 = σ.val.val (endpoints m i).1 ↔ step m σ i = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hn
  have hv := step_val_of_ne m σ i hn
  rw [hv] at h
  simp only [FixedInventory.swap, Function.comp_apply, Equiv.swap_apply_left] at h
  apply hn
  apply Subtype.ext
  rw [hv]
  exact Subtype.ext (funext (Equiv.apply_swap_eq_self h.symm))

/-- A counted species change transports tags; on a hold no tags move (`bm.hpp`, §§`eligible`,
`allowed`, `apply`). Candidates have unlike species or an occupied local source. -/
def taggedStep (m : Mode) (σ : TaggedState L n) (i : m.Index L) : TaggedState L n :=
  let τ := step m σ.1 i
  let p := endpoints m i
  if h : τ.val.val p.1 = σ.1.val.val p.1 then σ else
    withSwap σ p.1 p.2 τ (step_val_of_ne m σ.1 i (mt (source_unchanged_iff m σ.1 i).mpr h))

lemma taggedStep_of_hold (m : Mode) (σ : TaggedState L n) (i : m.Index L)
    (h : step m σ.1 i = σ.1) : taggedStep m σ i = σ := by simp [taggedStep, h]

@[simp] lemma taggedStep_fst (m : Mode) (σ : TaggedState L n) (i : m.Index L) :
    (taggedStep m σ i).1 = step m σ.1 i := by
  dsimp only [taggedStep]
  split
  · rename_i h
    exact ((source_unchanged_iff m σ.1 i).mp h).symm
  · rfl

/-- In a non-holding move every tag undergoes the same site transposition (`bm.hpp`, §`apply`). -/
lemma tagSite_taggedStep (m : Mode) (σ : TaggedState L n) (i : m.Index L)
    (h : step m σ.1 i ≠ σ.1) (a : Fin 3) (k : Fin (n a.succ)) :
    tagSite (taggedStep m σ i) a k =
      Equiv.swap (endpoints m i).1 (endpoints m i).2 (tagSite σ a k) := by
  simp [taggedStep, (source_unchanged_iff m σ.1 i).not.mpr h, tagSite_withSwap]

/-! ## B. Eligible kernels and their projection -/

/-- A uniform eligible attempt of `native/cpu/bm.cpp`, §`advance`, with the original
species-based redraw filter, never a filter on the inequality of the particle identifiers. -/
noncomputable def taggedKernel (m : Mode) : Kernel (TaggedState L n) (TaggedState L n) :=
  ConditionalProposal.kernel (fun σ ↦ candidates m σ.1) (taggedStep m)

private lemma taggedPool_nonempty (m : Mode) [NeZero (choices L n m)] (σ : TaggedState L n) :
    (candidates m σ.1).Nonempty := Finset.card_pos.mp (by rw [candidates_card]; exact NeZero.pos _)

instance (m : Mode) [NeZero (choices L n m)] : IsMarkovKernel (taggedKernel (L := L) (n := n) m) :=
  ConditionalProposal.isMarkovKernel _ _ (taggedPool_nonempty m)

/-- The species trajectory has the same one-step law for every labeling of the initial packing. -/
lemma map_taggedKernel (m : Mode) (σ : TaggedState L n) :
    (taggedKernel m σ).map (fun τ : TaggedState L n ↦ τ.1) = kernel m σ.1 := by
  have hf : Measurable (fun τ : TaggedState L n ↦ τ.1) := measurable_of_countable _
  simp [taggedKernel, kernel, ConditionalProposal.kernel, Measure.map_smul _ hf.aemeasurable,
    Measure.map_finset_sum hf.aemeasurable, Measure.map_dirac' hf]

omit [NeZero L] in
private lemma reverse_swap (m : Mode) (i : m.Index L) :
    Equiv.swap (endpoints m (reverse m i)).1 (endpoints m (reverse m i)).2 =
      Equiv.swap (endpoints m i).1 (endpoints m i).2 := by
  cases m with
  | nonlocal => rfl
  | hop =>
    obtain ⟨x, d, s⟩ := i
    have h : signedStep (signedStep x (d, s)) (d, !s) = x :=
      congrArg Prod.fst (reverse_reverse (L := L) .hop (x, d, s))
    simp only [endpoints, reverse, h, Equiv.swap_comm (signedStep x (d, s)) x]

private lemma tagged_reverse_event (m : Mode) {σ τ : TaggedState L n} (hne : σ ≠ τ)
    (i : m.Index L) (hi : i ∈ candidates m σ.1) (hs : taggedStep m σ i = τ) :
    reverse m i ∈ candidates m τ.1 ∧ taggedStep m τ (reverse m i) = σ := by
  have hf : step m σ.1 i = τ.1 := (taggedStep_fst m σ i).symm.trans (congrArg Sigma.fst hs)
  have hn : σ.1 ≠ τ.1 := fun h ↦ hne ((taggedStep_of_hold m σ i (hf.trans h.symm)).symm.trans hs)
  obtain ⟨hr, hb⟩ := reverse_event m hn i hi hf
  refine ⟨hr, eq_of_tagSite (by simpa using hb) fun a k ↦ ?_⟩
  rw [tagSite_taggedStep m τ _ (by simpa [hb] using hn), reverse_swap, ← hs,
    tagSite_taggedStep m σ i (by simpa [hf] using hn.symm), Equiv.swap_apply_self]

/-- The ideal counted tagged update of either mode leaves the legal zero-energy ensemble
invariant. This does not require communicating between all tag arrangements. -/
lemma taggedKernel_invariant (m : Mode) [NeZero (choices L n m)]
    (kB : BoltzmannConstant) (T : Temperature) :
    (taggedKernel m).Invariant ((taggedEnsemble L n).μProd kB T) := by
  refine ConditionalProposal.invariant _ _ _ ?_ (taggedPool_nonempty m)
    (fun x y ↦ (candidates_card m x.1).trans (candidates_card m y.1).symm)
    (reverse m) (reverse_reverse m) (tagged_reverse_event m)
  intro x y
  rw [← ofReal_measureReal (μ := (taggedEnsemble L n).μProd kB T) (s := {x}),
    ← ofReal_measureReal (μ := (taggedEnsemble L n).μProd kB T) (s := {y}),
    tagged_μProd_singleton, tagged_μProd_singleton]

end Physlib.CondensedMatter.BiroliMezard
