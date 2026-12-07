/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.FixedInventory
public import Physlib.CondensedMatter.LatticeModels.NishikawaHukushima
public import Physlib.StatisticalMechanics.MarkovChain.UniformProposal

/-!
# Fixed-composition swap dynamics of the Nishikawa–Hukushima glass

Both local and nonlocal raw attempts preserve the canonical ensemble under exact Metropolis.

## i. Overview

The proposal indices are a site and a signed direction, or two ordered sites. Neither law is
conditioned on finding unlike species. Equal types and repeated sites thus consume an attempt
without changing the configuration. This is the raw clock of `common/sweeps_cpu.hpp:42–61,145–166`,
not a claim about the seeded draws or the rounded acceptance threshold of that implementation.

## ii. Key results

- `local_invariant` and `nonlocal_invariant` apply to one attempt on a nonempty inventory fiber.
- `both_sweeps_invariant` applies to a nonlocal sweep followed by a local sweep.

## iii. Table of contents

- A. Raw transpositions
- B. Exact thermal updates

## iv. References

- Nishikawa and Hukushima, composition and dynamics following Eq. (1):
  [ref: nishikawa_lattice_2020].
- Nishikawa and Berthier, physical and equilibration dynamics preceding Eq. (2):
  [ref: nishikawa_collective_2024].
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima

open PeriodicCubic ProbabilityTheory MeasureTheory
open scoped ProbabilityTheory

variable {L : ℕ} [NeZero L] {n : Fin 3 → ℕ}

/-! ## A. Raw transpositions -/

/-- The state space at the fixed species densities of Nishikawa and Hukushima, below Eq. (1). -/
abbrev State (L : ℕ) [NeZero L] (n : Fin 3 → ℕ) := FixedInventory.State (Site L) n

/-- Raw nonlocal proposal (two independent site indices), `common/sweeps_cpu.hpp:54–60`. -/
def nonlocalMove (p : Site L × Site L) : State L n → State L n := FixedInventory.swap p.1 p.2

/-- Raw local proposal (site and signed direction), `common/sweeps_cpu.hpp:48–53`. -/
def localMove (p : Site L × (Fin 3 × Bool)) : State L n → State L n :=
  FixedInventory.swap p.1 (signedStep p.1 p.2)

lemma nonlocalMove_involutive (p : Site L × Site L) :
    Function.Involutive (nonlocalMove (n := n) p) :=
  FixedInventory.swap_swap _ _

lemma localMove_involutive (p : Site L × (Fin 3 × Bool)) :
    Function.Involutive (localMove (n := n) p) := FixedInventory.swap_swap _ _

/-- Unlike-conditioned clocks discard this index; the raw-attempt clock holds instead. -/
lemma swap_eq_of_species_eq (σ : State L n) {a b : Site L} (h : σ.val a = σ.val b) :
    FixedInventory.swap a b σ = σ :=
  Subtype.ext (funext (Equiv.apply_swap_eq_self h))

/-- The local denominator is six times the volume, including equal-species holding indices. -/
lemma local_proposal_mass (σ τ : State L n) : UniformProposal.kernel localMove σ {τ} =
    ((Finset.univ.filter fun p => localMove p σ = τ).card : ENNReal) / (L ^ 3 * 6) := by
  rw [UniformProposal.kernel_singleton]
  simp [Site]

/-- Two independent site indices give the square of the volume, not the unlike-pair count. -/
lemma nonlocal_proposal_mass (σ τ : State L n) : UniformProposal.kernel nonlocalMove σ {τ} =
    ((Finset.univ.filter fun p => nonlocalMove p σ = τ).card : ENNReal) / (L ^ 3) ^ 2 := by
  rw [UniformProposal.kernel_singleton]
  simp [Site, sq]

/-! ## B. Exact thermal updates -/

variable (L n) [Nonempty (State L n)]

/-- Counting ensemble for Eq. (1) at fixed composition, in units of `A`. -/
noncomputable abbrev ensemble : CanonicalEnsemble (State L n) :=
  CanonicalEnsemble.ofFiniteEnergy (fun σ : State L n => (energy σ.val : ℝ))

variable (kB : BoltzmannConstant) (T : Temperature)

/-- One local raw attempt with exact Metropolis acceptance for Eq. (1). -/
noncomputable abbrev localAttempt := UniformProposal.canonical (ensemble L n) kB T localMove

/-- One nonlocal raw attempt with exact Metropolis acceptance for Eq. (1). -/
noncomputable abbrev nonlocalAttempt := UniformProposal.canonical (ensemble L n) kB T nonlocalMove

/-- The exact thermal acceptance can use just the affected sites of Eq. (1). -/
lemma swap_acceptance (σ : State L n) (a b : Site L) :
    Metropolis.acceptance ((ensemble L n).μProd kB T) σ (FixedInventory.swap a b σ) =
      min 1 (ENNReal.ofReal (Real.exp (- T.β kB * (affectedDelta σ.val a b : ℝ)))) := by
  rw [UniformProposal.acceptance_eq]
  change min 1 (ENNReal.ofReal (Real.exp (- T.β kB *
    ((energy (σ.val ∘ Equiv.swap a b) : ℝ) - energy σ.val)))) = _
  rw [← Int.cast_sub, energy_swap_sub]

lemma local_invariant : (localAttempt L n kB T).Invariant ((ensemble L n).μProd kB T) :=
  UniformProposal.invariant_canonical _ _ _ _ localMove_involutive

lemma nonlocal_invariant : (nonlocalAttempt L n kB T).Invariant ((ensemble L n).μProd kB T) :=
  UniformProposal.invariant_canonical _ _ _ _ nonlocalMove_involutive

private lemma invariant_pow {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {μ : Measure S}
    (h : κ.Invariant μ) (k : ℕ) : (κ ^ k).Invariant μ := by
  induction k with
  | zero => rw [pow_zero]; change Kernel.id ∘ₘ μ = μ; simp
  | succ k ih => rw [pow_succ]; exact ih.comp h

/-- One local sweep counts one raw attempt per site on average; sites are drawn with replacement. -/
lemma local_sweep_invariant :
    (localAttempt L n kB T ^ (L ^ 3)).Invariant ((ensemble L n).μProd kB T) :=
  invariant_pow (local_invariant L n kB T) _

/-- One nonlocal sweep consists of `L³` raw ordered-pair attempts. -/
lemma nonlocal_sweep_invariant :
    (nonlocalAttempt L n kB T ^ (L ^ 3)).Invariant ((ensemble L n).μProd kB T) :=
  invariant_pow (nonlocal_invariant L n kB T) _

/-- In `both` mode the designated raw clock takes `L³` attempts of each kind, not `L³`
successful swaps (`common/sweeps_cpu.hpp:145–166`). -/
lemma both_sweeps_invariant :
    ((localAttempt L n kB T ^ (L ^ 3)) ∘ₖ (nonlocalAttempt L n kB T ^ (L ^ 3))).Invariant
      ((ensemble L n).μProd kB T) :=
  (local_sweep_invariant L n kB T).comp (nonlocal_sweep_invariant L n kB T)

end Physlib.CondensedMatter.NishikawaHukushima
