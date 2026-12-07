/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Physlib.StatisticalMechanics.MarkovChain.Metropolis

/-!
# Replica exchange for a finite canonical ensemble

Exchanging two configurations at fixed temperature slots preserves their product canonical law.

## i. Overview

The two replicas have the same energy function, but each temperature slot retains its own
Boltzmann factor. In particular, taking the ensemble of an Edwards–Anderson system at fixed
bond field `J` exchanges only the spins, not the disorder. We use ideal real probabilities:
neither a rounded machine cutoff nor a seeded trajectory is modeled.

## ii. Key results

- `acceptance_swap` identifies the temperature-exchange test from the two canonical masses.
- `invariant` shows that the resulting exchange kernel preserves the product law.
- `acceptance_ladder` and `invariant_ladder` embed the same exchange at any two ladder slots.

## iii. Table of contents

- A. The two-slot exchange
- B. Embedding the exchange in a temperature ladder

## iv. References

- K. Hukushima and K. Nemoto, [Exchange Monte Carlo Method and Application to Spin Glass
  Simulations](https://doi.org/10.1143/JPSJ.65.1604), §II, Eqs. (2.1)–(2.7).
  [ref: hukushima_exchange_1996]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CanonicalEnsemble.ReplicaExchange

/-! ## A. The two-slot exchange -/

variable {S : Type} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (𝓒 : CanonicalEnsemble S) [IsFinite 𝓒] (kB : BoltzmannConstant) (Tc Th : Temperature)

/-- The equilibrium law on two temperature slots (Hukushima–Nemoto, Eq. (2.2)). -/
noncomputable abbrev target : Measure (S × S) := (𝓒.μProd kB Tc).prod (𝓒.μProd kB Th)

/-- Exactly corrected deterministic transposition (Hukushima–Nemoto, Eqs. (2.4)–(2.7)). -/
noncomputable abbrev kernel : Kernel (S × S) (S × S) :=
  Metropolis.kernel (target 𝓒 kB Tc Th) (Kernel.swap S S)

private lemma mass (x y : S) : target 𝓒 kB Tc Th {(x, y)} =
    ENNReal.ofReal (𝓒.probability kB Tc x * 𝓒.probability kB Th y) := by
  rw [target, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.ofReal_mul (𝓒.probability_pos kB Tc x).le]
  rw [← μProd_of_fintype, ← μProd_of_fintype, ofReal_measureReal, ofReal_measureReal]

/-- The partition functions cancel from the ratio of swapped to original masses
(Hukushima–Nemoto, Eqs. (2.5)–(2.6)), for any temperatures and states. -/
lemma swap_ratio (x y : S) : target 𝓒 kB Tc Th {(y, x)} / target 𝓒 kB Tc Th {(x, y)} =
    ENNReal.ofReal (Real.exp (((Tc.β kB : ℝ) - Th.β kB) * (𝓒.energy x - 𝓒.energy y))) := by
  rw [mass, mass, ← ENNReal.ofReal_div_of_pos
    (mul_pos (𝓒.probability_pos kB Tc x) (𝓒.probability_pos kB Th y))]
  congr 1
  rw [div_eq_iff (mul_pos (𝓒.probability_pos kB Tc x) (𝓒.probability_pos kB Th y)).ne']
  simp only [probability, div_mul_div_comm]
  rw [← mul_div_assoc]
  simp only [← Real.exp_add]
  congr 2
  ring

/-- The ideal acceptance is the minimum of one and the exponential exchange ratio
(Hukushima–Nemoto, Eq. (2.7)). -/
lemma acceptance_swap (x y : S) : Metropolis.acceptance (target 𝓒 kB Tc Th) (x, y) (y, x) =
    min 1 (ENNReal.ofReal (Real.exp (((Tc.β kB : ℝ) - Th.β kB) * (𝓒.energy x - 𝓒.energy y)))) := by
  rw [Metropolis.acceptance, swap_ratio]

/-- One ideal temperature exchange preserves the actual product canonical measure
(Hukushima–Nemoto, Eq. (2.4)). -/
lemma invariant : (kernel 𝓒 kB Tc Th).Invariant (target 𝓒 kB Tc Th) := by
  apply Metropolis.invariant
  · rintro ⟨x, y⟩
    rw [mass, ENNReal.ofReal_pos]
    exact mul_pos (𝓒.probability_pos kB Tc x) (𝓒.probability_pos kB Th y)
  · intro x y
    classical
    have h : x.swap = y ↔ y.swap = x := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [← h]⟩
    simp [Kernel.swap_apply, Set.indicator, h]

/-! ## B. Embedding the exchange in a temperature ladder -/

variable {K : ℕ} (T : Fin K → Temperature)

/-- Product of the canonical laws at all temperature slots (Hukushima–Nemoto, Eq. (2.2)). -/
noncomputable abbrev ladderTarget : Measure (Fin K → S) := Measure.pi fun r ↦ 𝓒.μProd kB (T r)

/-- Exchange the two selected slots, leaving the others unchanged (Hukushima–Nemoto, §II,
step 2). For an adjacent exchange choose `i = r.castSucc` and `j = r.succ`. -/
noncomputable abbrev ladderKernel (i j : Fin K) : Kernel (Fin K → S) (Fin K → S) :=
  Metropolis.kernel (ladderTarget 𝓒 kB T)
    (Kernel.deterministic (fun x ↦ x ∘ Equiv.swap i j) (measurable_of_countable _))

private lemma slot_pos (t : Temperature) (x : S) : 0 < 𝓒.μProd kB t {x} := by
  rw [← ofReal_measureReal (μ := 𝓒.μProd kB t), μProd_of_fintype, ENNReal.ofReal_pos]
  exact 𝓒.probability_pos kB t x

omit [Nonempty S] [MeasurableSingletonClass S] [𝓒.IsFinite] in
private lemma ladder_mass_pair {i j : Fin K} (h : i ≠ j) (x : Fin K → S) :
    ladderTarget 𝓒 kB T {x} =
      (∏ r ∈ (Finset.univ.erase j).erase i, 𝓒.μProd kB (T r) {x r}) *
      target 𝓒 kB (T i) (T j) {(x i, x j)} := by
  rw [ladderTarget, Measure.pi_singleton, target, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩), mul_assoc]

/-- Only the two exchanged slots enter the acceptance test, even when the ladder contains other
replicas (Hukushima–Nemoto, Eqs. (2.4)–(2.7)). -/
lemma acceptance_ladder {i j : Fin K} (h : i ≠ j) (x : Fin K → S) :
    Metropolis.acceptance (ladderTarget 𝓒 kB T) x (x ∘ Equiv.swap i j) =
      min 1 (ENNReal.ofReal (Real.exp ((((T i).β kB : ℝ) - (T j).β kB) *
        (𝓒.energy (x i) - 𝓒.energy (x j))))) := by
  let rest := (Finset.univ.erase j).erase i
  have hr (r) (hr : r ∈ rest) : Equiv.swap i j r = r :=
    Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hr)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))
  have keep : ∏ r ∈ rest, 𝓒.μProd kB (T r) {x (Equiv.swap i j r)} =
      ∏ r ∈ rest, 𝓒.μProd kB (T r) {x r} :=
    Finset.prod_congr rfl fun r hmem ↦ by rw [hr r hmem]
  have nz : ∏ r ∈ rest, 𝓒.μProd kB (T r) {x r} ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ (slot_pos 𝓒 kB _ _).ne'
  rw [Metropolis.acceptance, ladder_mass_pair 𝓒 kB T h, ladder_mass_pair 𝓒 kB T h x]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [keep, ENNReal.mul_div_mul_left _ _ nz (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _),
    swap_ratio]

/-- One ideal exchange at any selected pair preserves the full product ladder law
(Hukushima–Nemoto, Eqs. (2.2) and (2.4)). -/
lemma invariant_ladder (i j : Fin K) :
    (ladderKernel 𝓒 kB T i j).Invariant (ladderTarget 𝓒 kB T) := by
  apply Metropolis.invariant
  · intro x
    rw [ladderTarget, Measure.pi_singleton]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ (slot_pos 𝓒 kB _ _).ne')
  · intro x y
    classical
    have inv (z : Fin K → S) : (z ∘ Equiv.swap i j) ∘ Equiv.swap i j = z := by
      funext r
      simp
    have h : x ∘ Equiv.swap i j = y ↔ y ∘ Equiv.swap i j = x :=
      ⟨fun h ↦ by rw [← h, inv], fun h ↦ by rw [← h, inv]⟩
    simp [Kernel.deterministic_apply, Set.indicator, h]

end CanonicalEnsemble.ReplicaExchange
