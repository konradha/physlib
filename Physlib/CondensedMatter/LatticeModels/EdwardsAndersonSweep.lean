/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.EdwardsAndersonFlip
public import Physlib.StatisticalMechanics.MarkovChain.UniformProposal

/-!
# Exact Edwards–Anderson spin updates

Independent simultaneous updates on one checkerboard color preserve the quenched canonical law.

## i. Overview

Janus §II A, Eq. (1) couples only nearest neighbors. On an even periodic box a flip does not
change any other same-color site's acceptance probability. The simultaneous kernel is defined
by a product of **output-spin measures**, all evaluated at the input state. Its equality with
a sequential composition therefore needs both locality and independence. None of the kernels
model rounded cutoffs, deterministic random tapes, or a product of shared-word disorder lanes.

## ii. Key results

- `fixedSite_invariant` and `randomSite_invariant` cover fixed and uniform site proposals.
- `sequence_eq_parallel` identifies the product update with any enumeration of one color.
- `checkerboardSweep_invariant` composes the two colors without asserting reversibility.

## iii. Table of contents

- A. Individual updates
- B. Checkerboard locality
- C. Independent parallel updates
- D. Ordered sweeps

## iv. References

- Janus Collaboration, §II A, Eq. (1): positive-bond Hamiltonian. [ref: baity_jesi_critical_2013]
- Metropolis et al., §II: accept or hold. [ref: metropolis_1953]
- `models/ea/ea_oracle.cpp:115–122`: random-site attempts with replacement;
  `ea_device_core.hpp:44–65` and `ea_device_kernels.hpp:92–101`: two-color schedule.
-/

@[expose] public section

namespace Physlib.CondensedMatter.EdwardsAnderson

open PeriodicCubic MeasureTheory ProbabilityTheory Temperature
open scoped ENNReal

variable {L : ℕ} [NeZero L] (J : Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. Individual updates -/

/-- The probability of accepting a flip at `i` (Metropolis et al., §II). -/
noncomputable def flipProbability (σ : Site L → Bool) (i : Site L) : ℝ≥0∞ :=
  Metropolis.acceptance ((ensemble J).μProd kB T) σ (flip i σ)

/-- One exact fixed-site Metropolis attempt for the Hamiltonian of Janus, §II A, Eq. (1). -/
noncomputable abbrev fixedSite (i : Site L) : Kernel (Site L → Bool) (Site L → Bool) :=
  UniformProposal.canonical (ensemble J) kB T (fun _ : Unit ↦ flip i)

lemma fixedSite_invariant (i : Site L) :
    (fixedSite J kB T i).Invariant ((ensemble J).μProd kB T) :=
  UniformProposal.invariant_canonical _ _ _ _ fun _ σ ↦ flip_flip i σ

/-- One uniform site proposal with replacement, with ideal acceptance (scalar oracle, §`sweep`). -/
noncomputable abbrev randomSite : Kernel (Site L → Bool) (Site L → Bool) :=
  UniformProposal.canonical (ensemble J) kB T (fun i : Site L ↦ flip i)

lemma randomSite_invariant : (randomSite J kB T).Invariant ((ensemble J).μProd kB T) :=
  UniformProposal.invariant_canonical _ _ _ _ fun i σ ↦ flip_flip i σ

/-- The two outcomes of one attempt, including the rejection mass (Metropolis et al., §II). -/
lemma fixedSite_apply (i : Site L) (σ : Site L → Bool) : fixedSite J kB T i σ =
    flipProbability J kB T σ i • Measure.dirac (flip i σ) +
    (1 - flipProbability J kB T σ i) • Measure.dirac σ := by
  classical
  let π := (ensemble J).μProd kB T
  let q := UniformProposal.kernel (fun _ : Unit ↦ flip i)
  have hq : q σ = Measure.dirac (flip i σ) := UniformProposal.kernel_unit _ σ
  have ha : Metropolis.accepted π q σ = flipProbability J kB T σ i • Measure.dirac (flip i σ) := by
    apply Measure.ext_of_singleton
    intro τ
    by_cases h : flip i σ = τ <;>
      simp [Metropolis.accepted_singleton, hq, flipProbability, h, π, smul_eq_mul]
  change Metropolis.accepted π q σ + (1 - Metropolis.accepted π q σ Set.univ) • _ = _
  simp [ha, smul_eq_mul]

/-! ## B. Checkerboard locality -/

/-- The coordinate sum modulo two; the divisibility hypothesis makes the color periodic
across each seam (`ea_device_core.hpp`, §`checker`). -/
def checkerColor (hL : 2 ∣ L) (i : Site L) : ZMod 2 :=
  ZMod.castHom hL (ZMod 2) (∑ d, i d)

omit [NeZero L] in
lemma checkerColor_posStep (hL : 2 ∣ L) (i : Site L) (d : Fin 3) :
    checkerColor hL (posStep i d) = checkerColor hL i + 1 := by
  have step (k : Fin 3) : posStep i d k = i k + (if k = d then 1 else 0) := by
    by_cases h : k = d <;> simp [posStep, signedStep, h]
  have hs : ∑ k, posStep i d k = (∑ k, i k) + 1 := by simp [step, Finset.sum_add_distrib]
  rw [checkerColor, hs, map_add, map_one, checkerColor]

/-- Exact acceptance in terms of the six incident bonds from Janus, §II A, Eq. (1), including
parallel bonds at `L = 2` (Metropolis et al., §II). -/
lemma flipProbability_eq_local (σ : Site L → Bool) (i : Site L) (hL : 2 ≤ L) :
    flipProbability J kB T σ i = min 1 (ENNReal.ofReal
      (Real.exp (-(T.β kB : ℝ) * ((2 * sign (σ i) * localField J σ i : ℤ) : ℝ)))) := by
  rw [flipProbability, UniformProposal.acceptance_eq]
  change min 1 (ENNReal.ofReal (Real.exp (_ * ((energy J _ : ℝ) - energy J _)))) = _
  rw [← Int.cast_sub, energy_flip_sub J σ i hL]

/-- A flip at another site of the same color changes neither the central spin nor its local
field in the flip cost from Janus, §II A, Eq. (1). -/
lemma flipProbability_flip_of_color (hL : 2 ∣ L) {i j : Site L} (hne : j ≠ i)
    (hc : checkerColor hL j = checkerColor hL i) (σ : Site L → Bool) :
    flipProbability J kB T (flip i σ) j = flipProbability J kB T σ j := by
  have hp (d : Fin 3) : posStep j d ≠ i := fun h ↦ by
    have := checkerColor_posStep hL j d
    simp [h, hc] at this
  have hn (d : Fin 3) : negStep j d ≠ i := fun h ↦ by
    have := checkerColor_posStep hL (negStep j d) d
    rw [posStep_negStep, h, hc] at this
    simp at this
  have h2 : 2 ≤ L := by have := NeZero.ne L; omega
  simp [flipProbability_eq_local J kB T _ j h2, localField, flip, hne, hp, hn]

/-! ## C. Independent parallel updates -/

/-- Output-spin law at one coordinate of an ideal simultaneous update, using the *initial*
configuration (Metropolis et al., §II). A site outside `s` keeps its spin. -/
noncomputable def spinLaw (s : Finset (Site L)) (σ : Site L → Bool) (i : Site L) : Measure Bool :=
  if i ∈ s then flipProbability J kB T σ i • Measure.dirac (!(σ i)) +
    (1 - flipProbability J kB T σ i) • Measure.dirac (σ i) else Measure.dirac (σ i)

instance (s : Finset (Site L)) (σ : Site L → Bool) (i : Site L) :
    IsProbabilityMeasure (spinLaw J kB T s σ i) := by
  constructor
  by_cases hi : i ∈ s
  · have hp : flipProbability J kB T σ i ≤ 1 := min_le_left _ _
    simp [spinLaw, hi, smul_eq_mul, add_tsub_cancel_of_le hp]
  · simp [spinLaw, hi]

/-- Product of independent output spins with acceptance computed at the initial state, the
ideal parallel version of `ea_device_kernels.hpp`, §`gpu_sweep`. -/
noncomputable def parallelUpdate (s : Finset (Site L)) :
    Kernel (Site L → Bool) (Site L → Bool) where
  toFun σ := Measure.pi (spinLaw J kB T s σ)
  measurable' := measurable_of_countable _

instance (s : Finset (Site L)) : IsMarkovKernel (parallelUpdate J kB T s) where
  isProbabilityMeasure σ := Measure.pi.instIsProbabilityMeasure (spinLaw J kB T s σ)

private lemma parallel_empty : parallelUpdate J kB T ∅ = Kernel.id := by
  classical
  apply Kernel.ext fun σ ↦ Measure.ext_of_singleton fun τ ↦ ?_
  change Measure.pi _ {τ} = Measure.dirac σ {τ}
  rw [Measure.pi_singleton]
  by_cases he : σ = τ
  · subst τ; simp [spinLaw]
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := Function.ne_iff.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [spinLaw, hi])]
    simp [he]

private lemma pi_split {I : Type} [Fintype I] (i : I) (a b : ℝ≥0∞)
    (μ ν η : I → Measure Bool) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (η j)]
    (hi : η i = a • μ i + b • ν i) (hm : ∀ j ≠ i, μ j = η j) (hn : ∀ j ≠ i, ν j = η j) :
    Measure.pi η = a • Measure.pi μ + b • Measure.pi ν := by
  classical
  apply Measure.ext_of_singleton fun τ ↦ ?_
  let rest (ρ : I → Measure Bool) := ∏ j ∈ Finset.univ.erase i, ρ j {τ j}
  have mass (ρ : I → Measure Bool) [∀ j, IsProbabilityMeasure (ρ j)] :
      Measure.pi ρ {τ} = ρ i {τ i} * rest ρ := by
    rw [Measure.pi_singleton, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have eqRest (ρ : I → Measure Bool) (h : ∀ j ≠ i, ρ j = η j) : rest ρ = rest η :=
    Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_erase.mp hj).1]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mass, eqRest μ hm, eqRest ν hn, hi]
  simp [add_mul, mul_assoc]

private lemma parallel_insert (hL : 2 ∣ L) (s : Finset (Site L)) (i : Site L) (hi : i ∉ s)
    (hc : ∀ j ∈ s, checkerColor hL j = checkerColor hL i) :
    parallelUpdate J kB T (insert i s) = parallelUpdate J kB T s ∘ₖ fixedSite J kB T i := by
  classical
  apply Kernel.ext fun σ ↦ ?_
  rw [Kernel.comp_apply, fixedSite_apply, Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
    Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)]
  apply pi_split i
  · simp [spinLaw, hi, flip]
  · intro j hji
    by_cases hj : j ∈ s
    · simp [spinLaw, hji, hj, flipProbability_flip_of_color J kB T hL hji (hc j hj), flip]
    · simp [spinLaw, hji, hj, flip]
  · intro j hji
    simp [spinLaw, hji]

/-! ## D. Ordered sweeps -/

/-- A list of sites attempted from head to tail, with each acceptance recomputed from the
current state (Metropolis et al., §II). -/
noncomputable def siteSequence : List (Site L) → Kernel (Site L → Bool) (Site L → Bool)
  | [] => Kernel.id
  | i :: l => siteSequence l ∘ₖ fixedSite J kB T i

instance (l : List (Site L)) : IsMarkovKernel (siteSequence J kB T l) := by
  induction l with
  | nil => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | cons i l ih =>
    exact inferInstanceAs (IsMarkovKernel (siteSequence J kB T l ∘ₖ fixedSite J kB T i))

lemma siteSequence_invariant (l : List (Site L)) :
    (siteSequence J kB T l).Invariant ((ensemble J).μProd kB T) := by
  induction l with
  | nil => exact Measure.id_comp
  | cons i l ih => exact ih.comp (fixedSite_invariant J kB T i)

/-- In a duplicate-free list of sites of one color, recomputed acceptances give exactly the
same kernel as evaluating all spin laws in parallel against the initial configuration. -/
lemma sequence_eq_parallel (hL : 2 ∣ L) (c : ZMod 2) (l : List (Site L)) (hd : l.Nodup)
    (hc : ∀ j ∈ l, checkerColor hL j = c) :
    siteSequence J kB T l = parallelUpdate J kB T l.toFinset := by
  induction l with
  | nil => exact (parallel_empty J kB T).symm
  | cons i l ih =>
    rw [List.nodup_cons] at hd
    rw [siteSequence, ih hd.2 (fun j hj ↦ hc j (List.mem_cons_of_mem _ hj)), List.toFinset_cons]
    exact (parallel_insert J kB T hL _ i (by simpa using hd.1) fun j hj ↦
      (hc j (List.mem_cons_of_mem _ (by simpa using hj))).trans (hc i List.mem_cons_self).symm).symm

/-- Simultaneous ideal update of every site of color `c` (`ea_device_kernels.hpp`, §`gpu_sweep`). -/
noncomputable abbrev colorHalf (hL : 2 ∣ L) (c : ZMod 2) : Kernel (Site L → Bool) (Site L → Bool) :=
  parallelUpdate J kB T (Finset.univ.filter fun i ↦ checkerColor hL i = c)

lemma colorHalf_invariant (hL : 2 ∣ L) (c : ZMod 2) :
    (colorHalf J kB T hL c).Invariant ((ensemble J).μProd kB T) := by
  let s := Finset.univ.filter fun i : Site L ↦ checkerColor hL i = c
  have h := sequence_eq_parallel J kB T hL c s.toList s.nodup_toList (by simp [s])
  simpa [colorHalf, s, h] using siteSequence_invariant J kB T s.toList

/-- Color zero followed by color one, as in `ea_device_kernels.hpp`, §`gpu_sweep`. -/
noncomputable abbrev checkerboardSweep (hL : 2 ∣ L) : Kernel (Site L → Bool) (Site L → Bool) :=
  colorHalf J kB T hL 1 ∘ₖ colorHalf J kB T hL 0

/-- The ordered sweep preserves the canonical law for the fixed bonds; no reversibility of
the composition or machine-word stationarity is asserted. -/
lemma checkerboardSweep_invariant (hL : 2 ∣ L) :
    (checkerboardSweep J kB T hL).Invariant ((ensemble J).μProd kB T) :=
  (colorHalf_invariant J kB T hL 1).comp (colorHalf_invariant J kB T hL 0)

end Physlib.CondensedMatter.EdwardsAnderson
