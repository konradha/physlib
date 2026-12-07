import Physlib.CondensedMatter.LatticeModels.EdwardsAndersonFlip
import Physlib.StatisticalMechanics.MarkovChain.Metropolis

/-!
# Fixed-site EA counterexample to exact stationarity after threshold quantization

The model below uses the *mathematical floor* of a real exponential before comparing an
unsigned word to a threshold, as intended by `ea_device_storage.hpp:70,95–99` (32 bits)
and `ea_oracle.cpp:103–121` (64 bits). It does not formalize C++ floating point, `libm`,
the distribution of seeded Philox words, random site selection, or an entire sweep.
The closed two-state class is obtained by fixing all bonds positive, the updated site,
and all spins other than that site's spin positive. Its target is Physlib's finite
canonical measure on that class, not an unnormalized restriction of the full measure.
-/

open MeasureTheory ProbabilityTheory
open Physlib.CondensedMatter Physlib.CondensedMatter.PeriodicCubic
open Physlib.CondensedMatter.EdwardsAnderson

namespace RoundedAcceptance

/-- `false` denotes all plus, `true` the single defect at the fixed site `i`. -/
def state {L : ℕ} (i : Site L) (s : Bool) : Site L → Bool :=
  if s then flip i (fun _ ↦ false) else fun _ ↦ false

lemma state_injective {L : ℕ} (i : Site L) : Function.Injective (state i) := by
  intro x y heq
  have this := congrFun heq i
  cases x <;> cases y <;> simp_all [state, EdwardsAnderson.flip]

lemma flip_state {L : ℕ} (i : Site L) (s : Bool) : flip i (state i s) = state i (!s) := by
  cases s <;> simp [state]

/-- Energy relative to all plus on the fixed-site orbit. -/
def level (s : Bool) : ℤ := if s then 12 else 0

/-- The levels come from the full positive-bond EA Hamiltonian, including at side two. -/
lemma energy_state_sub {L : ℕ} [NeZero L] (hL : 2 ≤ L) (i : Site L) (s : Bool) :
    energy (fun _ _ ↦ false) (state i s) - energy (fun _ _ ↦ false) (state i false) = level s := by
  cases s
  · simp [level]
  · simp [state, level, energy_flip_sub_eq_unsatisfied _ _ _ hL, incidentUnsatisfied]

set_option maxRecDepth 4096 in
/-- At inverse temperature four, the uphill probability lies below one unit at either width. -/
lemma exp_lt_word_units : Real.exp (-48) < ((2 : ℝ)^64)⁻¹ ∧
    ((2 : ℝ)^64)⁻¹ ≤ ((2 : ℝ)^32)⁻¹ := by
  constructor
  · have h : 2 < Real.exp (3/4) := lt_of_lt_of_le (by norm_num)
        (Real.quadratic_le_exp_of_nonneg (x := 3/4) (by norm_num))
    rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
    calc
      (2 : ℝ)^64 < (Real.exp (3/4))^64 := pow_lt_pow_left₀ h (by norm_num) (by decide)
      _ = Real.exp 48 := by rw [← Real.exp_nat_mul]; norm_num
  · norm_num

set_option maxRecDepth 4096 in
lemma cutoff_zero {b : ℕ} (hb : b ≤ 64) : ⌊(2 : ℝ)^b * Real.exp (-48)⌋₊ = 0 := by
  apply Nat.floor_eq_zero.mpr
  have h : Real.exp (-48) < 1 / (2 : ℝ)^64 := by simpa [one_div] using exp_lt_word_units.1
  calc
    (2 : ℝ)^b * Real.exp (-48) ≤ (2 : ℝ)^64 * Real.exp (-48) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) (Real.exp_pos _).le
    _ < 1 := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h

/-- A fixed-site raw attempt with strict unsigned-word comparison. The downhill branch is exact. -/
noncomputable def step (b : ℕ) (s : Bool) (w : Fin (2^b)) : Bool :=
  let d := level (!s) - level s
  if d ≤ 0 ∨ w.val < ⌊(2 : ℝ)^b * Real.exp (-4 * (d : ℝ))⌋₊ then !s else s

/-- Every word rejects the uphill attempt and accepts the downhill return. -/
lemma step_eq_false {b : ℕ} (hb : b ≤ 64) (s : Bool) (w : Fin (2^b)) : step b s w = false := by
  cases s <;> norm_num [step, level, cutoff_zero hb]

/-- Average the word comparison under any word law; uniform words are included. -/
noncomputable def kernel (b : ℕ) (ν : Measure (Fin (2^b))) : Kernel Bool Bool where
  toFun s := ν.map (step b s)
  measurable' := measurable_of_countable _

instance (b : ℕ) (ν : Measure (Fin (2^b))) [IsProbabilityMeasure ν] : IsMarkovKernel (kernel b ν) :=
  ⟨fun s ↦ (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (step b s)).aemeasurable).mpr inferInstance⟩

/-- The rounded transition puts all mass at all plus, from either starting state. -/
lemma kernel_apply {b : ℕ} (hb : b ≤ 64) (ν : Measure (Fin (2^b))) [IsProbabilityMeasure ν]
    (s : Bool) : kernel b ν s = Measure.dirac false := by
  change ν.map (step b s) = _
  rw [show step b s = fun _ ↦ false from funext (step_eq_false hb s), Measure.map_const]
  simp

/-- Canonical probability on the actual two energy levels, with inverse temperature four. -/
noncomputable abbrev ideal : Measure Bool :=
  (CanonicalEnsemble.ofFiniteEnergy fun s ↦ (level s : ℝ)).μProd 1 (Temperature.ofβ 1 4)

/-- Explicit normalized defect mass: its strict positivity distinguishes the ideal equilibrium
from the absorbing distribution of the rounded rule. -/
lemma ideal_defect_mass : ideal.real {true} = Real.exp (-48) / (1 + Real.exp (-48)) := by
  rw [ideal, CanonicalEnsemble.μProd_of_fintype, CanonicalEnsemble.probability,
    CanonicalEnsemble.mathematicalPartitionFunction_of_fintype]
  norm_num [CanonicalEnsemble.ofFiniteEnergy, level, Fintype.sum_bool, add_comm]

/-- One step kills the positive ideal defect mass: this is failure of invariance, not just of
reversibility. Applies to both 32- and 64-bit words. -/
lemma not_invariant {b : ℕ} (hb : b ≤ 64) (ν : Measure (Fin (2^b))) [IsProbabilityMeasure ν] :
    ¬ (kernel b ν).Invariant ideal := by
  intro h
  have hδ : ideal.bind (kernel b ν) = Measure.dirac false := by
    change ideal.bind (fun s ↦ kernel b ν s) = _
    simp only [kernel_apply hb, Measure.bind_const, measure_univ, one_smul]
  rw [h.def] at hδ
  have hp : 0 < ideal.real {true} := by rw [ideal_defect_mass]; positivity
  simp [hδ] at hp

end RoundedAcceptance
