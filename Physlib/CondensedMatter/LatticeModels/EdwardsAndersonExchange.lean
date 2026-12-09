/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.EdwardsAnderson
public import Physlib.StatisticalMechanics.MarkovChain.ReplicaExchange

/-!
# Edwards–Anderson production exchange phases

The absolute completed-sweep counter selects disjoint adjacent exchanges within one ladder.

## i. Overview

Fix a bond field and a replica family. Temperatures stay at their slots; only the spin
configurations are transposed. The GPU computes its decisions before moving spins; the CPU
visits upper slots in order. Disjointness makes their pair inputs agree for any fixed decision
data. Stationarity, in contrast, is for the ideal Metropolis kernels composed with fresh draws,
not rounded cutoffs, a seeded trajectory, independent disorder lanes, or interleaved local flips.

## ii. Key results

- `exchangePairs_upper_iff` and `exchangePairs_separated` identify the CPU test and ordering.
- `exchangePrefix_inputs` shows that earlier decisions cannot alter either input of a later pair.
- `exchangeRun_invariant` preserves the quenched product law from any restart counter.

## iii. Table of contents

- A. The production pair list
- B. Frozen decisions
- C. The ideal exchange kernels

## iv. References

- Hukushima and Nemoto, §II, Eqs. (2.2)–(2.7): replica exchange. [ref: hukushima_exchange_1996]
- `models/ea/ea_device.cu:154–157`: counter before increment;
  `ea_device_kernels.hpp:45–59,83–88,102–107`: pair indexing and CPU test;
  `ea_device_core.hpp:109–124`: energy test, fixed slots and spin transposition.
-/

@[expose] public section

namespace Physlib.CondensedMatter.EdwardsAnderson

open PeriodicCubic MeasureTheory ProbabilityTheory CanonicalEnsemble.ReplicaExchange

/-! ## A. The production pair list -/

/-- Pairs in ascending lower-slot order (`ea_device_kernels.hpp`, §`gpu_sweep`). The successor
is taken on naturals before embedding into `Fin K`: there is no wrap to slot zero. -/
def exchangePairs (K sweep : ℕ) : List (Fin K × Fin K) :=
  List.ofFn fun j : Fin ((K - sweep % 2) / 2) ↦
    let a := sweep % 2 + 2 * j.val
    have hb : a + 1 < K := by have := j.isLt; dsimp [a]; omega
    (⟨a, by omega⟩, ⟨a + 1, hb⟩)

lemma exchangePairs_length (K sweep : ℕ) :
    (exchangePairs K sweep).length = (K - sweep % 2) / 2 := List.length_ofFn

/-- At odd ladder size both phases attempt the same number of pairs. -/
lemma exchangePairs_length_odd (n sweep : ℕ) : (exchangePairs (2 * n + 1) sweep).length = n := by
  rw [exchangePairs_length]; omega

/-- Two slots have no pair on an odd sweep (`ea_device_kernels.hpp`, §`gpu_sweep`). -/
lemma exchangePairs_two_odd {sweep : ℕ} (h : sweep % 2 = 1) : exchangePairs 2 sweep = [] := by
  apply List.length_eq_zero_iff.mp
  rw [exchangePairs_length, h]

/-- Membership means ordinary integer adjacency and the selected lower-slot parity. -/
lemma mem_exchangePairs_iff {K sweep : ℕ} (a b : Fin K) :
    (a, b) ∈ exchangePairs K sweep ↔ a.val + 1 = b.val ∧ a.val % 2 = sweep % 2 := by
  rw [exchangePairs, List.mem_ofFn]
  constructor
  · rintro ⟨j, h⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    omega
  · rintro ⟨hb, hp⟩
    refine ⟨⟨a.val / 2, by have := b.isLt; omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
      dsimp <;> omega

/-- The CPU tests the upper slot `t`, using exactly its low-bit predicate from
`ea_device_kernels.hpp`, §`cpu_sweep`. -/
lemma exchangePairs_upper_iff {K sweep : ℕ} (t : Fin K) :
    (∃ a, (a, t) ∈ exchangePairs K sweep) ↔
      0 < t.val ∧ ((t.val - 1) &&& 1) = (sweep &&& 1) := by
  simp only [mem_exchangePairs_iff, Nat.and_one_is_mod]
  constructor
  · rintro ⟨a, ha, hp⟩; omega
  · rintro ⟨ht, hp⟩
    exact ⟨⟨t.val - 1, by have := t.isLt; omega⟩, by dsimp; omega, hp⟩

/-- Every earlier upper slot lies strictly below every later lower slot. Together with ordinary
adjacency this gives disjointness and rules out duplicate attempts. -/
lemma exchangePairs_separated (K sweep : ℕ) :
    (exchangePairs K sweep).Pairwise (fun e f ↦ e.2 < f.1) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  change sweep % 2 + 2 * i.val + 1 < sweep % 2 + 2 * j.val
  change i.val < j.val at hij
  omega

/-! ## B. Frozen decisions -/

/-- Exchange two slots if the supplied pair-local test accepts. Its pair argument may select
arbitrary fixed random words or cutoffs; this deterministic operation needs no independence. -/
def applyExchangeTest {K : ℕ} {S : Type*} (test : Fin K × Fin K → S → S → Bool)
    (x : Fin K → S) (e : Fin K × Fin K) : Fin K → S :=
  if test e (x e.1) (x e.2) then x ∘ Equiv.swap e.1 e.2 else x

/-- Even when tests are evaluated on the *current* spins, the next pair sees its two original
inputs. Hence testing a whole phase against frozen spins gives the same decisions. -/
lemma exchangePrefix_inputs {K sweep : ℕ} {S : Type*} (test : Fin K × Fin K → S → S → Bool)
    (x : Fin K → S) {pre post : List (Fin K × Fin K)} {a b : Fin K}
    (hs : exchangePairs K sweep = pre ++ (a, b) :: post) :
    let y := pre.foldl (applyExchangeTest test) x
    y a = x a ∧ y b = x b := by
  have h := exchangePairs_separated K sweep
  rw [hs, List.pairwise_append] at h
  have adj := (mem_exchangePairs_iff (sweep := sweep) a b).mp (by simp [hs])
  apply List.foldlRecOn (motive := fun y : Fin K → S ↦ y a = x a ∧ y b = x b)
    pre (applyExchangeTest test) (b := x) ⟨rfl, rfl⟩
  intro y hy e he
  have hab := h.2.2 e he (a, b) List.mem_cons_self
  have hea := (mem_exchangePairs_iff (sweep := sweep) e.1 e.2).mp
    (by rw [hs]; exact List.mem_append_left _ he)
  have he₁₂ : e.1 < e.2 := by change e.1.val < e.2.val; omega
  have hab' : a < b := by change a.val < b.val; omega
  have unchanged (i : Fin K) (hi : e.2 < i) : applyExchangeTest test y e i = y i := by
    simp [applyExchangeTest, ite_apply, Equiv.swap_apply_of_ne_of_ne (he₁₂.trans hi).ne' hi.ne']
  exact ⟨(unchanged a hab).trans hy.1, (unchanged b (hab.trans hab')).trans hy.2⟩

/-! ## C. The ideal exchange kernels -/

variable {K L : ℕ} [NeZero L] (J : Site L → Fin 3 → Bool) (kB : BoltzmannConstant)
  (T : Fin K → Temperature)

/-- The ideal exchanges in one production phase, applied from head to tail. The target of every
pair is the same fixed-disorder ladder law (Hukushima–Nemoto, §II). -/
noncomputable def exchangePhase (sweep : ℕ) :
    Kernel (Fin K → Site L → Bool) (Fin K → Site L → Bool) :=
  Kernel.sequence (fun e ↦ ladderKernel (ensemble J) kB T e.1 e.2) (exchangePairs K sweep)

instance (sweep : ℕ) : IsMarkovKernel (exchangePhase J kB T sweep) := by
  unfold exchangePhase; infer_instance

lemma exchangePhase_invariant (sweep : ℕ) :
    (exchangePhase J kB T sweep).Invariant (ladderTarget (ensemble J) kB T) := by
  apply Kernel.invariant_sequence
  intro e
  exact invariant_ladder (ensemble J) kB T e.1 e.2

/-- Starting at the supplied completed-sweep counter, append the next exchange phase at
`start + n` after the preceding `n` phases (`ea_device.cu`, main loop). -/
noncomputable def exchangeRun (start : ℕ) :
    ℕ → Kernel (Fin K → Site L → Bool) (Fin K → Site L → Bool)
  | 0 => Kernel.id
  | n + 1 => exchangePhase J kB T (start + n) ∘ₖ exchangeRun start n

/-- The recursive CPU counter schedule is the chronological list of `n` phases beginning at
`start` (`ea_device.cu`, main loop). Its successor equation still computes by reflexivity. -/
lemma exchangeRun_eq_sequence (start n : ℕ) :
    exchangeRun J kB T start n = Kernel.sequence (exchangePhase J kB T) (List.range' start n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exchangeRun, ih, List.range'_concat, Kernel.sequence_append]
    simp [Kernel.sequence]

instance (start n : ℕ) : IsMarkovKernel (exchangeRun J kB T start n) := by
  rw [exchangeRun_eq_sequence]; infer_instance

/-- Any finite chronological exchange run preserves the product of canonical measures at the
fixed temperatures and bond field. The composition is not asserted to be reversible. -/
lemma exchangeRun_invariant (start n : ℕ) :
    (exchangeRun J kB T start n).Invariant (ladderTarget (ensemble J) kB T) := by
  rw [exchangeRun_eq_sequence]
  exact Kernel.invariant_sequence _ (exchangePhase_invariant J kB T) _

end Physlib.CondensedMatter.EdwardsAnderson
