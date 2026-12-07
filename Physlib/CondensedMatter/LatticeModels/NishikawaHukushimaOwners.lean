/-
Copyright (c) 2026 Konrad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad
-/
module

public import Physlib.CondensedMatter.LatticeModels.PeriodicCubicShell
import Mathlib.Algebra.BigOperators.Fin

/-!
# Gathering coordination changes and scattering charges

## i. Overview

A particle hop changes the occupation at its two ends. Directional contributions to the
coordination in Eq. (1) must be **added** even when the two shells intersect. The CPU keeps
one owner per site, including the endpoints even when their net coordination change is zero.
A second pass sends the owner's change of charge to each of its six neighbors.

## ii. Key results

- `Owner.net_gather` identifies the incoming coordination change with the sum of all visits.
- `Owner.gather_length_le` and `Owner.gather_nodup` bound the number of distinct owner records.
- `Owner.scatter_eq` identifies the two nested scatter loops with the incoming signed-shell sum.

## iii. Table of contents

- A. Merging owner records
- B. Six-direction gather
- C. Six-direction scatter

## iv. References

- Nishikawa and Hukushima, Eq. (1), local coordination: [ref: nishikawa_lattice_2020].
- `solid-final/cpu/fast.hpp:52–59,77–102`; `solid-final/common/lattice.hpp:74–83`.
-/

@[expose] public section

namespace Physlib.CondensedMatter.NishikawaHukushima.Owner

open PeriodicCubic

variable {L : ℕ}

/-! ## A. Merging owner records -/

/-- Merge a visit into the first matching owner, or append a new record (`fast.hpp:52–59`).
The charge is computed only after gathering and is not part of this pair. -/
def add : List (Site L × ℤ) → Site L × ℤ → List (Site L × ℤ)
  | [], p => [p]
  | q :: qs, p => if p.1 = q.1 then (q.1, q.2 + p.2) :: qs else q :: add qs p

/-- Total coordination change credited to a site in `fast.hpp:53–59,79–85`. -/
def net : List (Site L × ℤ) → Site L → ℤ
  | [], _ => 0
  | p :: ps, x => (if p.1 = x then p.2 else 0) + net ps x

/-- One call to `add` preserves all the previous contributions (`fast.hpp:53–59`). -/
lemma net_add (qs : List (Site L × ℤ)) (p : Site L × ℤ) (x : Site L) :
    net (add qs p) x = net qs x + (if p.1 = x then p.2 else 0) := by
  induction qs with
  | nil => simp [add, net]
  | cons q qs ih =>
    by_cases h : p.1 = q.1
    · rw [add, ite_eq_left h]
      by_cases k : q.1 = x <;> simp [net, h, k, add_right_comm]
    · rw [add, ite_eq_right h]
      simp [net, ih, add_assoc]

private lemma mem_add (qs : List (Site L × ℤ)) (p : Site L × ℤ) (x : Site L) :
    x ∈ (add qs p).map Prod.fst ↔ x = p.1 ∨ x ∈ qs.map Prod.fst := by
  induction qs with
  | nil => simp [add]
  | cons q qs ih =>
    by_cases h : p.1 = q.1 <;> simp [add, h, ih, or_left_comm]

private lemma nodup_add (qs : List (Site L × ℤ)) (p : Site L × ℤ)
    (hn : (qs.map Prod.fst).Nodup) : ((add qs p).map Prod.fst).Nodup := by
  induction qs with
  | nil => simp [add]
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp hn
    by_cases h : p.1 = q.1 <;> simp [add, h, hq, ht, mem_add, ih ht, Ne.symm] at *

private lemma length_add (qs : List (Site L × ℤ)) (p : Site L × ℤ) :
    (add qs p).length ≤ qs.length + 1 := by
  induction qs with
  | nil => simp [add]
  | cons q qs ih => by_cases h : p.1 = q.1 <;> simp [add, h]; omega

private lemma fold_spec (ps qs : List (Site L × ℤ)) (x : Site L) :
    net (ps.foldl add qs) x = net qs x + net ps x ∧
    (x ∈ (ps.foldl add qs).map Prod.fst ↔ x ∈ qs.map Prod.fst ∨ x ∈ ps.map Prod.fst) ∧
    ((qs.map Prod.fst).Nodup → ((ps.foldl add qs).map Prod.fst).Nodup) ∧
    (ps.foldl add qs).length ≤ qs.length + ps.length := by
  induction ps generalizing qs with
  | nil => simp [net]
  | cons p ps ih =>
    obtain ⟨hn, hm, hu, hl⟩ := ih (add qs p)
    have hb := length_add qs p
    refine ⟨?_, ?_, fun h => hu (nodup_add qs p h), ?_⟩
    · simp [hn, net_add, net, add_assoc]
    · simp [hm, mem_add, or_left_comm, or_assoc]
    · simp only [List.foldl_cons, List.length_cons]; omega

/-- Sites with no owner get zero coordination change (`fast.hpp:86–96`). -/
lemma net_eq_zero_of_notMem (rows : List (Site L × ℤ)) (x : Site L)
    (h : x ∉ rows.map Prod.fst) : net rows x = 0 := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [net, Ne.symm h.1, ih h.2]

/-- In a unique-key table the owner's field is the net change (`fast.hpp:53–59,91`). -/
lemma entry_net (rows : List (Site L × ℤ)) (p : Site L × ℤ)
    (hu : (rows.map Prod.fst).Nodup) (h : p ∈ rows) : p.2 = net rows p.1 := by
  induction rows with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp h with rfl | hp
    · simp [net, net_eq_zero_of_notMem _ _ hq]
    · have hne : q.1 ≠ p.1 := fun e => hq (e ▸ List.mem_map_of_mem hp)
      simp [net, hne, ih ht hp]

/-! ## B. Six-direction gather -/

/-- Direction indices in CPU neighbor-table order (`common/lattice.hpp:77–82`). -/
def directions : List (Fin 3 × Bool) :=
  [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]

/-- Endpoint and shell visits in their original order, before merging (`fast.hpp:79–85`). -/
def visits (a b : Site L) (dn : ℤ) : List (Site L × ℤ) :=
  (a, 0) :: (b, 0) :: (if dn = 0 then [] else
    directions.map (fun v => (signedStep a v, dn)) ++
    directions.map (fun v => (signedStep b v, -dn)))

/-- Ordered owner table of `fast.hpp:77–85`. `dn` is new minus old occupation at `a`. -/
def gather (a b : Site L) (dn : ℤ) : List (Site L × ℤ) :=
  (visits a b dn).foldl add []

/-- Each affected site is processed only once by `fast.hpp:87–96`. -/
lemma gather_nodup (a b : Site L) (dn : ℤ) : ((gather a b dn).map Prod.fst).Nodup :=
  (fold_spec (visits a b dn) [] a).2.2.1 (by simp)

/-- `Owner owners[14]` suffices even before cancellation (`fast.hpp:77–85`). -/
lemma gather_length_le (a b : Site L) (dn : ℤ) : (gather a b dn).length ≤ 14 := by
  apply ((fold_spec (visits a b dn) [] a).2.2.2).trans
  by_cases hd : dn = 0 <;> simp [visits, hd, directions]

/-- The first endpoint gets an owner even if the change of its count is zero (`fast.hpp:79`). -/
lemma mem_gather_left (a b : Site L) (dn : ℤ) : a ∈ (gather a b dn).map Prod.fst :=
  (fold_spec (visits a b dn) [] a).2.1.mpr (by simp [visits])

/-- The second endpoint gets an owner even if the change of its count is zero (`fast.hpp:80`). -/
lemma mem_gather_right (a b : Site L) (dn : ℤ) : b ∈ (gather a b dn).map Prod.fst :=
  (fold_spec (visits a b dn) [] b).2.1.mpr (by simp [visits])

/-- The single record contains the entire count change at its site (`fast.hpp:86–92`). -/
lemma dn_eq_net {a b : Site L} {dn : ℤ} {p : Site L × ℤ} (h : p ∈ gather a b dn) :
    p.2 = net (gather a b dn) p.1 := entry_net _ _ (gather_nodup a b dn) h

private lemma step_iff (a x : Site L) (v : Fin 3 × Bool) :
    signedStep a v = x ↔ signedStep x (v.1, !v.2) = a := by
  constructor
  · rintro rfl; exact signedStep_reverse _ _
  · intro h
    simpa using (congrArg (fun y => signedStep y (v.1, !(!v.2))) h).symm.trans
      (signedStep_reverse x (v.1, !v.2))

private lemma net_append (ps qs : List (Site L × ℤ)) (x : Site L) :
    net (ps ++ qs) x = net ps x + net qs x := by
  induction ps with
  | nil => simp [net]
  | cons p ps ih => simp [net, ih, add_assoc]

private lemma reversed_sum (f : Fin 3 × Bool → ℤ) :
    (directions.map (fun v => f (v.1, !v.2))).sum = ∑ v, f v := by
  simp [directions, Fintype.sum_prod_type, Fin.sum_univ_succ]
  omega

private lemma net_shell (a x : Site L) (n : ℤ) :
    net (directions.map (fun v => (signedStep a v, n))) x =
      ∑ v : Fin 3 × Bool, if signedStep x v = a then n else 0 := by
  rw [← reversed_sum]
  generalize directions = ds
  induction ds with
  | nil => simp [net]
  | cons v ds ih => simp [net, step_iff a x, ih]

/-- Merging both shells gives the incoming signed occupation change in Eq. (1), with all
six direction labels (including coincident endpoints on small tori), `fast.hpp:79–85`. -/
lemma net_gather (a b : Site L) (dn : ℤ) (x : Site L) : net (gather a b dn) x =
    ∑ v : Fin 3 × Bool, ((if signedStep x v = a then dn else 0) +
      (if signedStep x v = b then -dn else 0)) := by
  rw [gather, (fold_spec _ [] x).1, Finset.sum_add_distrib]
  by_cases hd : dn = 0
  · simp [visits, hd, net]
  · simp [visits, hd, net, net_append, net_shell]

/-! ## C. Six-direction scatter -/

/-- Add one owner's increment for every directional write hitting `x` (`fast.hpp:97–101`). -/
def send (x s : Site L) (q z : ℤ) : ℤ :=
  if q = 0 then z else directions.foldl
    (fun acc v => if signedStep s v = x then acc + q else acc) z

/-- Incoming increment at `x` from the nested owner/direction loops (`fast.hpp:97–102`),
in units of one high-field step. Site comparisons select writes to the observed word. -/
def scatter (rows : List (Site L × ℤ)) (dq : Site L → ℤ → ℤ) (x : Site L) : ℤ :=
  rows.foldl (fun acc p => send x p.1 (dq p.1 p.2) acc) 0

private lemma send_eq (x s : Site L) (q z : ℤ) : send x s q z =
    z + ∑ v : Fin 3 × Bool, if signedStep x v = s then q else 0 := by
  by_cases h : q = 0
  · simp [send, h]
  · rw [send, ite_eq_right h, ← reversed_sum]
    generalize directions = ds
    induction ds generalizing z with
    | nil => simp
    | cons v ds ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, step_iff s x]
      split <;> simp_all [add_assoc]

private lemma net_perm {ps qs : List (Site L × ℤ)} (h : ps.Perm qs) (x : Site L) :
    net ps x = net qs x := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [net, ih]
  | swap => simp only [net, add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma loop_eq (rows : List (Site L × ℤ)) (dq : Site L → ℤ → ℤ) (x : Site L) (z : ℤ) :
    rows.foldl (fun acc p => send x p.1 (dq p.1 p.2) acc) z =
      z + ∑ v : Fin 3 × Bool,
        net (rows.map (fun p => (p.1, dq p.1 p.2))) (signedStep x v) := by
  induction rows generalizing z with
  | nil => simp [net]
  | cons p ps ih =>
    rw [List.foldl_cons, ih, send_eq]
    simp [net, Finset.sum_add_distrib, add_assoc, eq_comm]

/-- Reordering the outer loop in `fast.hpp:97–102` does not change any incoming increment. -/
lemma scatter_perm {ps qs : List (Site L × ℤ)} (h : ps.Perm qs)
    (dq : Site L → ℤ → ℤ) (x : Site L) : scatter ps dq x = scatter qs dq x := by
  simp only [scatter, loop_eq, zero_add]
  exact Finset.sum_congr rfl fun v _ => net_perm (h.map _) (signedStep x v)

/-- A write on every owner, and no writes elsewhere, represents the sitewise increment
`f` exactly (`fast.hpp:87–96`). -/
lemma net_map_eq (rows : List (Site L × ℤ)) (dq : Site L → ℤ → ℤ) (f : Site L → ℤ)
    (hn : (rows.map Prod.fst).Nodup) (hon : ∀ p ∈ rows, dq p.1 p.2 = f p.1)
    (hoff : ∀ y, y ∉ rows.map Prod.fst → f y = 0) (y : Site L) :
    net (rows.map (fun p => (p.1, dq p.1 p.2))) y = f y := by
  let ds := rows.map (fun p => (p.1, dq p.1 p.2))
  have keys : ds.map Prod.fst = rows.map Prod.fst := by simp [ds, List.map_map, Function.comp_def]
  by_cases hy : y ∈ rows.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have he := entry_net ds (p.1, dq p.1 p.2) (keys ▸ hn)
      (List.mem_map_of_mem (f := fun p : Site L × ℤ => (p.1, dq p.1 p.2)) hp)
    exact he.symm.trans (hon p hp)
  · exact (net_eq_zero_of_notMem ds y (keys ▸ hy)).trans (hoff y hy).symm

/-- Each owner contributes once to every outgoing direction. The result is independent of
owner traversal order: any duplicate-free list representing the same sitewise charge change
`f` scatters the same incoming shell sum (`fast.hpp:87–102`, Eq. (1)). -/
lemma scatter_eq (rows : List (Site L × ℤ)) (dq : Site L → ℤ → ℤ) (f : Site L → ℤ)
    (hn : (rows.map Prod.fst).Nodup) (hon : ∀ p ∈ rows, dq p.1 p.2 = f p.1)
    (hoff : ∀ y, y ∉ rows.map Prod.fst → f y = 0) (x : Site L) :
    scatter rows dq x = ∑ v : Fin 3 × Bool, f (signedStep x v) := by
  simp only [scatter, loop_eq, zero_add, net_map_eq rows dq f hn hon hoff]

end Physlib.CondensedMatter.NishikawaHukushima.Owner
