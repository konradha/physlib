import Physlib.CondensedMatter.LatticeModels.EdwardsAnderson

/-! External crosscheck. The input columns are L, case ID, spin mask, three
positive-axis bond masks, and the signed integer energy from `ea::full_energy`.
A set bit represents −1; there is no Hamiltonian or neighbor table here. -/

open Physlib.CondensedMatter

private def siteIndex {L : Nat} (x : PeriodicCubic.Site L) : Nat :=
  (x 0).val + L * ((x 1).val + L * (x 2).val)

private def checkRow (L : Nat) [NeZero L] (id : Nat) (line : String) : IO Bool := do
  let bad := IO.userError s!"L={L}, case {id}: malformed or out-of-order vector: {line}"
  let [side, caseId, s, jx, jy, jz, h] := line.splitOn "\t" | throw bad
  unless side.toNat? == some L && caseId.toNat? == some id do throw bad
  let some spins := s.toNat? | throw bad
  let some a := jx.toNat? | throw bad
  let some b := jy.toNat? | throw bad
  let some c := jz.toNat? | throw bad
  let some expected := h.toInt? | throw bad
  unless max (max spins a) (max b c) < 2 ^ (L ^ 3) do throw bad
  let J (x : PeriodicCubic.Site L) (d : Fin 3) :=
    (if d == 0 then a else if d == 1 then b else c).testBit (siteIndex x)
  let actual := EdwardsAnderson.energy J (fun x => spins.testBit (siteIndex x))
  if actual == expected then return true
  IO.eprintln s!"L={L}, case {id}: CPU {expected}, Lean {actual}; row: {line}"
  return false

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: CheckVectors.lean VECTORS.tsv"
  let rows ← IO.FS.lines path
  unless rows.size == 262 do
    throw <| IO.userError s!"expected 131 rows for each of L=3,4; got {rows.size} total"
  let mut failed := 0
  for id in [:131] do
    unless ← checkRow 3 id rows[id]! do failed := failed + 1
    unless ← checkRow 4 id rows[131 + id]! do failed := failed + 1
  unless failed == 0 do throw <| IO.userError s!"{failed} of 262 EA energies differ"
  IO.println "EA energy agrees in all 262 cases (128 random + 3 seam probes per side)."
