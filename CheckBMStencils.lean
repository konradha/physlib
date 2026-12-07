import Physlib.CondensedMatter.LatticeModels.BiroliMezard

/-! Read full species rows and the mask of local failures reported by transplanted CPU stars.
No harness neighbor table or degree threshold is used on the Lean side. -/

open Physlib.CondensedMatter PeriodicCubic BiroliMezard

private def indexOf {L : Nat} (x : Site L) : Nat :=
  (x 0).val + L * ((x 1).val + L * (x 2).val)

private def checkSide (L : Nat) [NeZero L] (rows : Array String) (start : Nat) : IO Unit := do
  let mut legal := 0
  let mut failures := 0
  for id in [:128] do
    let line := rows[start + id]!
    let bad := IO.userError s!"L={L}, case {id}: malformed stencil record: {line}"
    let [side, num, digits, bits] := line.splitOn "\t" | throw bad
    let some mask := bits.toNat? | throw bad
    unless side.toNat? == some L && num.toNat? == some id && digits.length == L^3 &&
        mask < 2 ^ (L^3) do throw bad
    let states : Array (Fin 4) ← digits.toList.toArray.mapM fun c => do
      match c with
      | '0' => return 0
      | '1' => return 1
      | '2' => return 2
      | '3' => return 3
      | _ => throw bad
    let σ (x : Site L) := states[indexOf x]!
    let mut allLegal := true
    for i in [:L^3] do
      let site : Site L := fun d => ((i / L ^ d.val : Nat) : ZMod L)
      let ok := allowedAt σ site
      unless ok == !mask.testBit i do
        throw <| IO.userError s!"L={L}, case {id}, site {i}: Lean allowed={ok} but CPU failure bit={mask.testBit i}; {line}"
      allLegal := allLegal && ok
      unless ok do failures := failures + 1
    unless allLegal == (mask == 0) do throw bad
    if allLegal then legal := legal + 1
  unless 0 < legal && legal < 128 do throw <| IO.userError "missing mixture of legal/illegal packings"
  IO.println s!"L={L}: all {128 * L ^ 3} site verdicts agree ({failures} violations); {legal} legal and {128 - legal} illegal whole packings."

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: CheckBMStencils.lean bm-stencils.tsv"
  let rows ← IO.FS.lines path
  unless rows.size == 256 do throw <| IO.userError "expected 128 records for each of L=3,4"
  checkSide 3 rows 0
  checkSide 4 rows 128
