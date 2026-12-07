import Physlib.CondensedMatter.LatticeModels.BiroliMezard

/-! External t154 comparison (Darst–Reichman–Biroli, §II). `allowedAt` is the
shipped constraint, not a harness implementation. Post-swap illegality is
checked even on local particle/particle proposals, where the clock rejects
without consulting it. The L=15 alternate CPU and small independent reference
are intentionally distinct inputs. No sampling or measure claim is tested. -/

open Physlib.CondensedMatter PeriodicCubic BiroliMezard

private def indexOf {L : Nat} (x : Site L) :=
  (x 0).val + L * ((x 1).val + L * (x 2).val)

private def checkRow (L : Nat) [NeZero L] (id : Nat) (line : String) : IO Unit := do
  let malformed := IO.userError s!"L={L}, BM case {id}: malformed fixture: {line}"
  let [side, num, mode, a, b, positions, types, bad, verdict] := line.splitOn "\t" | throw malformed
  let some i := a.toNat? | throw malformed
  let some j := b.toNat? | throw malformed
  let some m := mode.toNat? | throw malformed
  let some nbad := bad.toNat? | throw malformed
  let some want := verdict.toInt? | throw malformed
  unless side.toNat? == some L && num.toNat? == some id && i < L^3 && j < L^3 && m ≤ 1 do
    throw malformed
  let pos ← (positions.splitOn ",").toArray.mapM fun v => do
    let some n := v.toNat? | throw malformed
    pure n
  let p := pos.size
  unless p == (if L == 4 then 20 else 10) && types.length == p do throw malformed
  let q := p/10
  let mut tags := Array.replicate (L^3) 0
  let chars := types.toList.toArray
  for k in [:p] do
    let z := pos[k]!
    unless z < L^3 && tags[z]! == 0 do throw malformed
    tags := tags.set! z (k+1)
    unless (String.singleton chars[k]!).toNat? == some (speciesOfTag q (k+1)).val do
      throw <| IO.userError s!"tag {k+1} species mismatch: {line}"
  let site (n : Nat) : Site L := fun d => ((n / L ^ d.val : Nat) : ZMod L)
  if m == 1 then
    unless (List.finRange 3).any (fun d => indexOf (posStep (site i) d) == j ||
        indexOf (negStep (site i) d) == j) do throw malformed
  let t := speciesOfTag q tags[i]!
  let u := speciesOfTag q tags[j]!
  let eligible := if m == 1 then t != 0 else t != u
  let post := tags.swapIfInBounds i j
  -- Outside the support, the vacancy has no constraint. Enumerating all tags
  -- gives exactly all occupied sites, including their post-swap positions.
  let mut actualBad := 0
  for n in pos do
    unless allowedAt (fun x => speciesOfTag q tags[indexOf x]!) (site n) do
      throw <| IO.userError s!"initial configuration fails packing: {line}"
    let n' := if n == i then j else if n == j then i else n
    unless allowedAt (fun x => speciesOfTag q post[indexOf x]!) (site n') do
      actualBad := actualBad + 1
  let actual : Int := if !eligible then -1 else if (m == 1 && u != 0) || actualBad != 0 then 0 else 1
  unless nbad == actualBad && want == actual do
    throw <| IO.userError s!"Lean BM violations/verdict {actualBad}/{actual}; expected row: {line}"

def main (args : List String) : IO Unit := do
  let [fixed, small] := args | throw <| IO.userError "usage: CheckBM.lean bm15-alt-cpu.tsv bm-small-reference.tsv"
  let cpu ← IO.FS.lines fixed
  let refRows ← IO.FS.lines small
  unless cpu.size == 128 && refRows.size == 256 do throw <| IO.userError "missing or extra BM fixtures"
  for id in [:128] do
    checkRow 15 id cpu[id]!
    checkRow 3 id refRows[id]!
    checkRow 4 id refRows[128+id]!
  IO.println "BM: 128 alternate CPU fixtures at L=15; independently, 128 mathematical fixtures per side at L=3,4. Tag projection, packing violations and redraw/reject/accept verdicts agree."
