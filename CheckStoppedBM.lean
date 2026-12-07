import Physlib.CondensedMatter.LatticeModels.BiroliMezardClock

open Physlib.CondensedMatter PeriodicCubic BiroliMezard BiroliMezard.Cache

private def site (n : Nat) : Site 15 := fun d => ((n / 15 ^ d.val : Nat) : ZMod 15)
private def index (x : Site 15) := (x 0).val + 15 * ((x 1).val + 15 * (x 2).val)
private def nums (s : String) : IO (List Nat) := (s.splitOn " ").mapM fun w =>
  match w.toNat? with | some n => pure n | none => throw <| IO.userError "invalid integer"

private def checkTape (path : String) : IO Unit := do
  let rows ← IO.FS.lines path
  let start := (← nums rows[0]!).toArray
  let finish := (← nums rows[1]!).toArray
  let [mode, raw, accepted] ← nums rows[2]! | throw <| IO.userError "invalid header"
  unless start.size == 3375 && finish.size == 3375 && mode < 2 && rows.size == raw + 4 do
    throw <| IO.userError "invalid trace length"
  let sites := (Array.range 3375).map site
  let dirs := (List.finRange 3).flatMap fun k => [(k,true), (k,false)]
  let mut proposals : Array (Raw 15) := #[]
  for line in rows.extract 3 rows.size do
    let [a,b] ← nums line | throw <| IO.userError "invalid pair"
    unless a < 3375 && b < 3375 do throw <| IO.userError "site outside box"
    if mode == 0 then proposals := proposals.push ⟨.nonlocal,(sites[a]!,sites[b]!)⟩
    else
      let some d := dirs.find? (fun v => index (signedStep (sites[a]!) v) == b)
        | throw <| IO.userError "nonlocal hop in native tape"
      proposals := proposals.push ⟨.hop,sites[a]!,d⟩
  let mut tags := start
  let mut cells := sites.map (rebuild 1 (fun x => start[index x]!)).cells
  let mut unread := proposals.toList
  let mut changed := 0
  let budget := particleCount (t154Inventory 15 1)
  -- Materialize the state between counted attempts to avoid nested function tables; raw
  -- redraws *within* each attempt go directly through the formalized stopping recursion.
  for _ in [:budget] do
    let p : Packed 15 := ⟨fun x => cells[index x]!, fun x => tags[index x]!⟩
    let some (next,tail) := consumeBudget p 1 unread | throw <| IO.userError "premature exhaustion"
    let nextTags := sites.map next.labels
    if nextTags != tags then changed := changed + 1
    tags := nextTags
    cells := sites.map next.cells
    unread := tail
  unless unread.length == 1 && tags == finish && changed == accepted do
    throw <| IO.userError s!"BM mode {mode}: wrong raw boundary, final tags or accepted count"
  IO.println s!"BM stopped mode={mode}: {raw} raw, {budget} eligible, {changed} accepted; all 3375 final tags and the exact unread boundary agree."

def main (paths : List String) : IO Unit := do
  unless paths.length == 2 do throw <| IO.userError "expected nonlocal and local CPU traces"
  paths.forM checkTape
