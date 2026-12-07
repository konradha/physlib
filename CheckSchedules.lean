import Physlib.CondensedMatter.LatticeModels.EdwardsAndersonExchange
import Physlib.CondensedMatter.LatticeModels.BiroliMezardClock

open Physlib.CondensedMatter

-- `ea_schedule.cpp` emits the observed change on every possible edge in one actual CPU sweep.
-- No expected parity formula in the checker. `Fin K` endpoints are compared as ordered pairs.
def main (args : List String) : IO Unit := do
  let [ea, bm] := args | throw <| IO.userError "expected EA counter deltas and BM sweep report"
  let rows ← IO.FS.lines ea
  unless rows.size == 510 do throw <| IO.userError "missing EA sweep"
  let mut edges := 0
  let mut phases := 0
  for k in [2:257] do
    for counter in [4294967297,4294967298] do
      let [sk,sc,mask] := rows[phases]!.splitOn " " | throw <| IO.userError "bad CPU trace"
      unless sk.toNat? == some k && sc.toNat? == some counter && mask.length == k-1 &&
          mask.toList.all (fun c => c == '0' || c == '1') do throw <| IO.userError "bad EA row"
      let observed := mask.toList.zipIdx.filterMap fun (c,i) => if c == '1' then some (i,i+1) else none
      let lean := (EdwardsAnderson.exchangePairs k counter).map fun (a,b) => (a.val,b.val)
      unless observed == lean do throw <| IO.userError s!"EA schedule mismatch: K={k}, sweep={counter}"
      edges := edges + observed.length
      phases := phases + 1
  IO.println s!"EA: {phases} CPU phases, K=2..256, {edges} attempted pairs per family/lane; every counter delta agrees."
  let clocks ← IO.FS.lines bm
  unless clocks.size == 4 do throw <| IO.userError "missing BM trajectory"
  let p := BiroliMezard.particleCount (BiroliMezard.t154Inventory 15 101)
  for line in clocks do
    let [_,_,_,raw,count,accepted] := line.splitOn " " | throw <| IO.userError "bad BM row"
    let (some r, some e, some a) := ((raw.dropPrefix "raw=").toString.toNat?,
      (count.dropPrefix "eligible=").toString.toNat?, (accepted.dropPrefix "accepted=").toString.toNat?)
      | throw <| IO.userError "bad BM counters"
    unless e == p && a < e && e < r do throw <| IO.userError s!"BM sweep-clock mismatch: {line}"
  IO.println s!"BM: all four native one-sweep checks match the Lean t154 budget ({p}); raw and accepted counts differ from that budget."
