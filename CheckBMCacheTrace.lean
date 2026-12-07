import Physlib.CondensedMatter.LatticeModels.BiroliMezardTrace

/-! Tagged t154 replay (Darst–Reichman–Biroli §II; alternate native/common/bm.hpp:47–81,
101–123). Compare the maintained 8-bit cache and tag table at every flat site, and check a
separate rebuild from full-legality replay. Explicit pairs bypass proposal RNG only. -/

open Physlib.CondensedMatter PeriodicCubic BiroliMezard BiroliMezard.Cache

private def indexOf (x : Site 15) := (x 0).val + 15 * ((x 1).val + 15 * (x 2).val)
private def site (n : Nat) : Site 15 := fun d => ((n / 15 ^ d.val : Nat) : ZMod 15)

-- Expand the lossless sparse serialization, including *all* implicit zeros.
private def sparse (s : String) (largest : Nat) : IO (Array Nat) := do
  let mut v := Array.replicate 3375 0
  let bad := IO.userError "malformed sparse table"
  for item in s.splitOn "," do
    let [k,x] := item.splitOn ":" | throw bad
    let some k := k.toNat? | throw bad
    let some x := x.toNat? | throw bad
    unless k < v.size && 0 < x && x ≤ largest && v[k]! == 0 do throw bad
    v := v.set! k x
  return v

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: CheckBMCacheTrace.lean cache-bm15.tsv"
  let rows ← IO.FS.lines path
  unless rows.size == 13 do throw <| IO.userError "expected initialization + twelve raw candidates"
  let sites := (Array.range 3375).map site
  let mut bare ← sparse (rows[0]!.splitOn "\t")[5]! 10
  unless (List.range 10).all (fun k => (bare.filter (· == k+1)).size == 1) do
    throw <| IO.userError "fixture does not contain precisely the ten unique tags"
  let initial := unpack 1 (fun x : Site 15 => bare[indexOf x]!) []
  let mut cells := sites.map initial.cells
  let mut tags := sites.map initial.labels
  -- Materialize each single-owner `Function.update` at its only write address,
  -- so the next unpackAt reads the *current* table rather than a 3375-deep closure.
  for k in [:3375] do
    let c (x : Site 15) := cells[indexOf x]!
    let x := sites[k]!
    cells := cells.set! k (unpackAt c x x)
  let mut accepts := 0
  let mut redraws := 0
  for n in [:rows.size] do
    let bad := IO.userError s!"BM row {n}: malformed metadata"
    let [name,mode,sa,sb,so,st,sc] := rows[n]!.splitOn "\t" | throw bad
    let some i := sa.toNat? | throw bad
    let some j := sb.toNat? | throw bad
    unless i < 3375 && j < 3375 && (mode == "0" || mode == "1") &&
        ((name == "initial") == (n == 0)) do throw bad
    if n > 0 then
      let a := sites[i]!
      let b := sites[j]!
      let mut draw : Raw 15 := ⟨.nonlocal,(a,b)⟩
      if mode == "1" then
        let dirs := (List.finRange 3).flatMap fun k => [(k,true), (k,false)]
        let some d := dirs.find? (fun v => indexOf (signedStep a v) == j) | throw bad
        draw := ⟨.hop,(a,d)⟩
      let p : Packed 15 := { cells := fun x => cells[indexOf x]!, labels := fun x => tags[indexOf x]! }
      let verdict := decision p draw
      let full := referenceDecision (fun x => speciesOfTag 1 bare[indexOf x]!) draw
      let code : Int := match verdict with | none => -1 | some false => 0 | some true => 1
      unless full == verdict && so.toInt? == some code do
        throw <| IO.userError s!"{name}: CPU/cached/full decisions {so}/{verdict}/{full}"
      if full == some true then
        bare := bare.swapIfInBounds i j
        accepts := accepts + 1
      if verdict == none then redraws := redraws + 1
      let next := packedAttempt p draw
      tags := sites.map next.labels
      cells := sites.map next.cells
    let cpuTags ← sparse st 10
    let cpuCells ← sparse sc 255
    let fresh := rebuild 1 (fun x : Site 15 => bare[indexOf x]!)
    for k in [:3375] do
      let c := cells[k]!.toNat
      let f := (fresh.cells sites[k]!).toNat
      unless cpuTags[k]! == tags[k]! && tags[k]! == bare[k]! && cpuCells[k]! == c && c == f do
        throw <| IO.userError s!"{name}: site {k}, CPU/Lean/fresh tags {cpuTags[k]!}/{tags[k]!}/{bare[k]!}, bytes {cpuCells[k]!}/{c}/{f}"
    IO.println s!"BM L=15 step={n} {name}: 3375/3375 bytes and 3375/3375 tags, accepted={accepts}"
  IO.println s!"BM L=15: 12 raw candidates ({accepts} accepts, {12-accepts-redraws} rejects, {redraws} redraws), 13 full-table checkpoints; 3375 raw bytes and tags/checkpoint."
