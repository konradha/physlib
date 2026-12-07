import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaTrace

/-! Replay actual `Fast<K>::attempt` snapshots (`solid-final/cpu/fast.hpp:60–119,148–159`)
using the maintained Lean words and running energy. Independently swap the bare species only
when the *full* Eq. (1) difference passes the same explicit decision. At every checkpoint,
compare the entire table with both the exported private `cell` and a fresh `rebuildWord`.
The input uses x-fastest flat indices and never needs a random word. -/

open Physlib.CondensedMatter PeriodicCubic NishikawaHukushima

private def indexOf {L : Nat} (x : Site L) :=
  (x 0).val + L * ((x 1).val + L * (x 2).val)

private def site (L n : Nat) : Site L := fun d => ((n / L ^ d.val : Nat) : ZMod L)

private def types (s : String) : IO (Array (Fin 3)) := s.toList.toArray.mapM fun c => do
  let some t := (String.singleton c).toNat? | throw <| IO.userError "non-decimal species"
  if h : t < 3 then return ⟨t,h⟩ else throw <| IO.userError "bad species"

private def run (L : Nat) [NeZero L] (K : Bool) (rows : Array String) (start : Nat) : IO Unit := do
  let volume := L ^ 3
  let sites := (Array.range volume).map (site L)
  let fields := rows[start]!.splitOn "\t"
  let mut bare ← types fields[11]!
  unless bare.size == volume do throw <| IO.userError "bad initial volume"
  let sigma (x : Site L) := bare[indexOf x]!
  let bytes ← (fields[13]!.splitOn ",").toArray.mapM fun s => do
    let some v := s.toNat? | throw <| IO.userError "bad initial byte"
    unless v < 256 do throw <| IO.userError "initial byte out of range"
    pure (BitVec.ofNat 8 v)
  unless bytes.size == volume do throw <| IO.userError "bad initial byte count"
  let byte (x : Site L) := bytes[indexOf x]!
  let .isTrue hv := (inferInstance : Decidable (∀ x : Site L, (byte x).toNat % 4 < 3))
    | throw <| IO.userError "bad initial type bits"
  let dirs := (List.finRange 3).flatMap fun k => [(k,true), (k,false)]
  for x in sites do
    unless inputSpecies (byte x) (hv x) == sigma x &&
        dirs.all (fun d => inputMask (byte x) d == (sigma (signedStep x d) != 0)) do
      throw <| IO.userError "mismatched initial species/mask"
  let mut packed := sites.map (initByteWord K byte hv)
  let mut running := energy sigma
  let mut accepted := 0
  for n in [:13] do
    let line := rows[start+n]!
    let bad := IO.userError s!"NH L={L} K={K} row {n}: malformed metadata"
    let [side,layout,name,sa,sb,sl,su,sf,sd,se,sc,ts,raw,input] := line.splitOn "\t" | throw bad
    unless n == 0 || input == "-" do throw bad
    let some i := sa.toNat? | throw bad
    let some j := sb.toNat? | throw bad
    let some drawHi := su.toNat? | throw bad
    let localFlag := sl == "1"
    unless side.toNat? == some L && layout.toNat? == some K.toNat &&
        i < volume && j < volume && (localFlag || sl == "0") &&
        (drawHi == 0 || drawHi == 2) && ((name == "initial") == (n == 0)) do throw bad
    let a := sites[i]!
    let b := sites[j]!
    let before (x : Site L) := bare[indexOf x]!
    let w (x : Site L) := packed[indexOf x]!
    if n > 0 then
      -- Threshold.hi=1, no ties; all observed positive costs are in the table.
      let accept : Int → Bool := fun d => d ≤ 0 || (d < 1024 && drawHi < 1)
      let mut draw : Draw L := .far a b accept
      if localFlag then
        let some d := dirs.find? (fun v => indexOf (signedStep a v) == j) | throw bad
        draw := .near a d accept
      let swapped := bare.swapIfInBounds i j
      let delta := energy (L := L) (fun x => swapped[indexOf x]!) - energy before
      let fastDelta := wordDelta K w localFlag a b
      let flags := if i == j then 0 else if before a == before b then 3 else if accept delta then 5 else 1
      unless sd.toInt? == some delta && delta == fastDelta && sf.toNat? == some flags do
        throw <| IO.userError s!"{name}: CPU flags/delta {sf}/{sd}; Lean flags/full/cache {flags}/{delta}/{fastDelta}"
      if flags == 5 then
        accepted := accepted + 1
        bare := swapped
      let next := packedAttempt K (w,running) draw
      packed := sites.map next.1
      running := next.2
    let expected ← types ts
    let words ← (raw.splitOn ",").toArray.mapM fun s => do
      let some v := s.toNat? | throw bad
      pure v
    let after (x : Site L) := bare[indexOf x]!
    unless expected == bare && words.size == volume && sc.toNat? == some accepted &&
        se.toInt? == some running && running == energy after do
      throw <| IO.userError s!"{name}: mismatch in species, word count, accepted count or running energy"
    for k in [:volume] do
      let got := packed[k]!.val
      let fresh := (rebuildWord K after sites[k]!).val
      unless words[k]! == got && got == fresh do
        throw <| IO.userError s!"{name}: site {k}, CPU/Lean/fresh {words[k]!}/{got}/{fresh}"
    IO.println s!"NH L={L} K={K} step={n} {name}: {volume}/{volume} words, E={running}, accepted={accepted}"
  IO.println s!"NH L={L} K={K}: 12 attempts ({accepted} accepted), 13 full-table and energy checkpoints; {volume} raw words/checkpoint."

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: CheckNHCacheTrace.lean cache-nh.tsv"
  let rows ← IO.FS.lines path
  unless rows.size == 52 do throw <| IO.userError "expected four thirteen-row traces"
  run 4 false rows 0
  run 4 true rows 13
  run 5 false rows 26
  run 5 true rows 39
