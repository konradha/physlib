import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCache

/-! External NH integer comparison, Nishikawa–Hukushima Eq. (1). Expected results are
from `solid::Lattice::energy` on independently repacked pre/post states, `Fast::delta`
on unlike species, and the actual `Fast::attempt` hold branch on like species. No
paper Hamiltonian, neighbor-count routine, or acceptance rule is duplicated here. -/

open Physlib.CondensedMatter PeriodicCubic NishikawaHukushima

private def indexOf {L : Nat} (x : Site L) :=
  (x 0).val + L * ((x 1).val + L * (x 2).val)

private def checkRow (L : Nat) [NeZero L] (id : Nat) (line : String) : IO Unit := do
  let bad := IO.userError s!"L={L}, NH case {id}: malformed fixture: {line}"
  let [side, num, kind, i, j, mode, n₁, n₂, types, before, after, fast] := line.splitOn "\t"
    | throw bad
  let some i := i.toNat? | throw bad
  let some j := j.toNat? | throw bad
  let some m := mode.toNat? | throw bad
  let some pre := before.toInt? | throw bad
  let some post := after.toInt? | throw bad
  unless side.toNat? == some L && num.toNat? == some id && i < L^3 && j < L^3 && m ≤ 1 do
    throw bad
  let cells ← types.toList.toArray.mapM fun c => do
    let some t := (String.singleton c).toNat? | throw bad
    if h : t < 3 then pure (⟨t,h⟩ : Fin 3) else throw bad
  unless cells.size == L^3 do throw bad
  let a : Site L := fun d => ((i / L ^ d.val : Nat) : ZMod L)
  let b : Site L := fun d => ((j / L ^ d.val : Nat) : ZMod L)
  if m == 1 then
    unless (List.finRange 3).any (fun d => indexOf (posStep a d) == j || indexOf (negStep a d) == j) do
      throw bad
  let σ (x : Site L) := cells[indexOf x]!
  let swapped := cells.swapIfInBounds i j
  for row in #[cells,swapped] do
    unless n₁.toNat? == some ((row.filter (· == 1)).size) &&
        n₂.toNat? == some ((row.filter (· == 2)).size) do throw bad
  let h := energy σ
  let h' := energy (L := L) fun x => swapped[indexOf x]!
  let d := affectedDelta σ a b
  unless h == pre && h' == post && d == post - pre do
    throw <| IO.userError s!"NH mismatch: Lean pre/post/delta {h}/{h'}/{d}; CPU row: {line}"
  if L == 4 || id == 128 then
    let c := cachedSwapDelta σ a b
    unless fast.toInt? == some c do throw <| IO.userError s!"Lean cache {c} ≠ CPU: {line}"
  if L == 4 then
    unless fast.toInt? == some d do throw <| IO.userError s!"L=4 cached delta ≠ {d}: {line}"
  else if id == 128 then
    unless kind == "adjacent" && pre == 8 && post == 8 && fast.toInt? == some 2 do
      throw <| IO.userError s!"lost L=3 triangle: {line}"
  else unless fast == "-" do throw bad

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: CheckNH.lean nh-cpu.tsv"
  let rows ← IO.FS.lines path
  unless rows.size == 270 do throw <| IO.userError s!"expected 270 NH rows, got {rows.size}"
  for id in [:135] do
    checkRow 3 id rows[id]!
    checkRow 4 id rows[135+id]!
  IO.println "NH: 135 pre/post energies and affected deltas per side. L=4: 128 randomized unlike swaps + 7 probes agree with CPU and Lean caches. L=3 triangle: full 8→8, affected Δ=0, both caches Δ=+2."
