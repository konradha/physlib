import Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCache

/-! # A length-three triangle defeats the cached hop formula

This external witness checks the actual Hamiltonian (Nishikawa and Hukushima, Eq. (1))
and the integer formula from `solid-final/cpu/fast.hpp:123–146`. It is not a trajectory:
`solid-final/driver.py:72–78` excludes side length three from the packaged simulator.
-/

open Physlib.CondensedMatter.PeriodicCubic Physlib.CondensedMatter.NishikawaHukushima

namespace NHTriangle

/-- The axial hop goes from the origin to its positive neighbor. -/
abbrev source : Site 3 := 0

/-- Destination `(1,0,0)` of the axial hop. -/
abbrev destination : Site 3 := posStep source 0

/-- Only the origin and `(2,0,0)`, the common neighbor of both endpoints, carry type 1. -/
def species (x : Site 3) : Fin 3 := if x = source ∨ x = negStep source 0 then 1 else 0

/-- Both configurations have energy 8. The cache's adjacency branch omits the occupied common
neighbor and gives `+2` instead of the full difference `0`. -/
lemma witness : species source = 1 ∧ species destination = 0 ∧
    coordination species source = 1 ∧ coordination species destination = 2 ∧
    commonCount species source destination = 1 ∧
    potential species source = -5 ∧ potential species destination = -1 ∧
    energy species = 8 ∧ energy (species ∘ Equiv.swap source destination) = 8 ∧
    cachedHopDelta species source destination = 2 := by
  decide

end NHTriangle
