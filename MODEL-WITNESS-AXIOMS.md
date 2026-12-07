# External counterexample audit

Reproduce with `python3 audit-models.py --witnesses`. The following is verbatim Lean output from appending `#check @name` and `#print axioms name` to each named witness source. These are not library modules.

## `RoundedAcceptance.lean`

Source SHA-256 `78894962bb488017a71a08fe0d0be836ca6d168000bfc51b8e7b469abcef90fa`.

```text
@RoundedAcceptance.energy_state_sub : ∀ {L : ℕ} [inst : NeZero L],
  2 ≤ L →
    ∀ (i : Site L) (s : Bool),
      energy (fun x x_1 => false) (RoundedAcceptance.state i s) -
          energy (fun x x_1 => false) (RoundedAcceptance.state i false) =
        RoundedAcceptance.level s
'RoundedAcceptance.energy_state_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@RoundedAcceptance.cutoff_zero : ∀ {b : ℕ}, b ≤ 64 → ⌊2 ^ b * Real.exp (-48)⌋₊ = 0
'RoundedAcceptance.cutoff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@RoundedAcceptance.not_invariant : ∀ {b : ℕ},
  b ≤ 64 →
    ∀ (ν : Measure (Fin (2 ^ b))) [IsProbabilityMeasure ν],
      ¬(RoundedAcceptance.kernel b ν).Invariant RoundedAcceptance.ideal
'RoundedAcceptance.not_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `NHTriangle.lean`

Source SHA-256 `f1843d4ca7a7911daa5d24b67fe36fe14c8ef1240046d084cad22f40cfba4f4c`.

```text
NHTriangle.witness : NHTriangle.species NHTriangle.source = 1 ∧
  NHTriangle.species NHTriangle.destination = 0 ∧
    coordination NHTriangle.species NHTriangle.source = 1 ∧
      coordination NHTriangle.species NHTriangle.destination = 2 ∧
        commonCount NHTriangle.species NHTriangle.source NHTriangle.destination = 1 ∧
          potential NHTriangle.species NHTriangle.source = -5 ∧
            potential NHTriangle.species NHTriangle.destination = -1 ∧
              energy NHTriangle.species = 8 ∧
                energy (NHTriangle.species ∘ ⇑(Equiv.swap NHTriangle.source NHTriangle.destination)) = 8 ∧
                  cachedHopDelta NHTriangle.species NHTriangle.source NHTriangle.destination = 2
'NHTriangle.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```
