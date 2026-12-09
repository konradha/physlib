# Integration proof audit

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`. Base `d0fd66544a9d230412656f15c2f90395c37bba67`.

35 modules; 182 explicit public lemmas; 199 declarations audited in total. Nonprivate, noninternal source-located theorem constants (including theorem-valued instances) in new modules are enumerated from Lean’s module table. Each explicit public lemma header is independently matched by source location. For modified baseline modules only changed declaration locations are included, plus the new finite-energy constructor. Source files passed the forbidden-token scan; Lake confirmed the imported artifacts were current. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

Reproduce: `PHYSLIB_ROOT=/path/to/physlib python3 audit-models.py > MODEL-AXIOMS.md` after building the integration modules with `lake build -KCI`. Each code block is the verbatim output of `#check @name` and `#print axioms name`.

## `Physlib.CondensedMatter.LatticeModels.BiroliMezard`

Source SHA-256 `e9e35567b8a664e3d6552bcd58a4f6b7ce129098e3b6984e328188ef3f5406eb`; 2 declarations.

```text
Physlib.CondensedMatter.BiroliMezard.μProd_singleton : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 4 → ℕ)
  (kB : BoltzmannConstant) (T : Temperature) (σ : Physlib.CondensedMatter.BiroliMezard.State L n),
  (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.ensemble L n) T).real {σ} =
    (↑(Fintype.card (Physlib.CondensedMatter.BiroliMezard.State L n)))⁻¹
'Physlib.CondensedMatter.BiroliMezard.μProd_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.legalSwap_eq_iff : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) {σ τ : Physlib.CondensedMatter.BiroliMezard.State L n},
  σ ≠ τ →
    (Physlib.CondensedMatter.BiroliMezard.legalSwap a b σ = τ ↔ Physlib.CondensedMatter.FixedInventory.swap a b ↑σ = ↑τ)
'Physlib.CondensedMatter.BiroliMezard.legalSwap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardCache`

Source SHA-256 `e14867a0e763ffd04ec914da15a4b79e028f61360b4517b07be1ca6ce2cfd345`; 5 declarations.

```text
Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies_val : ∀ (w : BitVec 8),
  ↑(Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies w) = (w &&& 3).toNat
'Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies_val' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies_rebuild : ∀ {L : ℕ} (q : ℕ)
  (labels : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies
      ((Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q labels).cells x) =
    Physlib.CondensedMatter.BiroliMezard.speciesOfTag q (labels x)
'Physlib.CondensedMatter.BiroliMezard.Cache.cellSpecies_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.cellCount_rebuild : ∀ {L : ℕ} (q : ℕ)
  (labels : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.BiroliMezard.Cache.cellCount
      ((Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q labels).cells x) =
    Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors
      (Physlib.CondensedMatter.BiroliMezard.speciesOfTag q ∘ labels) x
'Physlib.CondensedMatter.BiroliMezard.Cache.cellCount_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.unpack_eq_rebuild : ∀ {L : ℕ} (q : ℕ)
  (labels : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ)
  (sites : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
  sites.Nodup →
    (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), x ∈ sites) →
      Physlib.CondensedMatter.BiroliMezard.Cache.unpack q labels sites =
        Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q labels
'Physlib.CondensedMatter.BiroliMezard.Cache.unpack_eq_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.apply_rebuild : ∀ {L : ℕ},
  3 ≤ L →
    ∀ (q : ℕ) (labels : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ)
      (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Physlib.CondensedMatter.BiroliMezard.speciesOfTag q (labels a) ≠
          Physlib.CondensedMatter.BiroliMezard.speciesOfTag q (labels b) →
        Physlib.CondensedMatter.BiroliMezard.Cache.apply (Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q labels) a
            b =
          Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q (labels ∘ ⇑(Equiv.swap a b))
'Physlib.CondensedMatter.BiroliMezard.Cache.apply_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardClock`

Source SHA-256 `f79038e27393078203faf6755f0ccca6bf2f3e1f11bf76ea47f0c82080c07ec8`; 10 declarations.

```text
Physlib.CondensedMatter.BiroliMezard.card_particleTags : ∀ (n : Fin 4 → ℕ),
  Fintype.card ((a : Fin 3) × Fin (n a.succ)) = Physlib.CondensedMatter.BiroliMezard.particleCount n
'Physlib.CondensedMatter.BiroliMezard.card_particleTags' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.BiroliMezard.particleCount_t154 : ∀ (L q : ℕ),
  Physlib.CondensedMatter.BiroliMezard.particleCount (Physlib.CondensedMatter.BiroliMezard.t154Inventory L q) = 10 * q
'Physlib.CondensedMatter.BiroliMezard.particleCount_t154' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelStateSweepKernelOfNeZeroNatChoices : ∀ {L : ℕ} [inst : NeZero L]
  {n : Fin 4 → ℕ} (m : Physlib.CondensedMatter.BiroliMezard.Mode)
  [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)] (sweeps : ℕ),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.BiroliMezard.sweepKernel m sweeps)
'Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelStateSweepKernelOfNeZeroNatChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelTaggedStateTaggedSweepKernelOfNeZeroNatChoices : ∀ {L : ℕ}
  [inst : NeZero L] {n : Fin 4 → ℕ} (m : Physlib.CondensedMatter.BiroliMezard.Mode)
  [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)] (sweeps : ℕ),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.BiroliMezard.taggedSweepKernel m sweeps)
'Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelTaggedStateTaggedSweepKernelOfNeZeroNatChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.sweepKernel_invariant : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)]
  (sweeps : ℕ) (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.BiroliMezard.sweepKernel m sweeps).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.ensemble L n) T)
'Physlib.CondensedMatter.BiroliMezard.sweepKernel_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.taggedSweepKernel_invariant : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)]
  (sweeps : ℕ) (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.BiroliMezard.taggedSweepKernel m sweeps).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.taggedEnsemble L n) T)
'Physlib.CondensedMatter.BiroliMezard.taggedSweepKernel_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.map_taggedSweepKernel : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (sweeps : ℕ)
  (σ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n),
  MeasureTheory.Measure.map (fun τ => τ.fst) ((Physlib.CondensedMatter.BiroliMezard.taggedSweepKernel m sweeps) σ) =
    (Physlib.CondensedMatter.BiroliMezard.sweepKernel m sweeps) σ.fst
'Physlib.CondensedMatter.BiroliMezard.map_taggedSweepKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget_spec : ∀ {L : ℕ}
  (p : Physlib.CondensedMatter.BiroliMezard.Cache.Packed L) (k : ℕ)
  (rs : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L))
  (p' : Physlib.CondensedMatter.BiroliMezard.Cache.Packed L)
  (rest : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L)),
  Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget p k rs = some (p', rest) →
    ∃ used,
      rs = used ++ rest ∧
        Physlib.CondensedMatter.BiroliMezard.Cache.eligibleCount p used = k ∧
          List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.packedAttempt p used = p'
'Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget_eq_none_iff : ∀ {L : ℕ}
  (p : Physlib.CondensedMatter.BiroliMezard.Cache.Packed L) (k : ℕ)
  (rs : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L)),
  Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget p k rs = none ↔
    Physlib.CondensedMatter.BiroliMezard.Cache.eligibleCount p rs < k
'Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.consume_t154_spec : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (q sweeps : ℕ) (s : Physlib.CondensedMatter.BiroliMezard.Cache.LegalTags L q)
      (sites : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
      sites.Nodup →
        (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), x ∈ sites) →
          ∀ (rs rest : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L))
            (p' : Physlib.CondensedMatter.BiroliMezard.Cache.Packed L),
            Physlib.CondensedMatter.BiroliMezard.Cache.consumeBudget
                  (Physlib.CondensedMatter.BiroliMezard.Cache.unpack q (↑s) sites)
                  (sweeps *
                    Physlib.CondensedMatter.BiroliMezard.particleCount
                      (Physlib.CondensedMatter.BiroliMezard.t154Inventory L q))
                  rs =
                some (p', rest) →
              ∃ used,
                rs = used ++ rest ∧
                  Physlib.CondensedMatter.BiroliMezard.Cache.eligibleCount
                        (Physlib.CondensedMatter.BiroliMezard.Cache.unpack q (↑s) sites) used =
                      sweeps * (10 * q) ∧
                    p' =
                      Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q
                        ↑(List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.referenceAttempt s used)
'Physlib.CondensedMatter.BiroliMezard.Cache.consume_t154_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardLegality`

Source SHA-256 `ececb872e273c6afb7bf3f447fe08f0819f78ff94a6c128549aeaac6d59cd5d1`; 5 declarations.

```text
@Physlib.CondensedMatter.BiroliMezard.adjacent_comm : ∀ {L : ℕ} (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.BiroliMezard.adjacent a b = Physlib.CondensedMatter.BiroliMezard.adjacent b a
'Physlib.CondensedMatter.BiroliMezard.adjacent_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.sum_hit : ∀ {L : ℕ},
  3 ≤ L →
    ∀ (x z : Physlib.CondensedMatter.PeriodicCubic.Site L),
      (∑ d, if Physlib.CondensedMatter.PeriodicCubic.signedStep x d = z then 1 else 0) =
        if Physlib.CondensedMatter.BiroliMezard.adjacent x z = true then 1 else 0
'Physlib.CondensedMatter.BiroliMezard.sum_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.counts_hop : ∀ {L : ℕ},
  3 ≤ L →
    ∀ {σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 4} {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
      σ a ≠ 0 →
        σ b = 0 →
          ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
            (Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors (σ ∘ ⇑(Equiv.swap a b)) x +
                if Physlib.CondensedMatter.BiroliMezard.adjacent x a = true then 1 else 0) =
              Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors σ x +
                if Physlib.CondensedMatter.BiroliMezard.adjacent x b = true then 1 else 0
'Physlib.CondensedMatter.BiroliMezard.counts_hop' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.counts_exchange : ∀ {L : ℕ}
  {σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 4} {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  σ a ≠ 0 →
    σ b ≠ 0 →
      ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
        Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors (σ ∘ ⇑(Equiv.swap a b)) x =
          Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors σ x
'Physlib.CondensedMatter.BiroliMezard.counts_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.cachedAllowed_iff : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ},
  4 ≤ L →
    ∀ (mode : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.State L n),
      ∀ i ∈ Physlib.CondensedMatter.BiroliMezard.candidates mode σ,
        ∀ (m : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ),
          (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
              m x = Physlib.CondensedMatter.BiroliMezard.occupiedNeighbors (↑↑σ) x) →
            (Physlib.CondensedMatter.BiroliMezard.cachedAllowed mode (↑↑σ) m
                  (Physlib.CondensedMatter.BiroliMezard.endpoints mode i).1
                  (Physlib.CondensedMatter.BiroliMezard.endpoints mode i).2 =
                true ↔
              (mode = Physlib.CondensedMatter.BiroliMezard.Mode.hop →
                  ↑↑σ (Physlib.CondensedMatter.BiroliMezard.endpoints mode i).2 = 0) ∧
                ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
                  Physlib.CondensedMatter.BiroliMezard.allowedAt
                      (↑(Physlib.CondensedMatter.FixedInventory.swap
                          (Physlib.CondensedMatter.BiroliMezard.endpoints mode i).1
                          (Physlib.CondensedMatter.BiroliMezard.endpoints mode i).2 ↑σ))
                      x =
                    true)
'Physlib.CondensedMatter.BiroliMezard.cachedAllowed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardMoves`

Source SHA-256 `83b13a883d3ff57c983b0035819cba284cdf7d9e9a8c6cadd531ed5cdc3e4fd4`; 9 declarations.

```text
Physlib.CondensedMatter.BiroliMezard.choices_pos_t154 : ∀ (L q : ℕ),
  0 < q →
    10 * q ≤ L ^ 3 →
      ∀ (m : Physlib.CondensedMatter.BiroliMezard.Mode),
        0 < Physlib.CondensedMatter.BiroliMezard.choices L (Physlib.CondensedMatter.BiroliMezard.t154Inventory L q) m
'Physlib.CondensedMatter.BiroliMezard.choices_pos_t154' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.candidates_card : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.State L n),
  (Physlib.CondensedMatter.BiroliMezard.candidates m σ).card = Physlib.CondensedMatter.BiroliMezard.choices L n m
'Physlib.CondensedMatter.BiroliMezard.candidates_card' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.candidates_nonempty : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)]
  (σ : Physlib.CondensedMatter.BiroliMezard.State L n), (Physlib.CondensedMatter.BiroliMezard.candidates m σ).Nonempty
'Physlib.CondensedMatter.BiroliMezard.candidates_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelStateKernelOfNeZeroNatChoices : ∀ {L : ℕ} [inst : NeZero L]
  {n : Fin 4 → ℕ} (m : Physlib.CondensedMatter.BiroliMezard.Mode)
  [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)],
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.BiroliMezard.kernel m)
'Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelStateKernelOfNeZeroNatChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.kernel_singleton : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ τ : Physlib.CondensedMatter.BiroliMezard.State L n),
  ((Physlib.CondensedMatter.BiroliMezard.kernel m) σ) {τ} =
    ↑{i ∈ Physlib.CondensedMatter.BiroliMezard.candidates m σ |
            Physlib.CondensedMatter.BiroliMezard.step m σ i = τ}.card /
      ↑(Physlib.CondensedMatter.BiroliMezard.choices L n m)
'Physlib.CondensedMatter.BiroliMezard.kernel_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.step_val_of_ne : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.State L n)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  Physlib.CondensedMatter.BiroliMezard.step m σ i ≠ σ →
    ↑(Physlib.CondensedMatter.BiroliMezard.step m σ i) =
      Physlib.CondensedMatter.FixedInventory.swap (Physlib.CondensedMatter.BiroliMezard.endpoints m i).1
        (Physlib.CondensedMatter.BiroliMezard.endpoints m i).2 ↑σ
'Physlib.CondensedMatter.BiroliMezard.step_val_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.reverse_reverse : ∀ {L : ℕ} (m : Physlib.CondensedMatter.BiroliMezard.Mode)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  Physlib.CondensedMatter.BiroliMezard.reverse m (Physlib.CondensedMatter.BiroliMezard.reverse m i) = i
'Physlib.CondensedMatter.BiroliMezard.reverse_reverse' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.reverse_event : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) {σ τ : Physlib.CondensedMatter.BiroliMezard.State L n},
  σ ≠ τ →
    ∀ i ∈ Physlib.CondensedMatter.BiroliMezard.candidates m σ,
      Physlib.CondensedMatter.BiroliMezard.step m σ i = τ →
        Physlib.CondensedMatter.BiroliMezard.reverse m i ∈ Physlib.CondensedMatter.BiroliMezard.candidates m τ ∧
          Physlib.CondensedMatter.BiroliMezard.step m τ (Physlib.CondensedMatter.BiroliMezard.reverse m i) = σ
'Physlib.CondensedMatter.BiroliMezard.reverse_event' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.invariant : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)]
  (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.BiroliMezard.kernel m).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.ensemble L n) T)
'Physlib.CondensedMatter.BiroliMezard.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardTaggedMoves`

Source SHA-256 `76f35d2af57918722a28fe6104d621b8447ba98e2f5268b092cd3d55d5131308`; 7 declarations.

```text
@Physlib.CondensedMatter.BiroliMezard.source_unchanged_iff : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.State L n)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  ↑↑(Physlib.CondensedMatter.BiroliMezard.step m σ i) (Physlib.CondensedMatter.BiroliMezard.endpoints m i).1 =
      ↑↑σ (Physlib.CondensedMatter.BiroliMezard.endpoints m i).1 ↔
    Physlib.CondensedMatter.BiroliMezard.step m σ i = σ
'Physlib.CondensedMatter.BiroliMezard.source_unchanged_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.taggedStep_of_hold : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  Physlib.CondensedMatter.BiroliMezard.step m σ.fst i = σ.fst →
    Physlib.CondensedMatter.BiroliMezard.taggedStep m σ i = σ
'Physlib.CondensedMatter.BiroliMezard.taggedStep_of_hold' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.taggedStep_fst : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  (Physlib.CondensedMatter.BiroliMezard.taggedStep m σ i).fst = Physlib.CondensedMatter.BiroliMezard.step m σ.fst i
'Physlib.CondensedMatter.BiroliMezard.taggedStep_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.tagSite_taggedStep : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n)
  (i : Physlib.CondensedMatter.BiroliMezard.Mode.Index L m),
  Physlib.CondensedMatter.BiroliMezard.step m σ.fst i ≠ σ.fst →
    ∀ (a : Fin 3) (k : Fin (n a.succ)),
      Physlib.CondensedMatter.BiroliMezard.tagSite (Physlib.CondensedMatter.BiroliMezard.taggedStep m σ i) a k =
        (Equiv.swap (Physlib.CondensedMatter.BiroliMezard.endpoints m i).1
            (Physlib.CondensedMatter.BiroliMezard.endpoints m i).2)
          (Physlib.CondensedMatter.BiroliMezard.tagSite σ a k)
'Physlib.CondensedMatter.BiroliMezard.tagSite_taggedStep' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelTaggedStateTaggedKernelOfNeZeroNatChoices : ∀ {L : ℕ}
  [inst : NeZero L] {n : Fin 4 → ℕ} (m : Physlib.CondensedMatter.BiroliMezard.Mode)
  [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)],
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.BiroliMezard.taggedKernel m)
'Physlib.CondensedMatter.BiroliMezard.instIsMarkovKernelTaggedStateTaggedKernelOfNeZeroNatChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.map_taggedKernel : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) (σ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n),
  MeasureTheory.Measure.map (fun τ => τ.fst) ((Physlib.CondensedMatter.BiroliMezard.taggedKernel m) σ) =
    (Physlib.CondensedMatter.BiroliMezard.kernel m) σ.fst
'Physlib.CondensedMatter.BiroliMezard.map_taggedKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.taggedKernel_invariant : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 4 → ℕ}
  (m : Physlib.CondensedMatter.BiroliMezard.Mode) [NeZero (Physlib.CondensedMatter.BiroliMezard.choices L n m)]
  (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.BiroliMezard.taggedKernel m).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.taggedEnsemble L n) T)
'Physlib.CondensedMatter.BiroliMezard.taggedKernel_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardTags`

Source SHA-256 `ed28d4f0167b322e983464e05dc9b97410d04397fb3c9b2a5eaf4f46f90e8f30`; 3 declarations.

```text
Physlib.CondensedMatter.BiroliMezard.instMeasurableSingletonClassTaggedState : ∀ (L : ℕ) [inst : NeZero L]
  (n : Fin 4 → ℕ), MeasurableSingletonClass (Physlib.CondensedMatter.BiroliMezard.TaggedState L n)
'Physlib.CondensedMatter.BiroliMezard.instMeasurableSingletonClassTaggedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.BiroliMezard.tagged_μProd_singleton : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 4 → ℕ)
  (kB : BoltzmannConstant) (T : Temperature) (τ : Physlib.CondensedMatter.BiroliMezard.TaggedState L n),
  (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.taggedEnsemble L n) T).real {τ} =
    (↑(Fintype.card (Physlib.CondensedMatter.BiroliMezard.TaggedState L n)))⁻¹
'Physlib.CondensedMatter.BiroliMezard.tagged_μProd_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.BiroliMezard.map_forget_tags : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 4 → ℕ)
  (kB : BoltzmannConstant) (T : Temperature),
  MeasureTheory.Measure.map (fun τ => τ.fst)
      (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.taggedEnsemble L n) T) =
    CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.BiroliMezard.ensemble L n) T
'Physlib.CondensedMatter.BiroliMezard.map_forget_tags' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardTrace`

Source SHA-256 `5f40aeccc7804f90c44d3076f99198402cd6db77c6998161c4389a128143e906`; 5 declarations.

```text
@Physlib.CondensedMatter.BiroliMezard.Cache.decision_rebuild : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (q : ℕ) (labels : Physlib.CondensedMatter.PeriodicCubic.Site L → ℕ),
      (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
          Physlib.CondensedMatter.BiroliMezard.allowedAt (Physlib.CondensedMatter.BiroliMezard.speciesOfTag q ∘ labels)
              x =
            true) →
        ∀ (r : Physlib.CondensedMatter.BiroliMezard.Cache.Raw L),
          Physlib.CondensedMatter.BiroliMezard.Cache.decision
              (Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q labels) r =
            Physlib.CondensedMatter.BiroliMezard.Cache.referenceDecision
              (Physlib.CondensedMatter.BiroliMezard.speciesOfTag q ∘ labels) r
'Physlib.CondensedMatter.BiroliMezard.Cache.decision_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.accepted_spec : ∀ {L : ℕ} [inst : NeZero L]
  {σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 4} {r : Physlib.CondensedMatter.BiroliMezard.Cache.Raw L},
  Physlib.CondensedMatter.BiroliMezard.Cache.referenceDecision σ r = some true →
    σ (Physlib.CondensedMatter.BiroliMezard.endpoints r.fst r.snd).1 ≠
        σ (Physlib.CondensedMatter.BiroliMezard.endpoints r.fst r.snd).2 ∧
      ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
        Physlib.CondensedMatter.BiroliMezard.allowedAt
            (σ ∘
              ⇑(Equiv.swap (Physlib.CondensedMatter.BiroliMezard.endpoints r.fst r.snd).1
                  (Physlib.CondensedMatter.BiroliMezard.endpoints r.fst r.snd).2))
            x =
          true
'Physlib.CondensedMatter.BiroliMezard.Cache.accepted_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.replay_rebuild : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (q : ℕ) (s : Physlib.CondensedMatter.BiroliMezard.Cache.LegalTags L q)
      (rs : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L)),
      List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.packedAttempt
          (Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q ↑s) rs =
        Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q
          ↑(List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.referenceAttempt s rs)
'Physlib.CondensedMatter.BiroliMezard.Cache.replay_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.replay_unpack : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (q : ℕ) (s : Physlib.CondensedMatter.BiroliMezard.Cache.LegalTags L q)
      (sites : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
      sites.Nodup →
        (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), x ∈ sites) →
          ∀ (rs : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L)),
            List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.packedAttempt
                (Physlib.CondensedMatter.BiroliMezard.Cache.unpack q (↑s) sites) rs =
              Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q
                ↑(List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.referenceAttempt s rs)
'Physlib.CondensedMatter.BiroliMezard.Cache.replay_unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.BiroliMezard.Cache.replay_tag_count : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (q : ℕ) (s : Physlib.CondensedMatter.BiroliMezard.Cache.LegalTags L q)
      (rs : List (Physlib.CondensedMatter.BiroliMezard.Cache.Raw L)) (tag : ℕ),
      Physlib.CondensedMatter.FixedInventory.count
          (List.foldl Physlib.CondensedMatter.BiroliMezard.Cache.packedAttempt
              (Physlib.CondensedMatter.BiroliMezard.Cache.rebuild q ↑s) rs).labels
          tag =
        Physlib.CondensedMatter.FixedInventory.count (↑s) tag
'Physlib.CondensedMatter.BiroliMezard.Cache.replay_tag_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.EdwardsAnderson`

Source SHA-256 `2d713c6279b32e36be89b9240fa242f543d2386168177279927dc47d66d4e210`; 2 declarations.

```text
@Physlib.CondensedMatter.EdwardsAnderson.energy_globalReversal : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  (Physlib.CondensedMatter.EdwardsAnderson.energy J fun x => !σ x) = Physlib.CondensedMatter.EdwardsAnderson.energy J σ
'Physlib.CondensedMatter.EdwardsAnderson.energy_globalReversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.μProd_singleton : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T).real {σ} =
    Real.exp (-↑(Temperature.β kB T) * ↑(Physlib.CondensedMatter.EdwardsAnderson.energy J σ)) /
      ∑ τ, Real.exp (-↑(Temperature.β kB T) * ↑(Physlib.CondensedMatter.EdwardsAnderson.energy J τ))
'Physlib.CondensedMatter.EdwardsAnderson.μProd_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.EdwardsAndersonExchange`

Source SHA-256 `7858b62719d74e7ba17c170103a38a885303c1b98473656672fbb493830aae9b`; 12 declarations.

```text
Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_length : ∀ (K sweep : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.exchangePairs K sweep).length = (K - sweep % 2) / 2
'Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_length' depends on axioms: [propext, Quot.sound]
Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_length_odd : ∀ (n sweep : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.exchangePairs (2 * n + 1) sweep).length = n
'Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_length_odd' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_two_odd : ∀ {sweep : ℕ},
  sweep % 2 = 1 → Physlib.CondensedMatter.EdwardsAnderson.exchangePairs 2 sweep = []
'Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_two_odd' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.mem_exchangePairs_iff : ∀ {K sweep : ℕ} (a b : Fin K),
  (a, b) ∈ Physlib.CondensedMatter.EdwardsAnderson.exchangePairs K sweep ↔ ↑a + 1 = ↑b ∧ ↑a % 2 = sweep % 2
'Physlib.CondensedMatter.EdwardsAnderson.mem_exchangePairs_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_upper_iff : ∀ {K sweep : ℕ} (t : Fin K),
  (∃ a, (a, t) ∈ Physlib.CondensedMatter.EdwardsAnderson.exchangePairs K sweep) ↔ 0 < ↑t ∧ ↑t - 1 &&& 1 = sweep &&& 1
'Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_upper_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_separated : ∀ (K sweep : ℕ),
  List.Pairwise (fun e f => e.2 < f.1) (Physlib.CondensedMatter.EdwardsAnderson.exchangePairs K sweep)
'Physlib.CondensedMatter.EdwardsAnderson.exchangePairs_separated' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangePrefix_inputs : ∀ {K sweep : ℕ} {S : Type u_1}
  (test : Fin K × Fin K → S → S → Bool) (x : Fin K → S) {pre post : List (Fin K × Fin K)} {a b : Fin K},
  Physlib.CondensedMatter.EdwardsAnderson.exchangePairs K sweep = pre ++ (a, b) :: post →
    have y := List.foldl (Physlib.CondensedMatter.EdwardsAnderson.applyExchangeTest test) x pre;
    y a = x a ∧ y b = x b
'Physlib.CondensedMatter.EdwardsAnderson.exchangePrefix_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolExchangePhase : ∀ {K L : ℕ}
  [inst : NeZero L] (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant)
  (T : Fin K → Temperature) (sweep : ℕ),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.EdwardsAnderson.exchangePhase J kB T sweep)
'Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolExchangePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangePhase_invariant : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (sweep : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.exchangePhase J kB T sweep).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) kB T)
'Physlib.CondensedMatter.EdwardsAnderson.exchangePhase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangeRun_eq_sequence : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (start n : ℕ),
  Physlib.CondensedMatter.EdwardsAnderson.exchangeRun J kB T start n =
    ProbabilityTheory.Kernel.sequence (Physlib.CondensedMatter.EdwardsAnderson.exchangePhase J kB T)
      (List.range' start n)
'Physlib.CondensedMatter.EdwardsAnderson.exchangeRun_eq_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolExchangeRun : ∀ {K L : ℕ}
  [inst : NeZero L] (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant)
  (T : Fin K → Temperature) (start n : ℕ),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.EdwardsAnderson.exchangeRun J kB T start n)
'Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolExchangeRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.exchangeRun_invariant : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (start n : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.exchangeRun J kB T start n).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) kB T)
'Physlib.CondensedMatter.EdwardsAnderson.exchangeRun_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.EdwardsAndersonFlip`

Source SHA-256 `a4d113952ea0c20fab8ed219a703d823e00738a28ba0e2a113c437e99de05a0f`; 3 declarations.

```text
@Physlib.CondensedMatter.EdwardsAnderson.flip_flip : ∀ {L : ℕ} (i : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  Physlib.CondensedMatter.EdwardsAnderson.flip i (Physlib.CondensedMatter.EdwardsAnderson.flip i σ) = σ
'Physlib.CondensedMatter.EdwardsAnderson.flip_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.energy_flip_sub : ∀ {L : ℕ}
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool) (i : Physlib.CondensedMatter.PeriodicCubic.Site L)
  [inst : NeZero L],
  2 ≤ L →
    Physlib.CondensedMatter.EdwardsAnderson.energy J (Physlib.CondensedMatter.EdwardsAnderson.flip i σ) -
        Physlib.CondensedMatter.EdwardsAnderson.energy J σ =
      2 * Physlib.CondensedMatter.EdwardsAnderson.sign (σ i) * Physlib.CondensedMatter.EdwardsAnderson.localField J σ i
'Physlib.CondensedMatter.EdwardsAnderson.energy_flip_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.energy_flip_sub_eq_unsatisfied : ∀ {L : ℕ}
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool) (i : Physlib.CondensedMatter.PeriodicCubic.Site L)
  [inst : NeZero L],
  2 ≤ L →
    Physlib.CondensedMatter.EdwardsAnderson.energy J (Physlib.CondensedMatter.EdwardsAnderson.flip i σ) -
        Physlib.CondensedMatter.EdwardsAnderson.energy J σ =
      12 - 4 * ↑(Physlib.CondensedMatter.EdwardsAnderson.incidentUnsatisfied J σ i)
'Physlib.CondensedMatter.EdwardsAnderson.energy_flip_sub_eq_unsatisfied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.EdwardsAndersonLadder`

Source SHA-256 `b5d22e2a0c119a32d4ff2c7c00c24d2286eea56bc943f9ef8abd94d6a17367fa`; 4 declarations.

```text
@Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolSlotSweeps : ∀ {K L : ℕ}
  [inst : NeZero L] (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant)
  (T : Fin K → Temperature) (hL : 2 ∣ L),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.EdwardsAnderson.slotSweeps J kB T hL)
'Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallFinForallSiteBoolSlotSweeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.slotSweeps_invariant : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (hL : 2 ∣ L),
  (Physlib.CondensedMatter.EdwardsAnderson.slotSweeps J kB T hL).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) kB T)
'Physlib.CondensedMatter.EdwardsAnderson.slotSweeps_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.ladderSweep_invariant : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (hL : 2 ∣ L) (sweep : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.ladderSweep J kB T hL sweep).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) kB T)
'Physlib.CondensedMatter.EdwardsAnderson.ladderSweep_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.ladderRun_invariant : ∀ {K L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Fin K → Temperature)
  (hL : 2 ∣ L) (start count : ℕ),
  (Physlib.CondensedMatter.EdwardsAnderson.ladderRun J kB T hL start count).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) kB T)
'Physlib.CondensedMatter.EdwardsAnderson.ladderRun_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.EdwardsAndersonSweep`

Source SHA-256 `ea6636839853e43f967832a875aa3591b9847acdf196f4f1d684fceca442b0a5`; 13 declarations.

```text
@Physlib.CondensedMatter.EdwardsAnderson.fixedSite_invariant : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (i : Physlib.CondensedMatter.PeriodicCubic.Site L),
  (Physlib.CondensedMatter.EdwardsAnderson.fixedSite J kB T i).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T)
'Physlib.CondensedMatter.EdwardsAnderson.fixedSite_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.randomSite_invariant : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.EdwardsAnderson.randomSite J kB T).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T)
'Physlib.CondensedMatter.EdwardsAnderson.randomSite_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.fixedSite_apply : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (i : Physlib.CondensedMatter.PeriodicCubic.Site L) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
  (Physlib.CondensedMatter.EdwardsAnderson.fixedSite J kB T i) σ =
    Physlib.CondensedMatter.EdwardsAnderson.flipProbability J kB T σ i •
        MeasureTheory.Measure.dirac (Physlib.CondensedMatter.EdwardsAnderson.flip i σ) +
      (1 - Physlib.CondensedMatter.EdwardsAnderson.flipProbability J kB T σ i) • MeasureTheory.Measure.dirac σ
'Physlib.CondensedMatter.EdwardsAnderson.fixedSite_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.checkerColor_posStep : ∀ {L : ℕ} (hL : 2 ∣ L)
  (i : Physlib.CondensedMatter.PeriodicCubic.Site L) (d : Fin 3),
  Physlib.CondensedMatter.EdwardsAnderson.checkerColor hL (Physlib.CondensedMatter.PeriodicCubic.posStep i d) =
    Physlib.CondensedMatter.EdwardsAnderson.checkerColor hL i + 1
'Physlib.CondensedMatter.EdwardsAnderson.checkerColor_posStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.flipProbability_eq_local : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool) (i : Physlib.CondensedMatter.PeriodicCubic.Site L),
  2 ≤ L →
    Physlib.CondensedMatter.EdwardsAnderson.flipProbability J kB T σ i =
      min 1
        (ENNReal.ofReal
          (Real.exp
            (-↑(Temperature.β kB T) *
              ↑(2 * Physlib.CondensedMatter.EdwardsAnderson.sign (σ i) *
                  Physlib.CondensedMatter.EdwardsAnderson.localField J σ i))))
'Physlib.CondensedMatter.EdwardsAnderson.flipProbability_eq_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.flipProbability_flip_of_color : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (hL : 2 ∣ L) {i j : Physlib.CondensedMatter.PeriodicCubic.Site L},
  j ≠ i →
    Physlib.CondensedMatter.EdwardsAnderson.checkerColor hL j =
        Physlib.CondensedMatter.EdwardsAnderson.checkerColor hL i →
      ∀ (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool),
        Physlib.CondensedMatter.EdwardsAnderson.flipProbability J kB T
            (Physlib.CondensedMatter.EdwardsAnderson.flip i σ) j =
          Physlib.CondensedMatter.EdwardsAnderson.flipProbability J kB T σ j
'Physlib.CondensedMatter.EdwardsAnderson.flipProbability_flip_of_color' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.instIsProbabilityMeasureBoolSpinLaw : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (s : Finset (Physlib.CondensedMatter.PeriodicCubic.Site L)) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Bool)
  (i : Physlib.CondensedMatter.PeriodicCubic.Site L),
  MeasureTheory.IsProbabilityMeasure (Physlib.CondensedMatter.EdwardsAnderson.spinLaw J kB T s σ i)
'Physlib.CondensedMatter.EdwardsAnderson.instIsProbabilityMeasureBoolSpinLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallSiteBoolParallelUpdate : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (s : Finset (Physlib.CondensedMatter.PeriodicCubic.Site L)),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.EdwardsAnderson.parallelUpdate J kB T s)
'Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallSiteBoolParallelUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallSiteBoolSiteSequence : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (l : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
  ProbabilityTheory.IsMarkovKernel (Physlib.CondensedMatter.EdwardsAnderson.siteSequence J kB T l)
'Physlib.CondensedMatter.EdwardsAnderson.instIsMarkovKernelForallSiteBoolSiteSequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.siteSequence_invariant : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (l : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
  (Physlib.CondensedMatter.EdwardsAnderson.siteSequence J kB T l).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T)
'Physlib.CondensedMatter.EdwardsAnderson.siteSequence_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.sequence_eq_parallel : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (hL : 2 ∣ L) (c : ZMod 2) (l : List (Physlib.CondensedMatter.PeriodicCubic.Site L)),
  l.Nodup →
    (∀ j ∈ l, Physlib.CondensedMatter.EdwardsAnderson.checkerColor hL j = c) →
      Physlib.CondensedMatter.EdwardsAnderson.siteSequence J kB T l =
        Physlib.CondensedMatter.EdwardsAnderson.parallelUpdate J kB T l.toFinset
'Physlib.CondensedMatter.EdwardsAnderson.sequence_eq_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.colorHalf_invariant : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (hL : 2 ∣ L) (c : ZMod 2),
  (Physlib.CondensedMatter.EdwardsAnderson.colorHalf J kB T hL c).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T)
'Physlib.CondensedMatter.EdwardsAnderson.colorHalf_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.EdwardsAnderson.checkerboardSweep_invariant : ∀ {L : ℕ} [inst : NeZero L]
  (J : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 → Bool) (kB : BoltzmannConstant) (T : Temperature)
  (hL : 2 ∣ L),
  (Physlib.CondensedMatter.EdwardsAnderson.checkerboardSweep J kB T hL).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.EdwardsAnderson.ensemble J) T)
'Physlib.CondensedMatter.EdwardsAnderson.checkerboardSweep_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.FixedInventory`

Source SHA-256 `ff42670eb78f7bcf8affffeb1021bbb49ae3f6fb61d21b6bace8979e79a6bc5f`; 5 declarations.

```text
@Physlib.CondensedMatter.FixedInventory.count_comp_equiv : ∀ {S : Type u_1} {A : Type u_2} [inst : Fintype S]
  [inst_1 : DecidableEq A] (σ : S → A) (e : S ≃ S) (a : A),
  Physlib.CondensedMatter.FixedInventory.count (σ ∘ ⇑e) a = Physlib.CondensedMatter.FixedInventory.count σ a
'Physlib.CondensedMatter.FixedInventory.count_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.FixedInventory.swap_swap : ∀ {S : Type u_1} {A : Type u_2} [inst : Fintype S]
  [inst_1 : DecidableEq A] {n : A → ℕ} [inst_2 : DecidableEq S] (x y : S)
  (σ : Physlib.CondensedMatter.FixedInventory.State S n),
  Physlib.CondensedMatter.FixedInventory.swap x y (Physlib.CondensedMatter.FixedInventory.swap x y σ) = σ
'Physlib.CondensedMatter.FixedInventory.swap_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.FixedInventory.card_eq : ∀ {S : Type u_1} {A : Type u_2} [inst : Fintype S]
  [inst_1 : DecidableEq A] {n : A → ℕ} (σ : Physlib.CondensedMatter.FixedInventory.State S n) (a : A),
  Fintype.card { x // ↑σ x = a } = n a
'Physlib.CondensedMatter.FixedInventory.card_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.FixedInventory.card_ne : ∀ {S : Type u_1} {A : Type u_2} [inst : Fintype S]
  [inst_1 : DecidableEq A] {n : A → ℕ} (σ : Physlib.CondensedMatter.FixedInventory.State S n) (a : A),
  Fintype.card { x // ↑σ x ≠ a } = Fintype.card S - n a
'Physlib.CondensedMatter.FixedInventory.card_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.FixedInventory.card_unlike : ∀ {S : Type u_1} {A : Type u_2} [inst : Fintype S]
  [inst_1 : DecidableEq A] {n : A → ℕ} [inst_2 : Fintype A] (σ : Physlib.CondensedMatter.FixedInventory.State S n),
  Fintype.card { p // ↑σ p.1 ≠ ↑σ p.2 } = Fintype.card S ^ 2 - ∑ a, n a ^ 2
'Physlib.CondensedMatter.FixedInventory.card_unlike' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushima`

Source SHA-256 `4534999ada366c4103b0a9b5585dc33399f9994fac7f7091ef5c9e7566652889`; 3 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.mem_neighbors_comm : ∀ {L : ℕ}
  {x y : Physlib.CondensedMatter.PeriodicCubic.Site L},
  x ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors y ↔
    y ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors x
'Physlib.CondensedMatter.NishikawaHukushima.mem_neighbors_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.siteEnergy_swap_of_notMem : ∀ {L : ℕ}
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) {a b x : Physlib.CondensedMatter.PeriodicCubic.Site L},
  x ∉ Physlib.CondensedMatter.NishikawaHukushima.affected a b →
    Physlib.CondensedMatter.NishikawaHukushima.siteEnergy (σ ∘ ⇑(Equiv.swap a b)) x =
      Physlib.CondensedMatter.NishikawaHukushima.siteEnergy σ x
'Physlib.CondensedMatter.NishikawaHukushima.siteEnergy_swap_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.energy_swap_sub : ∀ {L : ℕ} [inst : NeZero L]
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.energy (σ ∘ ⇑(Equiv.swap a b)) -
      Physlib.CondensedMatter.NishikawaHukushima.energy σ =
    Physlib.CondensedMatter.NishikawaHukushima.affectedDelta σ a b
'Physlib.CondensedMatter.NishikawaHukushima.energy_swap_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCache`

Source SHA-256 `85f7097fdef1164e825107f74794a571e283c16504614b4bbdce9a5939813ead`; 4 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.coordination_exchange : ∀ {L : ℕ}
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  σ a ≠ 0 →
    σ b ≠ 0 →
      ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
        Physlib.CondensedMatter.NishikawaHukushima.coordination (σ ∘ ⇑(Equiv.swap a b)) x =
          Physlib.CondensedMatter.NishikawaHukushima.coordination σ x
'Physlib.CondensedMatter.NishikawaHukushima.coordination_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.energy_exchange_sub : ∀ {L : ℕ} [inst : NeZero L]
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  σ a ≠ 0 →
    σ b ≠ 0 →
      Physlib.CondensedMatter.NishikawaHukushima.energy (σ ∘ ⇑(Equiv.swap a b)) -
          Physlib.CondensedMatter.NishikawaHukushima.energy σ =
        Physlib.CondensedMatter.NishikawaHukushima.ownEnergy (σ b)
                (Physlib.CondensedMatter.NishikawaHukushima.coordination σ a) +
              Physlib.CondensedMatter.NishikawaHukushima.ownEnergy (σ a)
                (Physlib.CondensedMatter.NishikawaHukushima.coordination σ b) -
            Physlib.CondensedMatter.NishikawaHukushima.siteEnergy σ a -
          Physlib.CondensedMatter.NishikawaHukushima.siteEnergy σ b
'Physlib.CondensedMatter.NishikawaHukushima.energy_exchange_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.energy_hop_sub : ∀ {L : ℕ} [inst : NeZero L]
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3),
  4 ≤ L →
    ∀ {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
      σ a ≠ 0 →
        σ b = 0 →
          Physlib.CondensedMatter.NishikawaHukushima.energy (σ ∘ ⇑(Equiv.swap a b)) -
              Physlib.CondensedMatter.NishikawaHukushima.energy σ =
            Physlib.CondensedMatter.NishikawaHukushima.cachedHopDelta σ a b
'Physlib.CondensedMatter.NishikawaHukushima.energy_hop_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.cachedSwapDelta_eq_affectedDelta : ∀ {L : ℕ} [NeZero L]
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3),
  4 ≤ L →
    ∀ (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Physlib.CondensedMatter.NishikawaHukushima.cachedSwapDelta σ a b =
        Physlib.CondensedMatter.NishikawaHukushima.affectedDelta σ a b
'Physlib.CondensedMatter.NishikawaHukushima.cachedSwapDelta_eq_affectedDelta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaCommit`

Source SHA-256 `9d0c87aafab71612a7a69dfde5d8bf9e47ba5d035c1c426ed7cc3a04e1308d20`; 1 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.commitWords_rebuild : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  a ≠ b →
    Physlib.CondensedMatter.NishikawaHukushima.commitWords K
        (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ) a b =
      Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K (σ ∘ ⇑(Equiv.swap a b))
'Physlib.CondensedMatter.NishikawaHukushima.commitWords_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaInPlace`

Source SHA-256 `b4b484de3fe8fc47448430d4429d78d63fe1029dfad3edbbc4987aaad62326e2`; 2 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.commitInPlace_eq : ∀ {L : ℕ} (K : Bool)
  (w : Physlib.CondensedMatter.PeriodicCubic.Site L → Physlib.CondensedMatter.NishikawaHukushima.PackedWord)
  {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  a ≠ b →
    Physlib.CondensedMatter.NishikawaHukushima.commitInPlace K w a b =
      Physlib.CondensedMatter.NishikawaHukushima.commitWords K w a b
'Physlib.CondensedMatter.NishikawaHukushima.commitInPlace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.commitInPlace_rebuild : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  a ≠ b →
    Physlib.CondensedMatter.NishikawaHukushima.commitInPlace K
        (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ) a b =
      Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K (σ ∘ ⇑(Equiv.swap a b))
'Physlib.CondensedMatter.NishikawaHukushima.commitInPlace_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaMoves`

Source SHA-256 `d5ada36adabd6df7566bd4bf87716b68ad1931d42715e2679de80c692f9705d2`; 11 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.nonlocalMove_involutive : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 3 → ℕ}
  (p : Physlib.CondensedMatter.PeriodicCubic.Site L × Physlib.CondensedMatter.PeriodicCubic.Site L),
  Function.Involutive (Physlib.CondensedMatter.NishikawaHukushima.nonlocalMove p)
'Physlib.CondensedMatter.NishikawaHukushima.nonlocalMove_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.localMove_involutive : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 3 → ℕ}
  (p : Physlib.CondensedMatter.PeriodicCubic.Site L × Fin 3 × Bool),
  Function.Involutive (Physlib.CondensedMatter.NishikawaHukushima.localMove p)
'Physlib.CondensedMatter.NishikawaHukushima.localMove_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.swap_eq_of_species_eq : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 3 → ℕ}
  (σ : Physlib.CondensedMatter.NishikawaHukushima.State L n) {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
  ↑σ a = ↑σ b → Physlib.CondensedMatter.FixedInventory.swap a b σ = σ
'Physlib.CondensedMatter.NishikawaHukushima.swap_eq_of_species_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.local_proposal_mass : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 3 → ℕ}
  (σ τ : Physlib.CondensedMatter.NishikawaHukushima.State L n),
  ((ProbabilityTheory.UniformProposal.kernel Physlib.CondensedMatter.NishikawaHukushima.localMove) σ) {τ} =
    ↑{p | Physlib.CondensedMatter.NishikawaHukushima.localMove p σ = τ}.card / (↑L ^ 3 * 6)
'Physlib.CondensedMatter.NishikawaHukushima.local_proposal_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.nonlocal_proposal_mass : ∀ {L : ℕ} [inst : NeZero L] {n : Fin 3 → ℕ}
  (σ τ : Physlib.CondensedMatter.NishikawaHukushima.State L n),
  ((ProbabilityTheory.UniformProposal.kernel Physlib.CondensedMatter.NishikawaHukushima.nonlocalMove) σ) {τ} =
    ↑{p | Physlib.CondensedMatter.NishikawaHukushima.nonlocalMove p σ = τ}.card / (↑L ^ 3) ^ 2
'Physlib.CondensedMatter.NishikawaHukushima.nonlocal_proposal_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.swap_acceptance : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature)
  (σ : Physlib.CondensedMatter.NishikawaHukushima.State L n) (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
  ProbabilityTheory.Metropolis.acceptance
      (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T) σ
      (Physlib.CondensedMatter.FixedInventory.swap a b σ) =
    min 1
      (ENNReal.ofReal
        (Real.exp (-↑(Temperature.β kB T) * ↑(Physlib.CondensedMatter.NishikawaHukushima.affectedDelta (↑σ) a b))))
'Physlib.CondensedMatter.NishikawaHukushima.swap_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.local_invariant : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.NishikawaHukushima.localAttempt L n kB T).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T)
'Physlib.CondensedMatter.NishikawaHukushima.local_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.nonlocal_invariant : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.NishikawaHukushima.nonlocalAttempt L n kB T).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T)
'Physlib.CondensedMatter.NishikawaHukushima.nonlocal_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.local_sweep_invariant : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.NishikawaHukushima.localAttempt L n kB T ^ L ^ 3).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T)
'Physlib.CondensedMatter.NishikawaHukushima.local_sweep_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.nonlocal_sweep_invariant : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature),
  (Physlib.CondensedMatter.NishikawaHukushima.nonlocalAttempt L n kB T ^ L ^ 3).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T)
'Physlib.CondensedMatter.NishikawaHukushima.nonlocal_sweep_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.both_sweeps_invariant : ∀ (L : ℕ) [inst : NeZero L] (n : Fin 3 → ℕ)
  [Nonempty (Physlib.CondensedMatter.NishikawaHukushima.State L n)] (kB : BoltzmannConstant) (T : Temperature),
  ((Physlib.CondensedMatter.NishikawaHukushima.localAttempt L n kB T ^ L ^ 3).comp
        (Physlib.CondensedMatter.NishikawaHukushima.nonlocalAttempt L n kB T ^ L ^ 3)).Invariant
    (CanonicalEnsemble.μProd kB (Physlib.CondensedMatter.NishikawaHukushima.ensemble L n) T)
'Physlib.CondensedMatter.NishikawaHukushima.both_sweeps_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaNearPair`

Source SHA-256 `411e68bf877444fb5d587cf67618b167be3f914d9723de534ff7ca993f7b32b1`; 3 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.wrappedL1_eq_one_of_adjacent : ∀ {L : ℕ} [NeZero L],
  2 ≤ L →
    ∀ {a b : Physlib.CondensedMatter.PeriodicCubic.Site L},
      b ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors a →
        Physlib.CondensedMatter.NishikawaHukushima.wrappedL1 a b = 1
'Physlib.CondensedMatter.NishikawaHukushima.wrappedL1_eq_one_of_adjacent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wrappedL1_le_two_of_common : ∀ {L : ℕ} [NeZero L],
  2 ≤ L →
    ∀ {a b x : Physlib.CondensedMatter.PeriodicCubic.Site L},
      x ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors a →
        x ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors b →
          Physlib.CondensedMatter.NishikawaHukushima.wrappedL1 a b ≤ 2
'Physlib.CondensedMatter.NishikawaHukushima.wrappedL1_le_two_of_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.guardedSwapDelta_eq_affectedDelta : ∀ {L : ℕ} [NeZero L],
  4 ≤ L →
    ∀ (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (isLocal : Bool)
      (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
      (isLocal = true → b ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors a) →
        Physlib.CondensedMatter.NishikawaHukushima.guardedSwapDelta σ isLocal a b =
          Physlib.CondensedMatter.NishikawaHukushima.affectedDelta σ a b
'Physlib.CondensedMatter.NishikawaHukushima.guardedSwapDelta_eq_affectedDelta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaOwners`

Source SHA-256 `e529a93d07761f38eba02006050d2ad8b0d1157d4fa01088518d4468acd30cdc`; 12 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.Owner.net_add : ∀ {L : ℕ}
  (qs : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ)) (p : Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ)
  (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.Owner.net (Physlib.CondensedMatter.NishikawaHukushima.Owner.add qs p) x =
    Physlib.CondensedMatter.NishikawaHukushima.Owner.net qs x + if p.1 = x then p.2 else 0
'Physlib.CondensedMatter.NishikawaHukushima.Owner.net_add' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.net_eq_zero_of_notMem : ∀ {L : ℕ}
  (rows : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ)),
  ∀ x ∉ List.map Prod.fst rows, Physlib.CondensedMatter.NishikawaHukushima.Owner.net rows x = 0
'Physlib.CondensedMatter.NishikawaHukushima.Owner.net_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.entry_net : ∀ {L : ℕ}
  (rows : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ))
  (p : Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ),
  (List.map Prod.fst rows).Nodup → p ∈ rows → p.2 = Physlib.CondensedMatter.NishikawaHukushima.Owner.net rows p.1
'Physlib.CondensedMatter.NishikawaHukushima.Owner.entry_net' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.gather_nodup : ∀ {L : ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) (dn : ℤ),
  (List.map Prod.fst (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn)).Nodup
'Physlib.CondensedMatter.NishikawaHukushima.Owner.gather_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.gather_length_le : ∀ {L : ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) (dn : ℤ),
  (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn).length ≤ 14
'Physlib.CondensedMatter.NishikawaHukushima.Owner.gather_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.mem_gather_left : ∀ {L : ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) (dn : ℤ),
  a ∈ List.map Prod.fst (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn)
'Physlib.CondensedMatter.NishikawaHukushima.Owner.mem_gather_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.mem_gather_right : ∀ {L : ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) (dn : ℤ),
  b ∈ List.map Prod.fst (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn)
'Physlib.CondensedMatter.NishikawaHukushima.Owner.mem_gather_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.dn_eq_net : ∀ {L : ℕ}
  {a b : Physlib.CondensedMatter.PeriodicCubic.Site L} {dn : ℤ} {p : Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ},
  p ∈ Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn →
    p.2 =
      Physlib.CondensedMatter.NishikawaHukushima.Owner.net
        (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn) p.1
'Physlib.CondensedMatter.NishikawaHukushima.Owner.dn_eq_net' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.net_gather : ∀ {L : ℕ}
  (a b : Physlib.CondensedMatter.PeriodicCubic.Site L) (dn : ℤ) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.Owner.net (Physlib.CondensedMatter.NishikawaHukushima.Owner.gather a b dn)
      x =
    ∑ v,
      ((if Physlib.CondensedMatter.PeriodicCubic.signedStep x v = a then dn else 0) +
        if Physlib.CondensedMatter.PeriodicCubic.signedStep x v = b then -dn else 0)
'Physlib.CondensedMatter.NishikawaHukushima.Owner.net_gather' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter_perm : ∀ {L : ℕ}
  {ps qs : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ)},
  ps.Perm qs →
    ∀ (dq : Physlib.CondensedMatter.PeriodicCubic.Site L → ℤ → ℤ) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter ps dq x =
        Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter qs dq x
'Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter_perm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.net_map_eq : ∀ {L : ℕ}
  (rows : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ))
  (dq : Physlib.CondensedMatter.PeriodicCubic.Site L → ℤ → ℤ) (f : Physlib.CondensedMatter.PeriodicCubic.Site L → ℤ),
  (List.map Prod.fst rows).Nodup →
    (∀ p ∈ rows, dq p.1 p.2 = f p.1) →
      (∀ y ∉ List.map Prod.fst rows, f y = 0) →
        ∀ (y : Physlib.CondensedMatter.PeriodicCubic.Site L),
          Physlib.CondensedMatter.NishikawaHukushima.Owner.net (List.map (fun p => (p.1, dq p.1 p.2)) rows) y = f y
'Physlib.CondensedMatter.NishikawaHukushima.Owner.net_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter_eq : ∀ {L : ℕ}
  (rows : List (Physlib.CondensedMatter.PeriodicCubic.Site L × ℤ))
  (dq : Physlib.CondensedMatter.PeriodicCubic.Site L → ℤ → ℤ) (f : Physlib.CondensedMatter.PeriodicCubic.Site L → ℤ),
  (List.map Prod.fst rows).Nodup →
    (∀ p ∈ rows, dq p.1 p.2 = f p.1) →
      (∀ y ∉ List.map Prod.fst rows, f y = 0) →
        ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
          Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter rows dq x =
            ∑ v, f (Physlib.CondensedMatter.PeriodicCubic.signedStep x v)
'Physlib.CondensedMatter.NishikawaHukushima.Owner.scatter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaPacked`

Source SHA-256 `42166371be2ab8941cc87bf322c268262f1c22ae684f65e2531cd8f5ed610f66`; 19 declarations.

```text
Physlib.CondensedMatter.NishikawaHukushima.packWord_add : ∀ (K : Bool) (t u : Fin 3) (m n S T : ℤ),
  Physlib.CondensedMatter.NishikawaHukushima.packWord K t m S +
      ↑(↑↑u + 4 * n - (↑↑t + 4 * m) +
          32 *
            (T - S +
              if K = true then
                Physlib.CondensedMatter.NishikawaHukushima.cacheBase u n -
                  Physlib.CondensedMatter.NishikawaHukushima.cacheBase t m
              else 0)) =
    Physlib.CondensedMatter.NishikawaHukushima.packWord K u n T
'Physlib.CondensedMatter.NishikawaHukushima.packWord_add' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.coordination_bounds : ∀ {L : ℕ}
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  0 ≤ Physlib.CondensedMatter.NishikawaHukushima.coordination σ x ∧
    Physlib.CondensedMatter.NishikawaHukushima.coordination σ x ≤ 6
'Physlib.CondensedMatter.NishikawaHukushima.coordination_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.charge_bounds : ∀ (t : Fin 3) {m : ℤ},
  0 ≤ m ∧ m ≤ 6 →
    -5 ≤ Physlib.CondensedMatter.NishikawaHukushima.charge t m ∧
      Physlib.CondensedMatter.NishikawaHukushima.charge t m ≤ 3
'Physlib.CondensedMatter.NishikawaHukushima.charge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.cacheBase_bounds : ∀ (t : Fin 3) {m : ℤ},
  0 ≤ m ∧ m ≤ 6 →
    -15 ≤ Physlib.CondensedMatter.NishikawaHukushima.cacheBase t m ∧
      Physlib.CondensedMatter.NishikawaHukushima.cacheBase t m ≤ 21
'Physlib.CondensedMatter.NishikawaHukushima.cacheBase_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.shellCharge_bounds : ∀ {L : ℕ}
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  -30 ≤ Physlib.CondensedMatter.NishikawaHukushima.shellCharge σ x ∧
    Physlib.CondensedMatter.NishikawaHukushima.shellCharge σ x ≤ 18
'Physlib.CondensedMatter.NishikawaHukushima.shellCharge_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.upperField_bounds : ∀ (K : Bool) (t : Fin 3) {m S : ℤ},
  0 ≤ m ∧ m ≤ 6 →
    -30 ≤ S ∧ S ≤ 18 →
      (if K = true then 19 else 2) ≤ Physlib.CondensedMatter.NishikawaHukushima.upperField K t m S ∧
        Physlib.CondensedMatter.NishikawaHukushima.upperField K t m S ≤ if K = true then 103 else 50
'Physlib.CondensedMatter.NishikawaHukushima.upperField_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.wordFields_eq_bitwise : ∀ (K : Bool)
  (w : Physlib.CondensedMatter.NishikawaHukushima.PackedWord),
  Physlib.CondensedMatter.NishikawaHukushima.wordType w = ZMod.val w &&& 3 ∧
    Physlib.CondensedMatter.NishikawaHukushima.wordCount w = ↑(ZMod.val w >>> 2 &&& 7) ∧
      Physlib.CondensedMatter.NishikawaHukushima.wordCached K w = ↑(ZMod.val w >>> 5) - if K = true then 64 else 32
'Physlib.CondensedMatter.NishikawaHukushima.wordFields_eq_bitwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.packWord_val : ∀ (K : Bool) (t : Fin 3) {m S : ℤ},
  0 ≤ m ∧ m ≤ 6 →
    -30 ≤ S ∧ S ≤ 18 →
      ↑(ZMod.val (Physlib.CondensedMatter.NishikawaHukushima.packWord K t m S)) =
        ↑↑t + 4 * m + 32 * Physlib.CondensedMatter.NishikawaHukushima.upperField K t m S
'Physlib.CondensedMatter.NishikawaHukushima.packWord_val' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.packWord_fields : ∀ (K : Bool) (t : Fin 3) {m S : ℤ},
  0 ≤ m ∧ m ≤ 6 →
    -30 ≤ S ∧ S ≤ 18 →
      Physlib.CondensedMatter.NishikawaHukushima.wordType
            (Physlib.CondensedMatter.NishikawaHukushima.packWord K t m S) =
          ↑t ∧
        Physlib.CondensedMatter.NishikawaHukushima.wordCount
              (Physlib.CondensedMatter.NishikawaHukushima.packWord K t m S) =
            m ∧
          ↑(ZMod.val (Physlib.CondensedMatter.NishikawaHukushima.packWord K t m S) / 32) =
            Physlib.CondensedMatter.NishikawaHukushima.upperField K t m S
'Physlib.CondensedMatter.NishikawaHukushima.packWord_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.rebuildWord_bounds : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  (if K = true then 608 else 64) ≤ ZMod.val (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) ∧
    ZMod.val (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) ≤ if K = true then 3322 else 1626
'Physlib.CondensedMatter.NishikawaHukushima.rebuildWord_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wordType_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.wordType (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) =
    ↑(σ x)
'Physlib.CondensedMatter.NishikawaHukushima.wordType_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wordSpecies_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.wordSpecies
      (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) =
    σ x
'Physlib.CondensedMatter.NishikawaHukushima.wordSpecies_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wordCount_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.wordCount (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) =
    Physlib.CondensedMatter.NishikawaHukushima.coordination σ x
'Physlib.CondensedMatter.NishikawaHukushima.wordCount_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wordCached_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.wordCached K
      (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) =
    Physlib.CondensedMatter.NishikawaHukushima.shellCharge σ x +
      if K = true then
        Physlib.CondensedMatter.NishikawaHukushima.cacheBase (σ x)
          (Physlib.CondensedMatter.NishikawaHukushima.coordination σ x)
      else 0
'Physlib.CondensedMatter.NishikawaHukushima.wordCached_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.wordPotential_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
  Physlib.CondensedMatter.NishikawaHukushima.wordPotential K
      (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x) =
    Physlib.CondensedMatter.NishikawaHukushima.potential σ x
'Physlib.CondensedMatter.NishikawaHukushima.wordPotential_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.maskCount_eq_coordination : ∀ {L : ℕ}
  {σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3}
  {mask : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 × Bool → Bool},
  Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ mask →
    ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Physlib.CondensedMatter.NishikawaHukushima.maskCount (mask x) =
        Physlib.CondensedMatter.NishikawaHukushima.coordination σ x
'Physlib.CondensedMatter.NishikawaHukushima.maskCount_eq_coordination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.initWord_eq_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (mask : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 × Bool → Bool),
  Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ mask →
    Physlib.CondensedMatter.NishikawaHukushima.initWord K σ mask x =
      Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x
'Physlib.CondensedMatter.NishikawaHukushima.initWord_eq_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.maskCount_inputMask : ∀ (b : BitVec 8),
  Physlib.CondensedMatter.NishikawaHukushima.maskCount (Physlib.CondensedMatter.NishikawaHukushima.inputMask b) =
    ↑(b >>> 2).cpop.toNat
'Physlib.CondensedMatter.NishikawaHukushima.maskCount_inputMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.initByteWord_eq_rebuildWord : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
  (valid : ∀ (z : Physlib.CondensedMatter.PeriodicCubic.Site L), (bytes z).toNat % 4 < 3),
  (∀ (z : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Physlib.CondensedMatter.NishikawaHukushima.inputSpecies (bytes z) ⋯ = σ z) →
    (Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ fun z =>
        Physlib.CondensedMatter.NishikawaHukushima.inputMask (bytes z)) →
      Physlib.CondensedMatter.NishikawaHukushima.initByteWord K bytes valid x =
        Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x
'Physlib.CondensedMatter.NishikawaHukushima.initByteWord_eq_rebuildWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaSeedBytes`

Source SHA-256 `6dbee5ea16a602bd14de7fb463a667461fa44c511e38fc78a5c4cfcd40b95529`; 5 declarations.

```text
Physlib.CondensedMatter.NishikawaHukushima.seedPack_type : ∀ (b : BitVec 8) (bits : Fin 3 × Bool → Bool),
  (Physlib.CondensedMatter.NishikawaHukushima.seedPack b bits).toNat % 4 = b.toNat % 4
'Physlib.CondensedMatter.NishikawaHukushima.seedPack_type' depends on axioms: [propext, Classical.choice, Quot.sound]
Physlib.CondensedMatter.NishikawaHukushima.inputMask_seedPack : ∀ (b : BitVec 8) (bits : Fin 3 × Bool → Bool)
  (v : Fin 3 × Bool),
  Physlib.CondensedMatter.NishikawaHukushima.inputMask (Physlib.CondensedMatter.NishikawaHukushima.seedPack b bits) v =
    bits v
'Physlib.CondensedMatter.NishikawaHukushima.inputMask_seedPack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.seedByteWrite_type : ∀ {L : ℕ}
  (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
  (x y : Physlib.CondensedMatter.PeriodicCubic.Site L),
  (Physlib.CondensedMatter.NishikawaHukushima.seedByteWrite bytes x y).toNat % 4 = (bytes y).toNat % 4
'Physlib.CondensedMatter.NishikawaHukushima.seedByteWrite_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.seedBytePass_correct : ∀ {L : ℕ}
  (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
  (order : List (Physlib.CondensedMatter.PeriodicCubic.Site L))
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3),
  (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), (bytes x).toNat % 4 = ↑(σ x)) →
    (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), x ∈ order) →
      (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
          (Physlib.CondensedMatter.NishikawaHukushima.seedBytePass bytes order x).toNat % 4 = ↑(σ x)) ∧
        Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ fun x =>
          Physlib.CondensedMatter.NishikawaHukushima.inputMask
            (Physlib.CondensedMatter.NishikawaHukushima.seedBytePass bytes order x)
'Physlib.CondensedMatter.NishikawaHukushima.seedBytePass_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.initByteWord_seedBytePass : ∀ {L : ℕ} (K : Bool)
  (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
  (order : List (Physlib.CondensedMatter.PeriodicCubic.Site L))
  (types : ∀ (z : Physlib.CondensedMatter.PeriodicCubic.Site L), (bytes z).toNat % 4 = ↑(σ z))
  (covers : ∀ (z : Physlib.CondensedMatter.PeriodicCubic.Site L), z ∈ order),
  Physlib.CondensedMatter.NishikawaHukushima.initByteWord K
      (Physlib.CondensedMatter.NishikawaHukushima.seedBytePass bytes order) ⋯ x =
    Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ x
'Physlib.CondensedMatter.NishikawaHukushima.initByteWord_seedBytePass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaTrace`

Source SHA-256 `b58ceb6e63eab506bf072a1d3f693fdb42809a5aa704bb2fd7f3f50a2580acca`; 7 declarations.

```text
@Physlib.CondensedMatter.NishikawaHukushima.wordDelta_rebuild : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3) (localFlag : Bool)
      (a b : Physlib.CondensedMatter.PeriodicCubic.Site L),
      (localFlag = true → b ∈ Physlib.CondensedMatter.NishikawaHukushima.neighbors a) →
        Physlib.CondensedMatter.NishikawaHukushima.wordDelta K
            (Physlib.CondensedMatter.NishikawaHukushima.rebuildWord K σ) localFlag a b =
          Physlib.CondensedMatter.NishikawaHukushima.energy (σ ∘ ⇑(Equiv.swap a b)) -
            Physlib.CondensedMatter.NishikawaHukushima.energy σ
'Physlib.CondensedMatter.NishikawaHukushima.wordDelta_rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.packedAttempt_checkpoint : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3)
      (p : Physlib.CondensedMatter.NishikawaHukushima.Draw L),
      Physlib.CondensedMatter.NishikawaHukushima.packedAttempt K
          (Physlib.CondensedMatter.NishikawaHukushima.checkpoint K σ) p =
        Physlib.CondensedMatter.NishikawaHukushima.checkpoint K
          (Physlib.CondensedMatter.NishikawaHukushima.referenceAttempt σ p)
'Physlib.CondensedMatter.NishikawaHukushima.packedAttempt_checkpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.replay_rebuild : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3)
      (ps : List (Physlib.CondensedMatter.NishikawaHukushima.Draw L)),
      List.foldl (Physlib.CondensedMatter.NishikawaHukushima.packedAttempt K)
          (Physlib.CondensedMatter.NishikawaHukushima.checkpoint K σ) ps =
        Physlib.CondensedMatter.NishikawaHukushima.checkpoint K
          (List.foldl Physlib.CondensedMatter.NishikawaHukushima.referenceAttempt σ ps)
'Physlib.CondensedMatter.NishikawaHukushima.replay_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.replay_init : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3)
      (mask : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3 × Bool → Bool),
      Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ mask →
        ∀ (ps : List (Physlib.CondensedMatter.NishikawaHukushima.Draw L)),
          List.foldl (Physlib.CondensedMatter.NishikawaHukushima.packedAttempt K)
              (Physlib.CondensedMatter.NishikawaHukushima.initWord K σ mask,
                ∑ x,
                  Physlib.CondensedMatter.NishikawaHukushima.ownEnergy (σ x)
                    (Physlib.CondensedMatter.NishikawaHukushima.maskCount (mask x)))
              ps =
            Physlib.CondensedMatter.NishikawaHukushima.checkpoint K
              (List.foldl Physlib.CondensedMatter.NishikawaHukushima.referenceAttempt σ ps)
'Physlib.CondensedMatter.NishikawaHukushima.replay_init' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.replay_bytes : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3)
      (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
      (valid : ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), (bytes x).toNat % 4 < 3),
      (∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
          Physlib.CondensedMatter.NishikawaHukushima.inputSpecies (bytes x) ⋯ = σ x) →
        (Physlib.CondensedMatter.NishikawaHukushima.CorrectMask σ fun x =>
            Physlib.CondensedMatter.NishikawaHukushima.inputMask (bytes x)) →
          ∀ (ps : List (Physlib.CondensedMatter.NishikawaHukushima.Draw L)),
            List.foldl (Physlib.CondensedMatter.NishikawaHukushima.packedAttempt K)
                (Physlib.CondensedMatter.NishikawaHukushima.initByteWord K bytes valid,
                  ∑ x,
                    Physlib.CondensedMatter.NishikawaHukushima.ownEnergy
                      (Physlib.CondensedMatter.NishikawaHukushima.inputSpecies (bytes x) ⋯) ↑(bytes x >>> 2).cpop.toNat)
                ps =
              Physlib.CondensedMatter.NishikawaHukushima.checkpoint K
                (List.foldl Physlib.CondensedMatter.NishikawaHukushima.referenceAttempt σ ps)
'Physlib.CondensedMatter.NishikawaHukushima.replay_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.replay_seed : ∀ {L : ℕ} [inst : NeZero L],
  4 ≤ L →
    ∀ (K : Bool) (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3)
      (bytes : Physlib.CondensedMatter.PeriodicCubic.Site L → BitVec 8)
      (order : List (Physlib.CondensedMatter.PeriodicCubic.Site L))
      (types : ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), (bytes x).toNat % 4 = ↑(σ x))
      (covers : ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L), x ∈ order)
      (ps : List (Physlib.CondensedMatter.NishikawaHukushima.Draw L)),
      let b := Physlib.CondensedMatter.NishikawaHukushima.seedBytePass bytes order;
      have valid := ⋯;
      List.foldl (Physlib.CondensedMatter.NishikawaHukushima.packedAttempt K)
          (Physlib.CondensedMatter.NishikawaHukushima.initByteWord K b valid,
            ∑ x,
              Physlib.CondensedMatter.NishikawaHukushima.ownEnergy
                (Physlib.CondensedMatter.NishikawaHukushima.inputSpecies (b x) ⋯) ↑(b x >>> 2).cpop.toNat)
          ps =
        Physlib.CondensedMatter.NishikawaHukushima.checkpoint K
          (List.foldl Physlib.CondensedMatter.NishikawaHukushima.referenceAttempt σ ps)
'Physlib.CondensedMatter.NishikawaHukushima.replay_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.NishikawaHukushima.energy_driver_bounds : ∀ {L : ℕ} [inst : NeZero L],
  L ≤ 21 →
    ∀ (σ : Physlib.CondensedMatter.PeriodicCubic.Site L → Fin 3),
      0 ≤ Physlib.CondensedMatter.NishikawaHukushima.energy σ ∧
        Physlib.CondensedMatter.NishikawaHukushima.energy σ ≤ 231525
'Physlib.CondensedMatter.NishikawaHukushima.energy_driver_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.ParticleLabels`

Source SHA-256 `f36e333a06d6d5b257b70d88360c45c114eb3fd37967b0bea3b558748efdb816`; 2 declarations.

```text
@Physlib.CondensedMatter.ParticleLabels.card_labels : ∀ {S : Type} [inst : Fintype S] {n : Fin 4 → ℕ}
  [inst_1 : DecidableEq S] (σ : Physlib.CondensedMatter.FixedInventory.State S n),
  Fintype.card (Physlib.CondensedMatter.ParticleLabels.Labels σ) = ∏ a, (n a.succ).factorial
'Physlib.CondensedMatter.ParticleLabels.card_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.ParticleLabels.transport_apply : ∀ {S : Type} [inst : Fintype S] {n : Fin 4 → ℕ}
  [inst_1 : DecidableEq S] (x y : S) (σ : Physlib.CondensedMatter.FixedInventory.State S n)
  (ℓ : Physlib.CondensedMatter.ParticleLabels.Labels σ) (a : Fin 3)
  (z : { i // ↑(Physlib.CondensedMatter.FixedInventory.swap x y σ) i = a.succ }),
  ((Physlib.CondensedMatter.ParticleLabels.transport x y σ) ℓ a) z = (ℓ a) ⟨(Equiv.swap x y) ↑z, ⋯⟩
'Physlib.CondensedMatter.ParticleLabels.transport_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.PeriodicCubic`

Source SHA-256 `733747bec4aacdb4e78ee3e8a188cd7718994abef4c1a146596238be128850f3`; 4 declarations.

```text
@Physlib.CondensedMatter.PeriodicCubic.negStep_posStep : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (d : Fin 3), Physlib.CondensedMatter.PeriodicCubic.negStep (Physlib.CondensedMatter.PeriodicCubic.posStep x d) d = x
'Physlib.CondensedMatter.PeriodicCubic.negStep_posStep' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.posStep_negStep : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (d : Fin 3), Physlib.CondensedMatter.PeriodicCubic.posStep (Physlib.CondensedMatter.PeriodicCubic.negStep x d) d = x
'Physlib.CondensedMatter.PeriodicCubic.posStep_negStep' depends on axioms: [propext, Quot.sound]
Physlib.CondensedMatter.PeriodicCubic.card_bondIndex : ∀ (L : ℕ) [inst : NeZero L],
  Fintype.card (Physlib.CondensedMatter.PeriodicCubic.Site L × Fin 3) = L ^ 3 * 3
'Physlib.CondensedMatter.PeriodicCubic.card_bondIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.signedStep_injective : ∀ {L : ℕ},
  3 ≤ L →
    ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L),
      Function.Injective (Physlib.CondensedMatter.PeriodicCubic.signedStep x)
'Physlib.CondensedMatter.PeriodicCubic.signedStep_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.CondensedMatter.LatticeModels.PeriodicCubicShell`

Source SHA-256 `d6451b1c8b578011b5e2b042d3cfc0856aac32c812c56870cd91c26e6f820aab`; 4 declarations.

```text
@Physlib.CondensedMatter.PeriodicCubic.signedStep_reverse : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (v : Fin 3 × Bool),
  Physlib.CondensedMatter.PeriodicCubic.signedStep (Physlib.CondensedMatter.PeriodicCubic.signedStep x v) (v.1, !v.2) =
    x
'Physlib.CondensedMatter.PeriodicCubic.signedStep_reverse' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.signedStep_ne_self : ∀ {L : ℕ},
  2 ≤ L →
    ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L) (v : Fin 3 × Bool),
      Physlib.CondensedMatter.PeriodicCubic.signedStep x v ≠ x
'Physlib.CondensedMatter.PeriodicCubic.signedStep_ne_self' depends on axioms: [propext, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.sum_signedStep : ∀ {L : ℕ} (x : Physlib.CondensedMatter.PeriodicCubic.Site L)
  (v : Fin 3 × Bool),
  ∑ d, Physlib.CondensedMatter.PeriodicCubic.signedStep x v d = ∑ d, x d + ↑(if v.2 = true then 1 else -1)
'Physlib.CondensedMatter.PeriodicCubic.sum_signedStep' depends on axioms: [propext, Classical.choice, Quot.sound]
@Physlib.CondensedMatter.PeriodicCubic.signedStep_signedStep_ne : ∀ {L : ℕ},
  4 ≤ L →
    ∀ (x : Physlib.CondensedMatter.PeriodicCubic.Site L) (d e f : Fin 3 × Bool),
      Physlib.CondensedMatter.PeriodicCubic.signedStep (Physlib.CondensedMatter.PeriodicCubic.signedStep x d) f ≠
        Physlib.CondensedMatter.PeriodicCubic.signedStep x e
'Physlib.CondensedMatter.PeriodicCubic.signedStep_signedStep_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.Mathematics.ForMathlib.Kernel.FiniteReversible`

Source SHA-256 `5eac754c25bfdf7bdb11cd1eb5fcf767d4d496db54f135ee65f8ad7d35687d0f`; 6 declarations.

```text
@ProbabilityTheory.Kernel.isReversible_iff_singleton : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  {κ : ProbabilityTheory.Kernel α α} {μ : MeasureTheory.Measure α} [Fintype α] [MeasurableSingletonClass α],
  κ.IsReversible μ ↔ ∀ (x y : α), μ {x} * (κ x) {y} = μ {y} * (κ y) {x}
'ProbabilityTheory.Kernel.isReversible_iff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.invariant_of_finite_mixture : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  {κ : ProbabilityTheory.Kernel α α} {μ : MeasureTheory.Measure α} {ι : Type u_2} [inst_1 : Fintype ι]
  (p : ι → ENNReal),
  ∑ i, p i = 1 →
    ∀ (η : ι → ProbabilityTheory.Kernel α α),
      (∀ (i : ι), (η i).Invariant μ) → (∀ (x : α), κ x = ∑ i, p i • (η i) x) → κ.Invariant μ
'ProbabilityTheory.Kernel.invariant_of_finite_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.sequence_append : ∀ {α : Type u_1} [inst : MeasurableSpace α] {ι : Type u_2}
  (step : ι → ProbabilityTheory.Kernel α α) (xs ys : List ι),
  ProbabilityTheory.Kernel.sequence step (xs ++ ys) =
    (ProbabilityTheory.Kernel.sequence step ys).comp (ProbabilityTheory.Kernel.sequence step xs)
'ProbabilityTheory.Kernel.sequence_append' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.instIsMarkovKernelSequence : ∀ {α : Type u_1} [inst : MeasurableSpace α] {ι : Type u_2}
  (step : ι → ProbabilityTheory.Kernel α α) [∀ (i : ι), ProbabilityTheory.IsMarkovKernel (step i)] (xs : List ι),
  ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.sequence step xs)
'ProbabilityTheory.Kernel.instIsMarkovKernelSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.invariant_sequence : ∀ {α : Type u_1} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  {ι : Type u_2} (step : ι → ProbabilityTheory.Kernel α α),
  (∀ (i : ι), (step i).Invariant μ) → ∀ (xs : List ι), (ProbabilityTheory.Kernel.sequence step xs).Invariant μ
'ProbabilityTheory.Kernel.invariant_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Kernel.Invariant.pow : ∀ {α : Type u_1} [inst : MeasurableSpace α] {κ : ProbabilityTheory.Kernel α α}
  {μ : MeasureTheory.Measure α}, κ.Invariant μ → ∀ (k : ℕ), (κ ^ k).Invariant μ
'ProbabilityTheory.Kernel.Invariant.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.CanonicalEnsemble.DetailedBalance`

Source SHA-256 `2469df824c24021bb519e57c3e4acf327123dca78f19576919aa457b707e049b`; 2 declarations.

```text
@CanonicalEnsemble.isReversible_μProd_of_boltzmann_balance : ∀ {ι : Type} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace ι] [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (T : Temperature) {κ : ProbabilityTheory.Kernel ι ι},
  (∀ (i j : ι),
      ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy i)) * (κ i) {j} =
        ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy j)) * (κ j) {i}) →
    κ.IsReversible (CanonicalEnsemble.μProd kB 𝓒 T)
'CanonicalEnsemble.isReversible_μProd_of_boltzmann_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.invariant_μProd_of_boltzmann_balance : ∀ {ι : Type} [inst : Fintype ι] [Nonempty ι]
  [inst_2 : MeasurableSpace ι] [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (T : Temperature) {κ : ProbabilityTheory.Kernel ι ι} [ProbabilityTheory.IsMarkovKernel κ],
  (∀ (i j : ι),
      ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy i)) * (κ i) {j} =
        ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * 𝓒.energy j)) * (κ j) {i}) →
    κ.Invariant (CanonicalEnsemble.μProd kB 𝓒 T)
'CanonicalEnsemble.invariant_μProd_of_boltzmann_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.CanonicalEnsemble.Finite`

Source SHA-256 `7ceea7748cbc9604368d0bd5275c13c85f09cd57d15273acbe896e356b5da107`; 3 declarations.

```text
@CanonicalEnsemble.ofFiniteEnergy : {ι : Type} →
  [Fintype ι] → [inst : MeasurableSpace ι] → [MeasurableSingletonClass ι] → (ι → ℝ) → CanonicalEnsemble ι
'CanonicalEnsemble.ofFiniteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.instIsFiniteOfFiniteEnergy : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace ι]
  [inst_2 : MeasurableSingletonClass ι] (H : ι → ℝ), (CanonicalEnsemble.ofFiniteEnergy H).IsFinite
'CanonicalEnsemble.instIsFiniteOfFiniteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.μProd_zeroEnergy_singleton : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : MeasurableSpace ι]
  [inst_2 : MeasurableSingletonClass ι] (kB : BoltzmannConstant) (T : Temperature) (i : ι),
  (CanonicalEnsemble.μProd kB (CanonicalEnsemble.ofFiniteEnergy fun x => 0) T).real {i} = (↑(Fintype.card ι))⁻¹
'CanonicalEnsemble.μProd_zeroEnergy_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.MarkovChain.ConditionalProposal`

Source SHA-256 `9524a85e95e79fc9a3078e298e8f19d56f6757b1b6e053995e1c3c7282adc6c6`; 4 declarations.

```text
@ProbabilityTheory.ConditionalProposal.isMarkovKernel : ∀ {S : Type u_1} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_2} (pool : S → Finset I) (step : S → I → S),
  (∀ (x : S), (pool x).Nonempty) →
    ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.ConditionalProposal.kernel pool step)
'ProbabilityTheory.ConditionalProposal.isMarkovKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.ConditionalProposal.kernel_singleton : ∀ {S : Type u_1} [inst : Fintype S]
  [inst_1 : MeasurableSpace S] [inst_2 : MeasurableSingletonClass S] {I : Type u_2} (pool : S → Finset I)
  (step : S → I → S) [inst_3 : DecidableEq S] (x y : S),
  ((ProbabilityTheory.ConditionalProposal.kernel pool step) x) {y} = ↑{i ∈ pool x | step x i = y}.card / ↑(pool x).card
'ProbabilityTheory.ConditionalProposal.kernel_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.ConditionalProposal.singleton_symm : ∀ {S : Type u_1} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_2} (pool : S → Finset I) (step : S → I → S),
  (∀ (x y : S), (pool x).card = (pool y).card) →
    ∀ (rev : I → I),
      Function.Involutive rev →
        (∀ {x y : S}, x ≠ y → ∀ i ∈ pool x, step x i = y → rev i ∈ pool y ∧ step y (rev i) = x) →
          ∀ (x y : S),
            ((ProbabilityTheory.ConditionalProposal.kernel pool step) x) {y} =
              ((ProbabilityTheory.ConditionalProposal.kernel pool step) y) {x}
'ProbabilityTheory.ConditionalProposal.singleton_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.ConditionalProposal.invariant : ∀ {S : Type u_1} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_2} (pool : S → Finset I) (step : S → I → S)
  (μ : MeasureTheory.Measure S),
  (∀ (x y : S), μ {x} = μ {y}) →
    (∀ (x : S), (pool x).Nonempty) →
      (∀ (x y : S), (pool x).card = (pool y).card) →
        ∀ (rev : I → I),
          Function.Involutive rev →
            (∀ {x y : S}, x ≠ y → ∀ i ∈ pool x, step x i = y → rev i ∈ pool y ∧ step y (rev i) = x) →
              (ProbabilityTheory.ConditionalProposal.kernel pool step).Invariant μ
'ProbabilityTheory.ConditionalProposal.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.MarkovChain.FirstEligible`

Source SHA-256 `cdb1d5ce3ce8aba685122ab43a2ebfb33bb2770878b56259d053bea5e07c5181`; 1 declarations.

```text
@ProbabilityTheory.ConditionalProposal.kernel_singleton_eq_firstHits : ∀ {I : Type u_1} {S : Type u_2} [Fintype I]
  [inst : MeasurableSpace I] [MeasurableSingletonClass I] [inst_2 : Fintype S] [inst_3 : MeasurableSpace S]
  [inst_4 : MeasurableSingletonClass S] [inst_5 : DecidableEq S] (pool : S → Finset I) (step : S → I → S) (x y : S),
  (pool x).Nonempty →
    have μ := ProbabilityTheory.uniformOn Set.univ;
    ((ProbabilityTheory.ConditionalProposal.kernel pool step) x) {y} =
      ∑' (k : ℕ),
        ((MeasureTheory.Measure.pi fun x => μ).prod μ)
          ((Set.univ.pi fun x_1 => (↑(pool x))ᶜ) ×ˢ ↑({x_1 ∈ pool x | step x x_1 = y}))
'ProbabilityTheory.ConditionalProposal.kernel_singleton_eq_firstHits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## `Physlib.StatisticalMechanics.MarkovChain.Metropolis`

Source SHA-256 `beb5c7cdb59a1a488de7edc326c46d5d5b7e560defd371c954488388d6e73ac3`; 8 declarations.

```text
@ProbabilityTheory.Metropolis.accepted_singleton : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  [MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α) (x y : α),
  (ProbabilityTheory.Metropolis.accepted π q x) {y} = ProbabilityTheory.Metropolis.acceptance π x y * (q x) {y}
'ProbabilityTheory.Metropolis.accepted_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.accepted_univ_le_one : ∀ {α : Type u_1} [Fintype α] [inst : MeasurableSpace α]
  [MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [ProbabilityTheory.IsMarkovKernel q] (x : α), (ProbabilityTheory.Metropolis.accepted π q x) Set.univ ≤ 1
'ProbabilityTheory.Metropolis.accepted_univ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.instIsMarkovKernelKernel : ∀ {α : Type u_1} [inst : Fintype α]
  [inst_1 : MeasurableSpace α] [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α)
  (q : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel q],
  ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Metropolis.kernel π q)
'ProbabilityTheory.Metropolis.instIsMarkovKernelKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.kernel_apply_of_ne : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α) {x y : α},
  x ≠ y → ((ProbabilityTheory.Metropolis.kernel π q) x) {y} = ProbabilityTheory.Metropolis.acceptance π x y * (q x) {y}
'ProbabilityTheory.Metropolis.kernel_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.kernel_apply_self : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α) (x : α),
  ((ProbabilityTheory.Metropolis.kernel π q) x) {x} =
    ProbabilityTheory.Metropolis.acceptance π x x * (q x) {x} +
      (1 - (ProbabilityTheory.Metropolis.accepted π q x) Set.univ)
'ProbabilityTheory.Metropolis.kernel_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.mass_mul_acceptance : ∀ {α : Type u_1} [inst : MeasurableSpace α]
  (π : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure π] {x : α},
  0 < π {x} → ∀ (y : α), π {x} * ProbabilityTheory.Metropolis.acceptance π x y = min (π {x}) (π {y})
'ProbabilityTheory.Metropolis.mass_mul_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.isReversible : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [MeasureTheory.IsFiniteMeasure π],
  (∀ (x : α), 0 < π {x}) →
    (∀ (x y : α), (q x) {y} = (q y) {x}) → (ProbabilityTheory.Metropolis.kernel π q).IsReversible π
'ProbabilityTheory.Metropolis.isReversible' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.Metropolis.invariant : ∀ {α : Type u_1} [inst : Fintype α] [inst_1 : MeasurableSpace α]
  [inst_2 : MeasurableSingletonClass α] (π : MeasureTheory.Measure α) (q : ProbabilityTheory.Kernel α α)
  [ProbabilityTheory.IsMarkovKernel q] [MeasureTheory.IsFiniteMeasure π],
  (∀ (x : α), 0 < π {x}) → (∀ (x y : α), (q x) {y} = (q y) {x}) → (ProbabilityTheory.Metropolis.kernel π q).Invariant π
'ProbabilityTheory.Metropolis.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.MarkovChain.ReplicaExchange`

Source SHA-256 `c0775c34e4d5b761ab6ee11e75154884512551534b4a9d206745804179d5914a`; 5 declarations.

```text
@CanonicalEnsemble.ReplicaExchange.swap_ratio : ∀ {S : Type} [inst : Fintype S] [Nonempty S]
  [inst_2 : MeasurableSpace S] [MeasurableSingletonClass S] (𝓒 : CanonicalEnsemble S) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (Tc Th : Temperature) (x y : S),
  (CanonicalEnsemble.ReplicaExchange.target 𝓒 kB Tc Th) {(y, x)} /
      (CanonicalEnsemble.ReplicaExchange.target 𝓒 kB Tc Th) {(x, y)} =
    ENNReal.ofReal (Real.exp ((↑(Temperature.β kB Tc) - ↑(Temperature.β kB Th)) * (𝓒.energy x - 𝓒.energy y)))
'CanonicalEnsemble.ReplicaExchange.swap_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.ReplicaExchange.acceptance_swap : ∀ {S : Type} [inst : Fintype S] [Nonempty S]
  [inst_2 : MeasurableSpace S] [MeasurableSingletonClass S] (𝓒 : CanonicalEnsemble S) [𝓒.IsFinite]
  (kB : BoltzmannConstant) (Tc Th : Temperature) (x y : S),
  ProbabilityTheory.Metropolis.acceptance (CanonicalEnsemble.ReplicaExchange.target 𝓒 kB Tc Th) (x, y) (y, x) =
    min 1 (ENNReal.ofReal (Real.exp ((↑(Temperature.β kB Tc) - ↑(Temperature.β kB Th)) * (𝓒.energy x - 𝓒.energy y))))
'CanonicalEnsemble.ReplicaExchange.acceptance_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.ReplicaExchange.invariant : ∀ {S : Type} [inst : Fintype S] [Nonempty S] [inst_2 : MeasurableSpace S]
  [inst_3 : MeasurableSingletonClass S] (𝓒 : CanonicalEnsemble S) [𝓒.IsFinite] (kB : BoltzmannConstant)
  (Tc Th : Temperature),
  (CanonicalEnsemble.ReplicaExchange.kernel 𝓒 kB Tc Th).Invariant (CanonicalEnsemble.ReplicaExchange.target 𝓒 kB Tc Th)
'CanonicalEnsemble.ReplicaExchange.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.ReplicaExchange.acceptance_ladder : ∀ {S : Type} [inst : Fintype S] [Nonempty S]
  [inst_2 : MeasurableSpace S] [MeasurableSingletonClass S] (𝓒 : CanonicalEnsemble S) [𝓒.IsFinite]
  (kB : BoltzmannConstant) {K : ℕ} (T : Fin K → Temperature) {i j : Fin K},
  i ≠ j →
    ∀ (x : Fin K → S),
      ProbabilityTheory.Metropolis.acceptance (CanonicalEnsemble.ReplicaExchange.ladderTarget 𝓒 kB T) x
          (x ∘ ⇑(Equiv.swap i j)) =
        min 1
          (ENNReal.ofReal
            (Real.exp ((↑(Temperature.β kB (T i)) - ↑(Temperature.β kB (T j))) * (𝓒.energy (x i) - 𝓒.energy (x j)))))
'CanonicalEnsemble.ReplicaExchange.acceptance_ladder' depends on axioms: [propext, Classical.choice, Quot.sound]
@CanonicalEnsemble.ReplicaExchange.invariant_ladder : ∀ {S : Type} [inst : Fintype S] [Nonempty S]
  [inst_2 : MeasurableSpace S] [inst_3 : MeasurableSingletonClass S] (𝓒 : CanonicalEnsemble S) [𝓒.IsFinite]
  (kB : BoltzmannConstant) {K : ℕ} (T : Fin K → Temperature) (i j : Fin K),
  (CanonicalEnsemble.ReplicaExchange.ladderKernel 𝓒 kB T i j).Invariant
    (CanonicalEnsemble.ReplicaExchange.ladderTarget 𝓒 kB T)
'CanonicalEnsemble.ReplicaExchange.invariant_ladder' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `Physlib.StatisticalMechanics.MarkovChain.UniformProposal`

Source SHA-256 `f0597b6f6315f5e1bc386ab01c2dd136a8ef97ae7c05e29746fd257a1d42b578`; 8 declarations.

```text
@ProbabilityTheory.UniformProposal.instIsMarkovKernelKernelOfNonempty : ∀ {S : Type} [inst : Fintype S]
  [inst_1 : MeasurableSpace S] [inst_2 : MeasurableSingletonClass S] {I : Type u_1} [inst_3 : Fintype I]
  (move : I → S → S) [Nonempty I], ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.UniformProposal.kernel move)
'ProbabilityTheory.UniformProposal.instIsMarkovKernelKernelOfNonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ProbabilityTheory.UniformProposal.kernel_singleton : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_1} [inst_3 : Fintype I] (move : I → S → S) [inst_4 : DecidableEq S]
  (x y : S), ((ProbabilityTheory.UniformProposal.kernel move) x) {y} = ↑{i | move i x = y}.card / ↑(Fintype.card I)
'ProbabilityTheory.UniformProposal.kernel_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.UniformProposal.kernel_unit : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] (f : S → S) (x : S),
  (ProbabilityTheory.UniformProposal.kernel fun x => f) x = MeasureTheory.Measure.dirac (f x)
'ProbabilityTheory.UniformProposal.kernel_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.UniformProposal.singleton_symm : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_1} [inst_3 : Fintype I] (move : I → S → S),
  (∀ (i : I), Function.Involutive (move i)) →
    ∀ (x y : S),
      ((ProbabilityTheory.UniformProposal.kernel move) x) {y} = ((ProbabilityTheory.UniformProposal.kernel move) y) {x}
'ProbabilityTheory.UniformProposal.singleton_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.UniformProposal.mass_ratio : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [MeasurableSingletonClass S] [Nonempty S] (C : CanonicalEnsemble S) [C.IsFinite] (kB : BoltzmannConstant)
  (T : Temperature) (x y : S),
  (CanonicalEnsemble.μProd kB C T) {y} / (CanonicalEnsemble.μProd kB C T) {x} =
    ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * (C.energy y - C.energy x)))
'ProbabilityTheory.UniformProposal.mass_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.UniformProposal.acceptance_eq : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [MeasurableSingletonClass S] [Nonempty S] (C : CanonicalEnsemble S) [C.IsFinite] (kB : BoltzmannConstant)
  (T : Temperature) (x y : S),
  ProbabilityTheory.Metropolis.acceptance (CanonicalEnsemble.μProd kB C T) x y =
    min 1 (ENNReal.ofReal (Real.exp (-↑(Temperature.β kB T) * (C.energy y - C.energy x))))
'ProbabilityTheory.UniformProposal.acceptance_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@ProbabilityTheory.UniformProposal.instIsMarkovKernelCanonicalOfNonempty : ∀ {S : Type} [inst : Fintype S]
  [inst_1 : MeasurableSpace S] [inst_2 : MeasurableSingletonClass S] {I : Type u_1} [inst_3 : Fintype I]
  (move : I → S → S) (C : CanonicalEnsemble S) (kB : BoltzmannConstant) (T : Temperature) [Nonempty I],
  ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.UniformProposal.canonical C kB T move)
'ProbabilityTheory.UniformProposal.instIsMarkovKernelCanonicalOfNonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ProbabilityTheory.UniformProposal.invariant_canonical : ∀ {S : Type} [inst : Fintype S] [inst_1 : MeasurableSpace S]
  [inst_2 : MeasurableSingletonClass S] {I : Type u_1} [inst_3 : Fintype I] [Nonempty S] (C : CanonicalEnsemble S)
  [C.IsFinite] (kB : BoltzmannConstant) (T : Temperature) [Nonempty I] (move : I → S → S),
  (∀ (i : I), Function.Involutive (move i)) →
    (ProbabilityTheory.UniformProposal.canonical C kB T move).Invariant (CanonicalEnsemble.μProd kB C T)
'ProbabilityTheory.UniformProposal.invariant_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
```
