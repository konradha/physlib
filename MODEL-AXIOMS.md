# Integration proof audit

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`. Base `d0fd66544a9d230412656f15c2f90395c37bba67`.

23 modules; 95 explicit public lemmas; 106 declarations audited in total. Nonprivate, noninternal source-located theorem constants (including theorem-valued instances) in new modules are enumerated from Lean’s module table. Each explicit public lemma header is independently matched by source location. For modified baseline modules only changed declaration locations are included, plus the new finite-energy constructor. Source files passed the forbidden-token scan; Lake confirmed the imported artifacts were current. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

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

## `Physlib.CondensedMatter.LatticeModels.BiroliMezardLegality`

Source SHA-256 `326b7d4831ed26b50f762b896ebdebe98acbed88642c971d5f7ea0dee00cb807`; 1 declarations.

```text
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

Source SHA-256 `f6f94ffdd10c725122593e765fb9dd205fdf9ccb5c85a42e40935b3861d5ea76`; 8 declarations.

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

Source SHA-256 `f767213363f3a279e7c409e9689ad6d7c3af1bf86885fb1f6759bfce0e31e1e9`; 7 declarations.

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

## `Physlib.CondensedMatter.LatticeModels.EdwardsAndersonSweep`

Source SHA-256 `5216684a9ff3265cc76d5d5a9fd05feff1c51348036e64993d8ae23d73e668bf`; 13 declarations.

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

Source SHA-256 `f9bc643aa428fcb57771c5d51152b366f1828f9bc0e2086f247c5744dc740088`; 3 declarations.

```text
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

## `Physlib.CondensedMatter.LatticeModels.NishikawaHukushimaMoves`

Source SHA-256 `d728802381f4317821ef2d97f6059e718840629faf6a32cdb5721396db70b5ad`; 11 declarations.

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

Source SHA-256 `99b15a31fbc757020b9fc4d880f0ad74bc4302d97d5ed132179f4a27e81d3d92`; 3 declarations.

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

Source SHA-256 `139a4e18748fc834d3b886cb7916e8450e1208398036f41e754aee1ade572284`; 2 declarations.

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
