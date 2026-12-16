module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def factorialInProof_8 (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def corollariesInProof_154 (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def corollariesInProof_164 (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def factorialInProof_74 : ℕ → ℕ := corollariesInProof_164 (corollariesInProof_154 factorialInProof_8) factorialInProof_8

def corollariesInProof_65 : ℕ := 46176 ^ 3 + 7749120 ^ 2

def logInProof_64 (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def logInProof_42 : ℕ := 60 * (16 * logInProof_64 corollariesInProof_65)

def corollariesInProof_168 (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def logFactorial_3 : ℕ → ℕ := corollariesInProof_168 logInProof_42 factorialInProof_74

def DivisorsCardCondition_7 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def CuspFormENNRealCondition_2 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a → DivisorsCardCondition a →
    ∀ Y : ℝ, 0 < Y → ofComplexInProof_3 f (toExtLeMatrix 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def CuspFormCondition_3 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a → DivisorsCardCondition a →
    modularGroupOut f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def HasSumPeriodicCondition_5 (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def InjectiveCountableCondition_4 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → MeromorphicOnMetricCondition w →
    (∀ τ : ℍ, w (matrixDetFinTwo M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def CountableCardCondition_3 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → MeromorphicOnMetricCondition w → MeromorphicOnMetricCondition w' →
    (∀ τ : ℍ, w (matrixDetFinTwo M • τ) = w τ) → (∀ τ : ℍ, w' (matrixDetFinTwo M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def WeierstrassCurvePeriodPairCondition_28 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, periodicQParam a (δ i • I) - periodicQParam a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def WeierstrassCurvePeriodPairCondition_7 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ PeriodicQParamLatticeCondition (Gamma0 M) a c L

def WeierstrassCurvePeriodPairCondition_20 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def WeierstrassCurvePeriodPairCondition_18 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def FactorialCondition_17 : Prop := DivisorsCardCondition_7 factorialInProof_8

def CorollariesCondition_241 : Prop :=
  ∀ C : ℕ → ℕ, HasSumPeriodicCondition → DivisorsCardCondition_7 C → CuspFormENNRealCondition_2 (corollariesInProof_154 C)

def CorollariesCondition_178 : Prop :=
  ∀ S C : ℕ → ℕ, CuspFormENNRealCondition_2 S → CuspFormENNRealCondition → CuspFormTotientCondition → DivisorsCardCondition_7 C →
    CuspFormCondition_3 (corollariesInProof_164 S C)

def CorollariesCondition_118 : Prop := HasSumPeriodicCondition_5 corollariesInProof_65

def LogCondition_21 : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ logInProof_64 C₁ * (M : ℝ) ^ 2 * log (2 * M)

def LogConditionLogCondition : Prop :=
  ∀ C : ℕ, 1 ≤ C → AnalyticOnNhdMetricCondition_3 → PowerSeriesCardCondition_2 → HasSumPeriodicCondition_5 C → MeromorphicOnMetricCondition_2 →
    InjectiveCountableCondition → LogCondition_21 → InjectiveCountableCondition_4 (logInProof_64 C)

def CorollariesCondition_125 : Prop := ∀ C : ℕ, InjectiveCountableCondition_4 C → CountableCardCondition_3 C

def CountableConditionCardCondition_2 : Prop :=
  ∀ C : ℕ, CountableCardCondition_3 C → CountableCondition_2 → CardCondition_28 → WeierstrassCurvePeriodPairCondition_8 → WeierstrassCurvePeriodPairCondition_6 →
    CuspFormAnalyticOnNhdCondition → WeierstrassCurvePeriodPairCondition_28 (16 * C)

def CorollariesCondition_182 : Prop :=
  ∀ C : ℕ, WeierstrassCurvePeriodPairCondition_28 C → WeierstrassCurveCuspFormCondition_3 → CuspFormAnalyticOnNhdCondition → WeierstrassCurvePeriodPairCondition_7 (60 * C)

def CorollariesCondition_246 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurvePeriodPairCondition_7 c → CuspFormPeriodPairCondition →
    CuspFormCondition_3 P → WeierstrassCurvePeriodPairCondition_4 → WeierstrassCurvePeriodPairCondition_20 (corollariesInProof_168 c P)

end Corollaries
