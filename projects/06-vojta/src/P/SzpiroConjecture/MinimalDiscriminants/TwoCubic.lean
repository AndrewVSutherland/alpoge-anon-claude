module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

noncomputable def twoCubicInProof (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < twoCubic W x}, (√(twoCubic W x))⁻¹

def CorollariesCondition_2 (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def starRingEndInProof (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def maxInProof_4 (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def logMinDiscLog (W : WeierstrassCurve F) : ℝ :=
  (logMinDisc W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def naiveCurveHeight (W : WeierstrassCurve F) : ℝ :=
  logMinDisc W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F

end NumberField

def WeierstrassCurveIsGloballyMinimal_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    faltingsHeightInt W ≤ (1 / 2 + δ) * log (corollariesInProof_3 W) + C

def WeierstrassCurveIsGloballyMinimal_8 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    c * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ)) ≤ twoCubicInProof (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def WeierstrassCurveIsGloballyMinimal_22 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (corollariesInProof_3 W : ℝ) ^ δ

def NumberFieldFinrankCondition_259 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_256 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def NumberFieldFinrankCondition_137 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDiscLog W ≤ (1 / 2 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_220 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDiscLog W ≤ (1 / 2 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def QualitativeNaturalAbcCondition_6 : Prop := QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_5 ∧ WeierstrassCurveIsGloballyMinimal_8 ∧ WeierstrassCurveIsGloballyMinimal_22

def UniformCondition_5 : Prop := UniformImpl → NumberFieldFinrankCondition_259 ∧ NumberFieldFinrankCondition_137

def CorollariesCondition_129 : Prop := SharpInequalityAtCondition → NumberFieldFinrankCondition_256 ∧ NumberFieldFinrankCondition_220

def NaturalInequalityAtWeierstrass_3 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      faltingsHeightInt W ≤
        log 6 + (log K + (1 + ε) * log (36 * (corollariesInProof_3 W : ℝ))) / (2 * (1 - 5 * ε))

def QualitativeNaturalAbcCondition_16 : Prop := WeierstrassCurveIsGloballyMinimal_5 → QualitativeNaturalAbc

def WeierstrassCurveIntegrableCondition : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖twoCubic W x‖⁻¹

def WeierstrassCurveMaxCondition_2 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → maxInProof_4 W ^ (-(1 / 6 : ℝ)) ≤ curveArea W

def CorollariesCondition_252 : Prop := WeierstrassCurveIntegrableCondition → WeierstrassCurveMaxCondition_2

def WeierstrassCurveCurveAreaCondition : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea W ≤ C * maxInProof_4 W ^ (-(1 / 6 : ℝ)) * (1 + log (maxInProof_4 W / ‖W.Δ‖))

def WeierstrassCurveIntegrableOn : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(twoCubic W x))⁻¹) {x : ℝ | 0 < twoCubic W x}

def WeierstrassCurveMaxCondition : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ twoCubicInProof W

def CorollariesCondition_70 : Prop := WeierstrassCurveIntegrableOn → WeierstrassCurveMaxCondition

def PeriodPairIccCondition : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def WeierstrassCurvePeriodPairCondition_3 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    maxInProof_4 W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def CorollariesCondition_60 : Prop := PeriodPairIccCondition → WeierstrassCurvePeriodPairCondition_3

def WeierstrassCurvePeriodPairCondition_4 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L →
    (1 / 2) * maxInProof_4 W ^ (-(1 / 6 : ℝ)) ≤ starRingEndInProof L

def CorollariesCondition_65 : Prop := WeierstrassCurvePeriodPairCondition_3 → WeierstrassCurvePeriodPairCondition_4

def PeriodPairLatticeCondition : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def WeierstrassCurvePeriodPairCondition_16 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L → curveArea W = starRingEndInProof L

def CorollariesCondition_191 : Prop := PeriodPairLatticeCondition → WeierstrassCurvePeriodPairCondition_16

def WeierstrassCurvePeriodPairCondition : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, CorollariesCondition_2 W L

def WeierstrassCurveVariableChange_5 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * curveArea (C • W) ^ 6 = ‖W.Δ‖ * curveArea W ^ 6

def WeierstrassCurveIsGloballyMinimal_26 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    logMinDisc (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    logTameCond (W.baseChange ℚ) = log (corollariesInProof_3 W) ∧
    logMinDiscLog (W.baseChange ℚ) = faltingsHeightInt W

def NumberFieldWeierstrassCurveCondition_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * logMinDiscLog W ≤ naiveCurveHeight W + log 1729

def CorollariesCondition_215 : Prop := WeierstrassCurveMaxCondition_2 → NumberFieldWeierstrassCurveCondition_22

def NumberFieldWeierstrassCurveCondition_79 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    naiveCurveHeight W ≤ 12 * logMinDiscLog W + 6 * log (1 + ht (jInv W)) + C

def CorollariesCondition_83 : Prop := WeierstrassCurveMaxCondition_2 → WeierstrassCurveCurveAreaCondition → NumberFieldWeierstrassCurveCondition_79

def NumberFieldWeierstrassCurveCondition_55 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naiveCurveHeight W ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def NumberFieldWeierstrassCurveCondition_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (jInv W / 1728) ≤ (1 + ε) * logarithmicRadical (jInv W / 1728) + B) →
      (1 - 5 * ε) / 6 * naiveCurveHeight W ≤ (1 + ε) * (logTameCond W + 9) + B

def CorollariesCondition_85 : Prop :=
  NumberFieldHeightOneSpectrum_5 → NumberFieldWeierstrassCurveCondition_9 → NumberFieldWeierstrassCurveCondition_10 → NumberFieldWeierstrassCurveCondition_55 → NumberFieldWeierstrassCurveCondition_15

def UniformConditionCondition : Prop := NumberFieldWeierstrassCurveCondition_15 → NumberFieldWeierstrassCurveCondition_22 → UniformCondition_5 ∧ CorollariesCondition_129

def DivisorsCardCondition_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def CorollariesCondition_78 : Prop :=
  WeierstrassCurveMaxCondition_2 → WeierstrassCurveMaxCondition → WeierstrassCurvePeriodPairCondition_3 → DivisorsCardCondition_2 → WeierstrassCurveIsGloballyMinimal_3 →
    WeierstrassCurveIsGloballyMinimal_5 ∧ WeierstrassCurveIsGloballyMinimal_8 ∧ WeierstrassCurveIsGloballyMinimal_22

def NaturalInequalityAtCondition_17 : Prop :=
  WeierstrassCurveMaxCondition_2 → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → WeierstrassCurveIsGloballyMinimal_4 ε K) → NaturalInequalityAtWeierstrass_3

def CorollariesCondition_127 : Prop := WeierstrassCurveMaxCondition_2 → WeierstrassCurveCurveAreaCondition → WeierstrassCurveIsGloballyMinimal_5 → WeierstrassCurveIsGloballyMinimal_3

def CoprimeWeierstrassCurveCondition_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      corollariesInProof_3 W ≤ 4 * naturalRadical (a * b * c)

def QualitativeNaturalAbcCondition_7 : Prop := CoprimeWeierstrassCurveCondition_2 → WeierstrassCurveIsGloballyMinimal_3 → QualitativeNaturalAbc

end Corollaries
