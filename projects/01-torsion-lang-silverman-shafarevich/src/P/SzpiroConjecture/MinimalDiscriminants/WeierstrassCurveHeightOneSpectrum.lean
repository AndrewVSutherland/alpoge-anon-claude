module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def natAbsPrimeFactors (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def corollariesInProof_3 (W : WeierstrassCurve ℤ) : ℕ := natAbsPrimeFactors W.c₄ W.Δ

def IsScalingMinimal (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def CorollariesCondition_502 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def QualitativeNaturalAbcCondition_17 : Prop := QualitativeNaturalAbc → CorollariesCondition_502

def PrimeConditionMaxCondition_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsScalingMinimal x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (natAbsPrimeFactors x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def QualitativeNaturalAbcCondition_31 : Prop := QualitativeNaturalAbc → PrimeConditionMaxCondition_2

def WeierstrassCurveIsGloballyMinimal_19 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C * (corollariesInProof_3 W : ℝ) ^ (6 + δ)

def QualitativeNaturalAbcCondition_21 : Prop := QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_19

def WeierstrassCurveIsGloballyMinimal_3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (corollariesInProof_3 W : ℝ) ^ (6 + δ)

def QualitativeNaturalAbcCondition : Prop := QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_3

def WeierstrassCurveIsGloballyMinimal_21 : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
    corollariesInProof_3 W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def vAdd (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def NumberFieldFinrankCondition_159 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def UniformCondition_8 : Prop := UniformImpl → NumberFieldFinrankCondition_159

def NumberFieldFinrankCondition_277 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def CorollariesCondition_296 : Prop := SharpInequalityAtCondition → NumberFieldFinrankCondition_277

def NumberFieldFinrankCondition_145 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def UniformCondition_3 : Prop := UniformImpl → NumberFieldFinrankCondition_145

def NumberFieldFinrankCondition_272 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def CorollariesCondition_331 : Prop := SharpInequalityAtCondition → NumberFieldFinrankCondition_272

def NumberFieldHeightOneSpectrum_122 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = jInv W ∧ ∀ v ∉ S, minDiscOrd v W = 0}.Finite

def CorollariesCondition_190 : Prop := NumberFieldFinrankCondition_145 → NumberFieldHeightOneSpectrum_122

def MaxGcdCondition_2 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (naturalRadical ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def NaturalInequalityAtCondition_2 : Prop := ∀ ε K : ℝ, NaturalInequalityAt ε K → MaxGcdCondition_2 ε K

def MaxCondition_18 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def MaxConditionCondition_2 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → MaxGcdCondition_2 ε K → MaxCondition_18 ε K

def MaxConditionCondition_3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, MaxCondition_18 ε K) → CorollariesCondition_502

def PrimeConditionMaxCondition (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsScalingMinimal x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (natAbsPrimeFactors x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def CorollariesCondition_15 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → MaxGcdCondition_2 ε K → PrimeConditionMaxCondition ε K

def CorollariesCondition_202 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, PrimeConditionMaxCondition ε K) → PrimeConditionMaxCondition_2

def WeierstrassCurveIsGloballyMinimal_2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def WeierstrassCurveIsGloballyMinimal_4 (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def CorollariesCondition_19 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → WeierstrassCurveIsGloballyMinimal_2 → PrimeConditionMaxCondition ε K → WeierstrassCurveIsGloballyMinimal_4 ε K

def CorollariesCondition_201 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, WeierstrassCurveIsGloballyMinimal_4 ε K) → WeierstrassCurveIsGloballyMinimal_3

def CorollariesCondition_162 : Prop := WeierstrassCurveIsGloballyMinimal_3 → WeierstrassCurveIsGloballyMinimal_19

def CorollariesCondition_145 : Prop := WeierstrassCurveIsGloballyMinimal_3 → WeierstrassCurveIsGloballyMinimal_21

section weierstrassCurve_35

variable {F : Type} [Field F] [NumberField F]

noncomputable def vAddMinDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (vAdd v W.Δ - minDiscOrd v W) / 12

noncomputable def vAdd_2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  vAdd v W.c₄ - 4 * vAddMinDiscOrd v W

noncomputable def vAdd_3 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  vAdd v W.c₆ - 6 * vAddMinDiscOrd v W

noncomputable def minVAdd_2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * vAdd_2 v W) (min (2 * vAdd_3 v W) (minDiscOrd v W + vAdd v (1728 : F)))

end weierstrassCurve_35

def NumberFieldHeightOneSpectrum_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → IsModelAt v W W' → ¬ DivAt v W'.Δ (minDiscOrd v W + 1) → ∀ t : ℕ,
      DivAt v W'.c₄ (4 * t) → DivAt v W'.c₆ (6 * t) → DivAt v (6 : F) t

open scoped Classical in
def NumberFieldHeightOneSpectrum_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      minVAdd_2 v W + (if v.valuation F (jInv W / 1728) ≠ 1 ∨
          v.valuation F (jInv W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        vAdd_2 v W + vAdd_3 v W + condExp v W + 4 * vAdd v (6 : F)

def CorollariesCondition_21 : Prop := NumberFieldHeightOneSpectrum_18 → NumberFieldHeightOneSpectrum_5

def NumberFieldWeierstrassCurveCondition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    logMinDisc W ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def NumberFieldWeierstrassCurveCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    logMinDisc W ≤ 5 * logTameCond W + 12 * log 6

def NumberFieldFinrankCondition_155 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc W) (ht (jInv W) - log 1728) ≤
      (1 + ε) * (logTameCond W + 8) + A * (1 + log |(discr F : ℝ)|)

def RelativeInequalityAtCondition : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → RelativeInequalityAt d ε A → NumberFieldHeightOneSpectrum_5 → NumberFieldWeierstrassCurveCondition_9 → NumberFieldWeierstrassCurveCondition_10 →
    NumberFieldFinrankCondition_155 d ε A

def NumberFieldFinrankCondition_291 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc W) (ht (jInv W) - log 1728) ≤
      (1 + ε) * (logTameCond W + 8 + log |(discr F : ℝ)| / d) + C

def SharpInequalityAtCondition_2 : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → SharpInequalityAt d ε C → NumberFieldHeightOneSpectrum_5 → NumberFieldWeierstrassCurveCondition_9 →
    NumberFieldWeierstrassCurveCondition_10 → NumberFieldFinrankCondition_291 d ε C

def CorollariesCondition_87 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, NumberFieldFinrankCondition_155 d ε A) → NumberFieldFinrankCondition_159 ∧ NumberFieldFinrankCondition_145

def CorollariesCondition_109 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, NumberFieldFinrankCondition_291 d ε C) →
    NumberFieldFinrankCondition_277 ∧ NumberFieldFinrankCondition_272

end Corollaries
