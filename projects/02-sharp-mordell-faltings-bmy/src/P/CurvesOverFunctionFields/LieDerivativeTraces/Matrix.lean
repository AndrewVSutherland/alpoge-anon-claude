import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces
open scoped NNReal Classical

set_option linter.unusedVariables false

section CMFieldPropertiesImpl
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def ringHomBound_2 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : PlaceImpl Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.aevalIff_4))

structure FrameValuationPlaceData (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : PlaceImpl Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.oneLeFinrank (j - n * X.K x) q →
    b (prodGt X n x.aevalIff_4 x j q) * μ ^ (n + j) ≤ sSupInProof X n b q
  unit : ∃ s ∈ X.R 3 0, sSupInProof X 3 b s ≤ 1 ∧ b (prodGt X 3 x.aevalIff_4 x 0 s) * μ ^ 3 = 1

def ArithmeticHeightCondition {t : Ω} (C : MvPolynomialDenCondition L F t) (x : PlaceImpl Ω F) (h : ℝ) : Prop :=
  ∃ μ : FieldPointAbsoluteValueStrictData L t → ℝ≥0, (∀ b, FrameValuationPlaceData C.X b.1 x (μ b)) ∧ SubmoduleColIdentityCondition (fun b => logLeNatAbs (μ b)) ∧ h = eNNRealLeBall fun b => logLeNatAbs (μ b)

def ringHomEqSupport {t : Ω} (C : MvPolynomialDenCondition L F t) (n : ℤ) (E : EqnLocallyOpensToBaseData Ω F) : ℝ := integralIdentity_2 (C.ν n) (C.X.R n (-E))

end CMFieldPropertiesImpl

def MatrixCoeffCarrier : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : PlaceImpl Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.oneLeFinrank (j - n * X.K x) q → b (prodGt X n x.aevalIff_4 x j q) * ringHomBound_2 M X b x ^ (n + j) ≤ sSupInProof X n b q

def ValuationIdentityGenCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L), S.GenusRangeBoundCondition → ∀ β : S.endInProof,
  ∃ y ∈ S.mvPowerSeries_2 3 0, y β.1 ≠ 0 ∧ β.2.valuationIdentity (y β.1 * S.gen β ^ 3) = 0

def PlaceSSupCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ x : PlaceImpl Ω F,
  ∃ s ∈ X.R 3 0, sSupInProof X 3 b s ≤ 1 ∧ b (prodGt X 3 x.aevalIff_4 x 0 s) * ringHomBound_2 M X b x ^ 3 = 1

def EvalIdentityNeBotCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0), SubmoduleSpanCondition_2 ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      SubmoduleColIdentityCondition fun b => logLeNatAbs (φ b)) ∧
    (SubmoduleColIdentityCondition (fun b => logLeNatAbs (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker l) ≤ eNNRealLeBall fun b => logLeNatAbs (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (eNNRealLeBall fun b => logLeNatAbs (φ b)) ≤ integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker l)))

def SubmoduleIntegralIdentityCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), SubmoduleSpanCondition_2 ν W →
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → FinrankIntegralIdentityCondition ν W a → FinrankIntegralIdentityCondition ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → FinrankIntegralIdentityCondition ν W' a → -a ≤ integralIdentity_2 ν W - integralIdentity_2 ν W' → FinrankIntegralIdentityCondition ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → FinrankIntegralIdentityCondition ν (Ω ∙ v) (-arithmeticInProof_9 ν v)

def GenusConditionCondition_4 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, ArithmeticHeightCondition C x h

def GenusConditionFinsuppCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, ArithmeticHeightCondition C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    ringHomEqSupport C n (Finsupp.single x (j : ℤ)) - ringHomEqSupport C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def NumberFieldFinrankCondition_24 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, ArithmeticHeightCondition C x h → ∀ E ≥ (0 : EqnLocallyOpensToBaseData Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ ringHomEqSupport C n E - ringHomEqSupport C n (E + Finsupp.single x 1)

def GenusConditionGenusCondition_3 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, ArithmeticHeightCondition C x h → h ≤ 0 →
  C.isNonarchimedeanFactorial ≤ 4 * genusImpl Ω F * (genusImpl Ω F - 1) * h

def MatrixInProof_2 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, ArithmeticHeightCondition C x h → η ≤ h) →
  ∀ E ≥ (0 : EqnLocallyOpensToBaseData Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.asIdealEqP * η - c ≤ ringHomEqSupport C n 0 - ringHomEqSupport C n E ∧
    (0 ≤ η → ∀ a ≥ c, FinrankIntegralIdentityCondition (C.ν n) (C.X.R n (-E)) a → FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) a)

def GenusConditionGenusCondition_2 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : EqnLocallyOpensToBaseData Ω F), E.asIdealEqP = c * (2 * genusImpl Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    ringHomEqSupport C n 0 + (2 * n - 1) * (genusImpl Ω F - 1) * arithmeticInProof_9 (C.ν c) s ≤ ringHomEqSupport C (c + n) E ∧
    ∀ a, FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) a → FinrankIntegralIdentityCondition (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - arithmeticInProof_9 (C.ν c) s)

def NumberFieldFinrankCondition_17 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, ArithmeticHeightCondition C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * genusImpl Ω F - 2) * (arithmeticInProof_9 (C.ν c) s + c * η) ≤ c * C.isNonarchimedeanFactorial

def ElimExpCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.isNonarchimedeanFactorial ≤ (2 * c - 1) * (genusImpl Ω F - 1) * (arithmeticInProof_9 (C.ν c) s + 1)

def GenusConditionCondition_3 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.isNonarchimedeanFactorial ∧ ∀ x h, ArithmeticHeightCondition C x h → 0 ≤ h

def GenusConditionCondition_18 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) (ε * n + c)

def ArithmeticConditionCondition_50 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → MatrixCoeffCarrier
def ArithmeticConditionMatrixCondition : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → ValuationIdentityGenCondition
def ArithmeticConditionMatrixCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → PairSubCondition_2 → ValuationIdentityGenCondition → PlaceSSupCondition
def ArithmeticCondition_123 : Prop := NormValuationMeanVData → EvalIdentityNeBotCondition
def MatrixConditionCondition_17 : Prop := NormValuationMeanVData → SubmoduleIntegralIdentityCondition
def MatrixConditionCondition_16 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionEtaleCoordinates → GenusConditionSubmoduleCondition → PlaceValuationIdentityCondition_4 → MatrixCoeffCarrier → PlaceSSupCondition →
  EvalIdentityNeBotCondition → GenusConditionCondition_4
def MatrixCondition_44 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → PlaceValuationIdentityCondition_4 → EvalIdentityNeBotCondition → GenusConditionFinsuppCondition
def AbcRelativeFixedDegreeCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → PlaceValuationIdentityCondition_4 → EvalIdentityNeBotCondition → NumberFieldFinrankCondition_24
def MatrixSchemeConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → GenusConditionSubmoduleCondition → GenusConditionDeltaCondition → SubmoduleIntegralIdentityCondition → GenusConditionFinsuppCondition → GenusConditionGenusCondition_3
def MatrixBaseCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → SubmoduleIntegralIdentityCondition → GenusConditionCondition_4 → NumberFieldFinrankCondition_24 → MatrixInProof_2
def SchemeConditionMatrixCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → SubmoduleIntegralIdentityCondition → GenusConditionGenusCondition_2
def SchemeCondition : Prop := GenusConditionDeltaCondition → MatrixInProof_2 → GenusConditionGenusCondition_2 → NumberFieldFinrankCondition_17
def ArithmeticCondition_41 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → GenusConditionDeltaCondition → ElimExpCondition
def MatrixPositivityCondition_2 : Prop := GenusConditionGenusCondition_3 → NumberFieldFinrankCondition_17 → ElimExpCondition → GenusConditionCondition_3
def MatrixPositivityCondition : Prop := NormValuationMeanVData → GenusConditionSubmoduleCondition → SubmoduleIntegralIdentityCondition → MatrixInProof_2 → GenusConditionGenusCondition_2 → ElimExpCondition → GenusConditionCondition_3 → GenusConditionCondition_18
def LiftPositivityCondition : Prop := NormValuationMeanVData → GenusConditionDeltaCondition → NumberFieldFinrankCondition_17 → GenusConditionCondition_3 → GenusConditionCondition_18 → PositivityImpl

end Arithmetic.FunctionFieldCurves.Height
