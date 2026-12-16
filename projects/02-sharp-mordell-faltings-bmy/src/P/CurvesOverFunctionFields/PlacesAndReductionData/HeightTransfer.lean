import P.CurvesOverFunctionFields.PlacesAndReductionData.BoundedDegree

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def ModelDominatesCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.endInProof), GroundBasisCondition b V.v f → (∀ β ∈ B, V.CoeffEvalCondition f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.ArithmeticOrderCarrier Ω f β β'

def BirationalLiftConditionCondition : Prop := SubmonoidIsLocalizationCondition → ModelDominatesCondition

def MvPolynomialTotalDegreeCondition_8 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), GroundBasisCondition b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.CoeffEvalCondition f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def ValuationConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ModelValuationSubringFieldAdjoinData → ValuationPolynomialCondition_2 → MvPolynomialTotalDegreeCondition_8

def AlgebraMapCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f →
  (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → b (x.val f) ≤ 1 → ∃ β, V.submoduleResidueField b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.CoeffEvalCondition f β ∧ ∀ a ∈ V.A Ω f, w (a - coeffEqSupport Ω (V.ev β a)) < 1

def ArithmeticCondition_110 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → SubmonoidIsLocalizationCondition → MvPolynomialTotalDegreeCondition_8 → AlgebraMapCondition_3

def ValuationConditionCondition_9 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), GroundBasisCondition b V.v f → GroundBasisCondition b V.v (f - coeffEqSupport Ω l)⁻¹ ∧
  (∀ β, (V.CoeffEvalCondition (f - coeffEqSupport Ω l)⁻¹ β ↔ ¬(V.CoeffEvalCondition f β ∧ V.ev β f = l)) ∧
    (¬V.CoeffEvalCondition f β ↔ V.CoeffEvalCondition (f - coeffEqSupport Ω l)⁻¹ β ∧ V.ev β (f - coeffEqSupport Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.ArithmeticOrderCarrier Ω f β β' → V.ev β f ≠ l → V.ArithmeticOrderCarrier Ω (f - coeffEqSupport Ω l)⁻¹ β β'

def ArithmeticCondition_196 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ValuationConditionCondition_9

def ArithmeticCondition_19 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  GroundBasisCondition b V.v (f ^ n + coeffEqSupport Ω ν * g) ∧ (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 (f ^ n + coeffEqSupport Ω ν * g) ↔ x.oneLeFinrank 0 f) ∧
    ∀ β, V.CoeffEvalCondition (f ^ n + coeffEqSupport Ω ν * g) β ↔ V.CoeffEvalCondition f β

def ArithmeticConditionCondition_15 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ArithmeticCondition_19

def RangeBoundTopCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, GroundBasisCondition b V.v f → V.CoeffEvalCondition f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.submoduleResidueField b f β x), x.valuationIdentity a = ∑ᶠ (β') (_ : V.ArithmeticOrderCarrier Ω f β β'), β'.2.valuationIdentity (V.red β'.1 a)

def CountConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ModelValuationSubringFieldAdjoinData → ModelDominatesCondition → AlgebraMapCondition_3 → ArithmeticCondition_19 → RangeBoundTopCondition_3

def LocLocalTensorTensorData : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, GroundBasisCondition b V.v f → V.CoeffEvalCondition f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.submoduleResidueField b f β x), x.valuationIdentity a = ∑ᶠ (β') (_ : V.ArithmeticOrderCarrier Ω f β β'), V.idealInProof Ω β' a

def ValuationConditionCondition_6 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_3 → IsHomogeneousSubalgebraCondition → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → RangeBoundTopCondition_3 → LocLocalTensorTensorData

def SubmoduleRedCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), PeriodPairMatrixPrimData b (univSup_5 V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def ArithmeticCondition_194 : Prop := ValuationConditionCondition_8 → SubmoduleRedCondition

def AlgebraMapSubmoduleCondition_2 : Prop :=
  ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (y : ∀ i, S.K i) (B : Finset S.endInProof) (π : S.endInProof → S.endInProof),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.oneLeFinrank 0 (y β.1) ∧ (π β).2.oneLeFinrank 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.endInProof, β.2.oneLeFinrank (n * min 0 (β.2.valuationIdentity (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genusImpl L (S.K i) : ℤ) = n * ∑ i, (evalLePow L (y i)).sumMax + S.n

def ArithmeticCondition_323 : Prop := CardInjectiveSupportMonomialPrimes → AlgebraMapSubmoduleCondition_2

def ModelCondition_4 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.endInProof) (π : S.endInProof → S.endInProof), GroundBasisCondition b V.v f →
  (∀ β ∈ B, V.ArithmeticOrderCarrier Ω f β (π β) ∧ π β ∉ B) → ∑ i, genusImpl L (S.K i) + B.card + 1 ≤ genusImpl Ω F + S.n ∧
    (genusImpl Ω F + S.n ≤ ∑ i, genusImpl L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.CoeffEvalCondition f β → β.2.oneLeFinrank 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def ModelConditionCondition_12 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_5 → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ValuationConditionSumMaxCondition → SubmoduleRedCondition → AlgebraMapSubmoduleCondition_2 → ModelCondition_4

def GenusRangeBoundCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ValuationSubringTranscendentalPair b f →
  2 * (genusImpl Ω F + S.n) = 2 * ∑ i, genusImpl L (S.K i) + S.rangeBound.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.CoeffEvalCondition f β → β.2.oneLeFinrank 0 (q β.1)) →
    (∀ β ∈ S.rangeBound, β.2.val (q β.1) = (S.topInProof β).2.val (q (S.topInProof β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.CoeffEvalCondition f β → (V.ArithmeticOrderCarrier Ω f β β' ↔ β' = β ∨ β' = S.topInProof β)

def ModelConditionCondition_22 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → ModelCondition_4 → GenusRangeBoundCondition_3

def TopRedCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.endInProof) (y : S.K β.1), V.ValuationSubringTranscendentalPair b f → V.CoeffEvalCondition f β → β.2.oneLeFinrank 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.topInProof β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.rangeBound → V.red (S.topInProof β).1 a = β.2.val y • V.red (S.topInProof β).1 s)

def ArithmeticCondition_225 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → GenusRangeBoundCondition_3 → TopRedCondition

def LocCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.ValuationSubringTranscendentalPair b f → V.CoeffEvalCondition f β → ∀ a ∈ V.Loc β (V.submoduleResidueField b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def LocConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → TopRedCondition → LocCondition

def ForAllDataCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.ValuationSubringTranscendentalPair b f → V.CoeffEvalCondition f β → V.Germ b β (V.submoduleResidueField b f β)

def ArithmeticCondition_126 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → LocLocalTensorTensorData → GenusRangeBoundCondition_3 → TopRedCondition → LocCondition → ForAllDataCondition

def PlaceValuationIdentityCondition_11 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (C : PlaceImpl k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.oneLeFinrank 0 u ∧ ∀ j, x.oneLeFinrank 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.valuationIdentity u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.oneLeFinrank 0 ((∑ j, c j • r j) / u)

def ArithmeticCondition_162 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_11

def RangeBoundGermCondition_2 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.rangeBound, ∀ C, V.Germ b β C → V.Germ b (S.topInProof β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.valuationIdentity (V.red β.1 a) = 1 → V.v (S.topInProof β).1 a < 1 →
  (S.topInProof β).2.valuationIdentity (V.red (S.topInProof β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def ArithmeticCondition_331 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → PlaceValuationIdentityCondition_11 → RangeBoundGermCondition_2

def RangeBoundGermCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.rangeBound, ∀ C t, V.Germ b β C → V.Germ b (S.topInProof β) C →
  V.SecNilIsNilpotentSecData β (S.topInProof β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.valuationIdentity (V.red β.1 a) = 1 → s ≤ V.v (S.topInProof β).1 a

def ArithmeticCondition_220 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → RangeBoundGermCondition

def RangeBoundGermCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.rangeBound, ∀ C t, V.Germ b β C → V.Germ b (S.topInProof β) C →
  V.SecNilIsNilpotentSecData β (S.topInProof β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.valuationIdentity (V.red β.1 x) = 1 ∧
    (S.topInProof β).2.valuationIdentity (V.red (S.topInProof β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def ArithmeticCondition_249 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → RangeBoundGermCondition_2 → RangeBoundGermCondition → RangeBoundGermCondition_3

def ValuationConditionCondition_20 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ValuationSubringTranscendentalPair b f → ∃ l : L, V.ValuationSubringTranscendentalPair b (f - coeffEqSupport Ω l)⁻¹

def ArithmeticCondition_227 : Prop := ValuationConditionCondition_9 → ValuationConditionCondition_20

def ValuationAlgebraMapCondition_6 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.ValuationSubringTranscendentalPair b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.CoeffEvalCondition f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.submoduleResidueField b f β), w a ≤ 1

def LocConditionCondition_2 : Prop := ValuationConditionValuationCondition_2 → SubmonoidIsLocalizationCondition → AlgebraMapCondition_3 → LocCondition → ValuationAlgebraMapCondition_6

def UniformlyEncardCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.ValuationSubringTranscendentalPair b f → ∃ sp : PlaceImpl Ω F → S.endInProof,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.topInProof β) ∧
  (∀ β ∈ S.rangeBound, ∀ x, sp x = β ∨ sp x = S.topInProof β ↔ V.submoduleResidueField b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.topInProof β, w a ≤ 1

def ArithmeticAbelianHeightsCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → SubmonoidIsLocalizationCondition → AlgebraMapCondition_3 → ValuationConditionCondition_9 → GenusRangeBoundCondition_3 → ForAllDataCondition → ValuationConditionCondition_20 → ValuationAlgebraMapCondition_6 → UniformlyEncardCondition

def FrameRangeBoundCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.ValuationSubringTranscendentalPair b f →
  (∀ β ∈ S.rangeBound, ∃ t, V.SecNilIsNilpotentSecData β (S.topInProof β) (V.submoduleResidueField b f β) t) → ∃ sp par, IdealMvPolynomialCutMoveData X b ⟨V, sp, par⟩

def ArithmeticCondition_279 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → PolynomialIdentityCondition → ValuationConditionCondition_8 → ValuationConditionSubmoduleCondition_3 → GenusRangeBoundCondition_3 → RangeBoundGermCondition_3 → UniformlyEncardCondition → FrameRangeBoundCondition

def ValuationCondition_31 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), ValuationCharCharZeroOffDiagData L b →
  ∀ B : Finset Ω, ∃ p, ValuationOffDiagOffOffDiagData b B p

def ValuationConditionCondition_25 : Prop := ValuationCondition_31

def ValuationOffDiagCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), ValuationOffDiagOffOffDiagData b B p → ∀ π₀ ∈ B.offDiag,
  ContinuousOnPtsCondition b w (metricStrictBound x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (algebraMapInProof_19 x p π) ≤ 1) ∧ ContinuousOnPtsCondition b w (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π)

def ValuationConditionCondition_16 : Prop := ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → ValuationOffDiagCondition

def ValuationAlgebraMapCondition_7 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), ValuationOffDiagOffOffDiagData b B p →
  (∀ c, x ≠ algebraMap Ω F c) → ContinuousOnPtsCondition b w (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) →
    ∃ π ∈ B.offDiag, ContinuousOnPtsCondition b w (metricStrictBound x π.1 π.2)

def ArithmeticCondition_328 : Prop := ValuationConditionValuationCondition_2 → ValuationAlgebraMapCondition_7

def PlaceAlgebraMapCondition_3 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : PlaceImpl Ω F), ValuationOffDiagOffOffDiagData b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.oneLeFinrank 0 (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) → ∀ π ∈ B.offDiag, y.oneLeFinrank 0 (algebraMapInProof_19 x p π)) ∧
    ((y.oneLeFinrank 0 x → y.val x ∈ B) → y.oneLeFinrank 0 (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) ∧ b (y.val (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π)) ≤ 1)

def ArithmeticCondition_222 : Prop := CardInjectiveSupportMonomialPrimes → PlaceAlgebraMapCondition_3

def OffDiagCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.endInProof), ValuationOffDiagOffOffDiagData b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = metricStrictBound x π₀.1 π₀.2 → ¬β.2.oneLeFinrank 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.CoeffEvalCondition (algebraMapInProof_19 x p π) β

def ArithmeticCondition_251 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → OffDiagCondition_3

def FrameOffDiagCondition_2 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : PlaceImpl Ω F, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : FintFieldAlgRedData L) (V : ValuationRedRedData F S) (f : F), ValuationAlgebraMapInjRedData b V ∧ V.RootParFinrankBoundJacData b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, ContinuousOnPtsCondition b w (metricStrictBound X.x π.1 π.2)

def ValuationConditionCondition_37 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → ValuationConditionTranscendental → DepSubalgebraEndDegreeDepData → ValuationConditionCondition_8 → ValuationCondition_31 →
  ValuationOffDiagCondition → ValuationAlgebraMapCondition_7 → PlaceAlgebraMapCondition_3 → OffDiagCondition_3 → FrameOffDiagCondition_2

def HeightTransferImpl : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.RootParFinrankBoundJacData b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.ArithmeticOrderCarrier Ω f β β' → (V.AevalNormCondition β (metricStrictBound X.x π.1 π.2)⁻¹ → V.AevalNormCondition β' (metricStrictBound X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.AevalNormCondition β (metricStrictBound X.x e (e + π.2 - π.1)) → V.AevalNormCondition β' (metricStrictBound X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.submoduleResidueField b f β y → y.oneLeFinrank 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.AevalNormCondition β (metricStrictBound X.x e (e + π.2 - π.1))

def HeightTransferCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → HeightTransferImpl

def FrameIdealCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.RootParFinrankBoundJacData b X B f → V.CoeffEvalCondition f β → ∃ a : Ω,
  (∀ β', V.ArithmeticOrderCarrier Ω f β β' → V.idealInProof Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.submoduleResidueField b f β y → y.oneLeFinrank 0 X.x → y.val X.x ∈ B → y.val X.x = a

def HeightTransferCondition_52 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → HeightTransferImpl → FrameIdealCondition

def FramePlaceCondition : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) (P : PlaceImpl k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.oneLeFinrank 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.valuationIdentity (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.valuationIdentity (u • X.x + algebraMap k F c) - 1

def ArithmeticCondition_197 : Prop := CardInjectiveSupportMonomialPrimes → FramePlaceCondition

def FrameIdealCondition_2 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.RootParFinrankBoundJacData b X B f → V.CoeffEvalCondition f β →
  (∀ β', V.ArithmeticOrderCarrier Ω f β β' → V.idealInProof Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.submoduleResidueField b f β y → y.oneLeFinrank 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.ArithmeticOrderCarrier Ω f β β' → S.cardFactorial β' = V.idealInProof Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.transitionMapImpl Ω f β =
      V.subgroupEquivEval Ω f β - {y | V.submoduleResidueField b f β y ∧ y.valuationIdentity (X.x - algebraMap Ω F a) ≠ 0}.ncard

def ArithmeticCondition_337 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → LocLocalTensorTensorData → FramePlaceCondition → FrameIdealCondition_2

def NumberFieldHeightOneSpectrum_5 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.RootParFinrankBoundJacData b X B f → V.CoeffEvalCondition f β →
  V.up b X f β - V.transitionMapImpl Ω f β ≤ 2 * ((V.subgroupEquivEval Ω f β : ℤ) - 1) ∧
    (2 * ((V.subgroupEquivEval Ω f β : ℤ) - 1) ≤ V.up b X f β - V.transitionMapImpl Ω f β → V.lamInProof b X f β)

def CorollariesCondition_21 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → SubmonoidIsLocalizationCondition → LocLocalTensorTensorData → FrameIdealCondition → FramePlaceCondition → FrameIdealCondition_2 → NumberFieldHeightOneSpectrum_5

def FrameGenusCondition_2 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.RootParFinrankBoundJacData b X B f → V.CoeffEvalCondition f β₀ →
  ∃ R : Finset S.endInProof, β₀ ∈ R ∧ V.OrderDualCondition Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (genusImpl Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.transitionMapImpl Ω f β ≤ ∑ i, (2 * (genusImpl L (S.K i) : ℤ) - 2)

def ArithmeticCondition_306 : Prop := CardInjectiveSupportMonomialPrimes → SubmonoidIsLocalizationCondition → AlgebraMapCondition_3 → FramePlaceCondition → FrameGenusCondition_2

def GenusCondition_6 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.endInProof), GroundBasisCondition b V.v f → V.OrderDualCondition Ω f R →
  ∑ i, (genusImpl L (S.K i) : ℤ) + ∑ β ∈ R, ((V.subgroupEquivEval Ω f β : ℤ) - 1) + 1 ≤ genusImpl Ω F + S.n

def ModelConditionGenusCondition : Prop := SubmonoidIsLocalizationCondition → ModelCondition_4 → GenusCondition_6

def FrameLamCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.RootParFinrankBoundJacData b X B f → (∀ β, V.CoeffEvalCondition f β → V.lamInProof b X f β) ∧
  ∃ R : Finset S.endInProof, V.OrderDualCondition Ω f R ∧
    (genusImpl Ω F + S.n : ℤ) ≤ ∑ i, (genusImpl L (S.K i) : ℤ) + ∑ β ∈ R, ((V.subgroupEquivEval Ω f β : ℤ) - 1) + 1

def GenusConditionCondition_7 : Prop := SubmonoidIsLocalizationCondition → NumberFieldHeightOneSpectrum_5 → FrameGenusCondition_2 → GenusCondition_6 → FrameLamCondition

def FrameRangeCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.RootParFinrankBoundJacData b X B f →
  ∃ (S' : FintFieldAlgRedData L) (V' : ValuationRedRedData F S'), ValuationAlgebraMapInjRedData b V' ∧ V'.ValuationSubringTranscendentalPair b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.rangeBound, ∃ a : Ω, V'.SecNilIsNilpotentSecData β (S'.topInProof β) (V'.submoduleResidueField b f β) (X.x - algebraMap Ω F a)

def ArithmeticCondition_241 : Prop := SubmonoidIsLocalizationCondition → FrameLamCondition → FrameRangeCondition

def FrameOffDiagCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : PlaceImpl Ω F, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, ContinuousOnPtsCondition b w (metricStrictBound X.x π.1 π.2)) ∧
    ∀ β ∈ S.rangeBound, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.topInProof β).1 (X.x - algebraMap Ω F a)

def ArithmeticCondition_494 : Prop := FrameRangeBoundCondition → FrameOffDiagCondition_2 → FrameRangeCondition → FrameOffDiagCondition

def FrameEtaleCoordinatesCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b M → S.submonoidMatrix

def ArithmeticCondition_201 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionCondition_8 → FrameEtaleCoordinatesCondition

def OffDiagPlaceCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ C : MvPolynomialDenCondition L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : PlaceImpl Ω F, y.oneLeFinrank 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def ArithmeticCondition_224 : Prop := CardInjectiveSupportMonomialPrimes → FramePlaceCondition → OffDiagPlaceCondition

def DerivationParCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ (C : MvPolynomialDenCondition L F t) (b : FieldPointAbsoluteValueStrictData L t) (B : Finset Ω) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, ContinuousOnPtsCondition b.1 w (metricStrictBound C.X.x π.1 π.2)) → C.DifferentiableOnIccCondition b M

def SpanCondition_2 : Prop := DerivationParCondition

def OffDiagCondition_2 : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ π ∈ B.offDiag, ∀ w, ContinuousOnPtsCondition b.1 w (metricStrictBound x π.1 π.2) ↔ ContinuousOnPtsCondition b.1 w x

def ArithmeticCondition_207 : Prop := NormValuationMeanVData → ValuationConditionValuationCondition_2 → ArithmeticCondition_130 → OffDiagCondition_2

def AlgebraMapCondition_17 : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ w, ContinuousOnPtsCondition b.1 w x → w a ≤ 1

def ValuationConditionCondition_29 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → ValuationCondition_7 → ValuationConditionValuationCondition_3 → ArithmeticCondition_130 → AlgebraMapCondition_17

def ArithmeticCondition_468 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ N N' : GenElimCondition L t,
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ b → ∀ a ∈ N'.1, γ a = a

def ArithmeticConditionCondition_48 : Prop := NormValuationMeanVData → ArithmeticCondition_130 → ArithmeticCondition_468

def ArithmeticCondition_365 : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ C : MvPolynomialDenCondition L F t, CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.MatrixAlgCondition γ b →
  ∀ f, (∀ w, ContinuousOnPtsCondition b.1 w C.X.x → w f ≤ 1) → ∀ w, ContinuousOnPtsCondition b.1 w C.X.x → w (C.ρ γ f - f) < 1

def ValuationConditionCondition_31 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionTranscendental → ValuationConditionFiniteCondition → ArithmeticCondition_130 →
  FramePlaceCondition → AlgebraMapCondition_17 → ArithmeticCondition_468 → ArithmeticCondition_365

def ValuationConditionEtaleCoordinates : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t =>
  ∀ C : MvPolynomialDenCondition L F t, CharZeroIsHomogeneousCondition C.ValuationCondition ∧
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M ∧ ∀ i, ContinuousOnPtsCondition b.1 (M.v i) C.X.x

def ArithmeticConditionCondition_55 : Prop := NormValuationMeanVData → ArithmeticCondition_130 → FrameOffDiagCondition → FrameEtaleCoordinatesCondition → OffDiagPlaceCondition → OffDiagCondition_2 → ArithmeticCondition_365 →
  ValuationConditionEtaleCoordinates

end Arithmetic.FunctionFieldCurves.NodalReduction
