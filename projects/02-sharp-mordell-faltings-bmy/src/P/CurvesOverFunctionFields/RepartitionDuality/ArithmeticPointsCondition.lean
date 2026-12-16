import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.FilterConditionLogBoundCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField FieldOfModuli

def FrameDerivationConditionCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F), DerivationCondition_5 X →
  genusImpl k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def TranscendentalFrameCondition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def FilterConditionIsAlgClosedCondition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j → ∀ X : Frame Ω' F', DerivationCondition_5 X

def SubfieldWittVectorCondition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  (∀ c, algebraMap Ω F c ∈ existsMvPolynomialAeval_3 Ω F ↔ c ∈ logBound_13 Ω F) ∧ Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def UnivFilterCondition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : existsMvPolynomialAeval_3 Ω F →+* K),
    (∀ (c : Ω) (f : existsMvPolynomialAeval_3 Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : existsMvPolynomialAeval_3 Ω F, j f.1 = p f

def CombCondition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∃ t ∈ existsMvPolynomialAeval_3 Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def FilterConditionCondition_7 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], ClosedSubMatrixActData Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    ElimInrCondition L t → ∀ (N : GenElimCondition L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def FilterConditionIntermediateField : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], ClosedSubMatrixActData Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure SchemeBranchSmoothCurveIntegralData : Prop where
  aevalEqAlgebraMap : CardInjectiveSupportMonomialPrimes
  pairing : FrameDerivationCondition
  derive : IntermediateFieldAdjoinCondition_3
  subringCondition_6 : ExtStdCondition
  ext : ArithmeticSubringConditionCondition
  ofBasisInProof : TendstoHeightPushCondition
  subringCondition_8 : IsAlgClosedToRingHomCondition
  atTopAlgebraMap : MatrixAlgCondition
  square : FrameDerivationCondition_2
  subringCondition_5 : FrameGenusCondition_4
  descend : CharZeroTrdegCondition_2
  subringCondition_9 : CharZeroIntermediateFieldCondition_25

def CombConditionCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → FrameDerivationConditionCondition
def CombConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → TranscendentalFrameCondition
def CombConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → FilterConditionIsAlgClosedCondition
def ArithmeticAllDegreesFormCondition_29 : Prop := SchemeBranchSmoothCurveIntegralData → FilterConditionIsAlgClosedCondition → SubfieldWittVectorCondition
def CardConditionDistConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → SubfieldWittVectorCondition → UnivFilterCondition
def ExpConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → FilterConditionIsAlgClosedCondition → SubfieldWittVectorCondition → CombCondition
def CombConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → NumberFieldFinrankCondition_5 → FrameDerivationConditionCondition → TranscendentalFrameCondition → FilterConditionIsAlgClosedCondition → SubfieldWittVectorCondition → UnivFilterCondition → FilterConditionCondition_7
def CombConditionCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → SubfieldWittVectorCondition → CombCondition → FilterConditionIntermediateField
def ArithmeticPointsCondition : Prop := SchemeBranchSmoothCurveIntegralData → FilterConditionIsAlgClosedCondition → SubfieldWittVectorCondition → FilterConditionLogBoundCondition

end Arithmetic.FunctionFieldCurves.PointsImpl
