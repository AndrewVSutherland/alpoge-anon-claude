import P.CurvesOverFunctionFields.PlacesAndReductionData.Count

namespace Arithmetic.FunctionFieldCurves

def FrameCondition_6 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
  (t : Ω), ElimInrCondition L t → ∀ X : Frame Ω F, ∃ C : MvPolynomialDenCondition L F t, C.X = X

def GenusFrameCondition_3 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [IrreducibleSubmoduleCondition Ω F] (t : Ω), ElimInrCondition L t → 2 ≤ genusImpl Ω F → ∀ (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t),
    ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b.1 M ∧ S.GenusRangeBoundCondition ∧ S.submonoidMatrix

def GenusConditionCondition : Prop := GenusCondition fun _ _ _ _ _ _ _ _ _ _ C => SubmoduleSpanCondition_2 (C.ν 1) (C.X.R 1 0) ∧
  integralIdentity_2 (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), integralIdentity_2 (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * integralIdentity_2 (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.existsFderivContDiff

namespace VariantsImpl

def RangeBoundPushCondition : Prop := GenusFrameCondition fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.rangeBound → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.mvPowerSeries_2 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.mvPolynomialEqEval_2 X 1 i q ≤ 1) ∧ M.ratFuncEqTop X 1 q = y

def GenusConditionCondition_8 : Prop := GenusCondition fun _ _ _ _ _ _ _ _ _ _ C => SubmoduleSpanCondition_2 (C.ν 1) (C.X.R 1 0)

end VariantsImpl

end Arithmetic.FunctionFieldCurves
