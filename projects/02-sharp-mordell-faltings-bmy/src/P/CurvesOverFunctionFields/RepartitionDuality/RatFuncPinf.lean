import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace PinfHuniqTheory

variable {k : Type} [Field k] [IrreducibleSubmoduleCondition k (RatFunc k)]

private theorem ratFuncNeAlgebraMap (hC : PlaceValuationIdentityCondition_3) {P : PlaceImpl k (RatFunc k)}
    (hP : P.valuationIdentity RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, PlaceImpl.valuationEqWithZero] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem ratFuncPlaceEq (hK : FramePlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : PlaceImpl k (RatFunc k)} (hP : P.valuationIdentity RatFunc.X = -1) :
    Φ.K P = -2 := by
  have hClosedBallMembership : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, PlaceImpl.valuationEqWithZero] at hP
    exact absurd hP (by norm_num)
  have hz : P.valuationIdentity (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.orderIdentity hM hClosedBallMembership, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.valuationIdentityIdentity_6 hM, P.orderIdentity_3 hM (inv_ne_zero hClosedBallMembership), hz]
  norm_num

private theorem valueEqZero_1184 (hK : FramePlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : PlaceImpl k (RatFunc k)} {a : k}
    (hP : P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.valuationIdentityIffExp hM]
  rfl

end PinfHuniqTheory

theorem ratFuncPinf : PlaceConditionFrameCondition := by
  intro argumentInProof_14 hPl lKCondition hK hM _hA hC fibreInProof_2 ratFunc_105 hLinearIndependentGt k _ _ _
  have : IrreducibleSubmoduleCondition k (RatFunc k) := argumentInProof_14 k
  refine ⟨this, ?_⟩
  obtain ⟨hallImpl, -, ⟨Pinf, hInfinitePlaceIdentity_5, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := hLinearIndependentGt k (RatFunc k) RatFunc.X (PinfHuniqTheory.ratFuncNeAlgebraMap hC hInfinitePlaceIdentity_5)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have hKeq : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact PinfHuniqTheory.ratFuncPlaceEq hK hM Φ rfl hInfinitePlaceIdentity_5
    · rw [Finsupp.single_eq_of_ne hP]
      rcases hallImpl P with ⟨a, ha⟩ | h
      · exact PinfHuniqTheory.valueEqZero_1184 hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := lKCondition k (RatFunc k) Φ
  rw [hKeq, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index rfl] at h
  omega

end Arithmetic.FunctionFieldCurves
