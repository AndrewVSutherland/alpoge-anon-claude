import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem placeConditionUnfoldVAdd : SchemeSettingIsCMConditionCondition_3 := by
  intro hC L K _ _ _ _ X E hE isAlgebraicInProof_149 P hP
  have hI := hC.placeCondition
  have hM := hC.unfoldVAdd
  set D : EqnLocallyOpensToBaseData L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData L K) = 1 := by
    simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have hSupportIdentity_2 : (2 : ℤ) * genusImpl L K ≤ D.asIdealEqP := by
    rw [hD, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 L K X, hs1]
    rw [EqnLocallyOpensToBaseData.mLeAdd, hC.ratFunc_7 L K X] at isAlgebraicInProof_149
    linarith
  have hnb := hC.ratFunc_14 L K D P hSupportIdentity_2
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : pImpl L (D - Finsupp.single P 1) < pImpl L D := by
    refine lt_of_le_of_ne (withZeroExpLeExpLe hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra hNeInProof
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hNeInProof), sub_zero]
  rw [hQP] at hQ
  have hq0Impl : q ≠ 0 := fun h => hQ (Or.inl h)
  have hlt2 : P.valuationIdentity q < -((D - Finsupp.single P 1 : EqnLocallyOpensToBaseData L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have hgeImpl := (P.valuationIdentityIff hq0Impl).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hlt2
  have polynomialInProof_117 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hDz, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  have hw0 : (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hz0Impl hDz)
  have hValuationIdentityIdentity_36 : P.valuationIdentity (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) = 0 := by
    rw [hM L K P _ _ hq0Impl hw0, P.orderIdentity_3 hM (div_ne_zero hz0Impl hDz), P.valuationIdentityIdentity_2 hM hz0Impl hDz, hz]
    push_cast
    omega
  have hvImpl : P.val (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) ≠ 0 :=
    (P.valuationIdentityIff_2 hC (mul_ne_zero hq0Impl hw0) (Or.inr hValuationIdentityIdentity_36.ge)).2 hValuationIdentityIdentity_36
  refine ⟨(P.val (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.algebraMapIdentity_12 hC _ (Or.inr hValuationIdentityIdentity_36.ge), inv_mul_cancel₀ hvImpl]

end Arithmetic.FunctionFieldCurves.AutomorphismAge
