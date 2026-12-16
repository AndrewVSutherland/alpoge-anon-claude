import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem mvPolynomialInProof_160 : CardConditionSchemeSettingCondition_2 := by
  intro cl hK k F _ _ _ _ X E T M u t hu hdegImpl
  have hM := cl.unfoldVAdd
  have hA := cl.addValuationWithTop
  have hP1 : ∀ P : PlaceImpl k F, P.valuationIdentity P.aevalIff_4 = 1 := fun P => P.evalIdentity_6 cl.ratFunc_3
  have hP0 : ∀ P : PlaceImpl k F, P.aevalIff_4 ≠ 0 := fun P => P.aevalIffNeZero cl.ratFunc_3
  set AlgebraicNumbersMatrixIntermediate : EqnLocallyOpensToBaseData k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with hMdImpl
  have hPoly_4 : ∀ Q, AlgebraicNumbersMatrixIntermediate Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [hMdImpl, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have hNatDegreeEqMinpoly : AlgebraicNumbersMatrixIntermediate.asIdealEqP = ∑ Q ∈ T, (M Q : ℤ) := by
    show addMonoidHomMk_8 (k := k) (F := F) AlgebraicNumbersMatrixIntermediate = _
    rw [hMdImpl, map_sum]
    exact Finset.sum_congr rfl fun Q _ => finsuppEqMul Q _
  have hEImpl : 2 * (genusImpl k F : ℤ) - 2 < (E - AlgebraicNumbersMatrixIntermediate).asIdealEqP := by
    rw [aevalLeTotalDegree, hNatDegreeEqMinpoly]
    exact_mod_cast hdegImpl
  have evalEqPow := ((hK k F X).2 (E - AlgebraicNumbersMatrixIntermediate)).2.2.2.2.2.2 hEImpl
  let c : PlaceImpl k F → ℤ → k := fun P i => t P i.toNat
  let poly : PlaceImpl k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aevalIff_4 ^ i
  choose mvPolynomialPowerSeries polyInProof_21 polyInProof_20 using fun P => evalEqPow P (poly P / u P)
  have aevalEqEvalEval : ∀ P : PlaceImpl k F, P.oneLeFinrank 1 (poly P) := by
    intro P
    show P.oneLeFinrank 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aevalIff_4 ^ i)
    refine P.sumMembership hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.oneLeFinrank i (P.aevalIff_4 ^ i) := Or.inr (by rw [P.valuationIdentityIdentity hM (hP0 P), hP1 P, mul_one])
    have h2 := P.algebraMapInProof_3 hM (P.algebraMapInProof_4 cl.ratFunc (c P i)) hz
    rw [zero_add] at h2
    exact P.leTransInProof hi1 h2
  have hByIdentity_54 : ∀ P ∈ T, mvPolynomialPowerSeries P ∈ pImpl k E := by
    intro P hP
    rw [cl.placeCondition]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.oneLeFinrank (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.oneLeFinrank (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.orderIdentity hM (hu Q hP).1, (hu Q hP).2])
        have := Q.algebraMapInProof_3 hM (aevalEqEvalEval Q) hinv
        exact Q.leTransInProof (by omega) this
      have h1 : Q.oneLeFinrank (-E Q) (mvPolynomialPowerSeries Q - poly Q / u Q) :=
        Q.leTransInProof (by rw [Finsupp.sub_apply, hPoly_4]; split_ifs <;> omega) (polyInProof_21 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.leTransInProof (by rw [Finsupp.sub_apply, hPoly_4]; split_ifs <;> omega) (polyInProof_20 P Q hQ)
  refine ⟨∑ P ∈ T, mvPolynomialPowerSeries P, Submodule.sum_mem _ hByIdentity_54, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have hMLeP : (E - AlgebraicNumbersMatrixIntermediate) P = E P - M P := by rw [Finsupp.sub_apply, hPoly_4, if_pos hP]
  have hu' : P.oneLeFinrank (E P + 1) (u P) := Or.inr huo.ge
  have hrestImpl : P.oneLeFinrank (M P + 1) ((∑ Q ∈ T, mvPolynomialPowerSeries Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, mvPolynomialPowerSeries Q) * u P - poly P =
        (mvPolynomialPowerSeries P - poly P / u P) * u P + (∑ Q ∈ T.erase P, mvPolynomialPowerSeries Q) * u P := by
      rw [← Finset.add_sum_erase T mvPolynomialPowerSeries hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.algebraMapInProof_3 hM (polyInProof_21 P) hu'
      rw [hMLeP] at this
      exact P.leTransInProof (by omega) this
    · have hs : P.oneLeFinrank (-(E - AlgebraicNumbersMatrixIntermediate) P) (∑ Q ∈ T.erase P, mvPolynomialPowerSeries Q) :=
        P.sumMembership hA _ _ _ fun Q hQ => polyInProof_20 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.algebraMapInProof_3 hM hs hu'
      rw [hMLeP] at this
      exact P.leTransInProof (by omega) this
  have hg : P.oneLeFinrank 0 (((∑ Q ∈ T, mvPolynomialPowerSeries Q) * u P - poly P) * P.aevalIff_4 ^ (-((M P : ℤ) + 1))) := by
    have hz : P.oneLeFinrank (-((M P : ℤ) + 1)) (P.aevalIff_4 ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.valuationIdentityIdentity hM (hP0 P), hP1 P, mul_one])
    have := P.algebraMapInProof_3 hM hrestImpl hz
    simpa using this
  have heq : (∑ Q ∈ T, mvPolynomialPowerSeries Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aevalIff_4 ^ i) +
      P.aevalIff_4 ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, mvPolynomialPowerSeries Q) * u P - poly P) * P.aevalIff_4 ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.ratFunc_21 k F P P.aevalIff_4 _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end Arithmetic.FunctionFieldCurves.SlopeInequality
