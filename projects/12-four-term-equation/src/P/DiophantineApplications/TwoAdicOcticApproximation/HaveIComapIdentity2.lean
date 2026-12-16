import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne
import P.DiophantineApplications.TwoAdicOcticApproximation.RealDepDataTermA

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity : ForAllDataFlatCondition := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm hvImpl hj hA hB h12 ltTransPolynomialIdentityLt v0
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, hz', hValuationIdentity_11⟩ := hR.basicInProof h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, sqrtBoundLeRfl ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.derivativeInProof_2).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := hvImpl.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x (sumIffAeval K (a 1)) ≠ 0 := fun R x e =>
    R.submoduleMembership_4 x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : pairedWronskianRatio ((C.z - 1) ^ 2 + toSubringInProof j hj1 * (C.z - 1) - (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2) <
      pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [nonnegativeEqNorm]
    have e : (((C.z - 1) ^ 2 + toSubringInProof j hj1 * (C.z - 1) - (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) : F) =
        siImpl a ^ 2 + algebraMap K F j * siImpl a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [siImpl, ← hz]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; all_goals ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_lt (LtImpl.isUnitIffEval h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : pairedWronskianRatio ((C.x - sumIffAeval K (a 1)) ^ 2 + toSubringInProof j hj1 * (C.x - sumIffAeval K (a 1)) * sumIffAeval K (a 1) -
      (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2) < pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [nonnegativeEqNorm]
    have e : (((C.x - sumIffAeval K (a 1)) ^ 2 + toSubringInProof j hj1 * (C.x - sumIffAeval K (a 1)) * sumIffAeval K (a 1) -
        (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) : F) =
        indepConditionFlow a ^ 2 + algebraMap K F j * indepConditionFlow a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [indepConditionFlow, ← hx]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; all_goals ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_lt (LtImpl.isUnitIffEval h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have hw2Impl : pairedWronskianRatio ((toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (nonnegativeBound _ _) 2
  have hOneBound_32 : pairedWronskianRatio (toSubringInProof j hj1 : subringInProof_32 K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) := by rw [nonnegativeEqNorm, nonnegativeEqNorm]; exact hj
  have modularFormEta : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) := nonnegativeLeR_2 hOneBound_32 hw2Impl hA' (isOfFinOrderLeSpan _)
  have hMem_54 : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) :=
    nonnegativeLeR_2 (f := C.x - sumIffAeval K (a 1)) (c := toSubringInProof j hj1 * sumIffAeval K (a 1)) (w := (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2)
      ((nonnegativeBound _ _).trans hOneBound_32) hw2Impl ((congrArg pairedWronskianRatio (by ring)).trans_lt hB') (isOfFinOrderLeSpan _)
  have hNonnegativeIdentity_2 : pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) < 1 := by rw [nonnegativeEqNorm]; exact hvImpl
  have algebraicNumbersIdentity : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x C.x = R.ρ x (sumIffAeval K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (hMem_54.trans_lt hNonnegativeIdentity_2) x)
  have hNeIdentity_3 : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (modularFormEta.trans_lt hNonnegativeIdentity_2) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have hNonnegativeIdentity_4 : pairedWronskianRatio (C.x * sumIffAeval K (a 1)) = 1 := by
    have := C.mvPolynomialIffMatrix (u := C.x * sumIffAeval K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, algebraicNumbersIdentity]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, nonnegativeEqOne] at this
  have nz : pairedWronskianRatio C.z = 1 := by
    have := C.mvPolynomialIffMatrix (u := C.z) (g := 1) (fun R x => by rw [hNeIdentity_3]; exact one_ne_zero)
    rwa [mul_one, nonnegativeEqOne] at this
  have k1Impl : ‖k‖ ≤ 1 := by
    have b : isUnitIffEval K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          natDegreeEqEval D a la 0 1 - (natDegreeEqEval D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact constantCoeffEqAdd (hR.1.le 0 1).2.derivativeInProof_2 ((h12.maxBound_2 h2).trans (max_le (hvm.trans hvImpl).le zero_le_one))
    rw [placeEq] at b
    have e2 : isUnitIffEval K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact hNonnegativeIdentity_4
    rw [e2, mul_one] at b
    exact b
  have hNormEqBy_33 : ‖k'‖ ≤ 1 := by
    have b : isUnitIffEval K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = natDegreeEqEval D a la 2 3 - (natDegreeEqEval D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact constantCoeffEqAdd (hR.1.le 2 3).2.derivativeInProof_2 ((ltTransPolynomialIdentityLt.maxBound_2 h2).trans (max_le (hvm.trans hvImpl).le zero_le_one))
    rw [placeEq] at b
    have e2 : isUnitIffEval K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have hNonnegativeEqBy_8 : pairedWronskianRatio (sumIffAeval K (a 1) * C.x' - C.x * C.t' - toSubringInProof k k1Impl * C.x * sumIffAeval K (a 1)) ≤ m := by
    have e : ((sumIffAeval K (a 1) * C.x' - C.x * C.t' - toSubringInProof k k1Impl * C.x * sumIffAeval K (a 1) : subringInProof_32 K (a 1)) : F) =
        natDegreeEqEval D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← hValuationIdentity_11, ← hx]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; all_goals ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_le ((h12.maxBound_2 h2).trans (max_le le_rfl hm.le))
  have hNonnegativeEqBy_16 : pairedWronskianRatio (C.z' - toSubringInProof k' hNormEqBy_33 * C.z) ≤ m := by
    have e : ((C.z' - toSubringInProof k' hNormEqBy_33 * C.z : subringInProof_32 K (a 1)) : F) = natDegreeEqEval D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [toSubringEqAlgebraMap]; all_goals ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_le ((ltTransPolynomialIdentityLt.maxBound_2 h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, hCommuteEqUnits, hγ⟩ := C.nonnegativeBound_7 (toSubringInProof_4 v hv1) (toSubringInProof_4 j hj1) (toSubringInProof_4 k k1Impl) (toSubringInProof_4 k' hNormEqBy_33)
    (nonnegativeNeZero (by rw [nonnegativeEqNorm]; exact norm_pos_iff.2 v0)) hOneBound_32 hm.le hA' hB' hNonnegativeEqBy_8 hNonnegativeEqBy_16
  obtain ⟨hValuePos_30, hValueNonneg_24⟩ := hCommuteEqUnits
  refine ⟨hValuePos_30 + k - k', sqrtBoundLeRfl ?_⟩
  rw [nonnegativeEqNorm] at hγ
  have e : ((C.p - (γ + toSubringInProof k k1Impl - toSubringInProof k' hNormEqBy_33) * C.x * C.z : subringInProof_32 K (a 1)) : F) =
      natDegreeEqEval D a la 0 2 - algebraMap K F (hValuePos_30 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [toSubringEqAlgebraMap, hValueNonneg_24, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end Arithmetic.TwoAdicEighthPowers
