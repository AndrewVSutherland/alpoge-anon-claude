import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

theorem maxLeTrans_2 (hE : ContainsSpecialLinearLogCondition) (hL : LogResLogCondition) (hA : SubmodulePowerSeriesCondition) : SubmoduleMaxCondition := by
  intro A d c₀ M hc hM n J hJImpl
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hJImpl
  have m1 : n ≤ maxInProof_2 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have prodEqMul : 10 ≤ maxInProof_2 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have maxLeMaxRightMap : M ≤ maxInProof_2 M n := le_max_right _ _
  have modelInProof : (2 : ℝ) ≤ (maxInProof_2 M n : ℝ) := by exact_mod_cast (show 2 ≤ maxInProof_2 M n by omega)
  have sizeInProof : c₀ ≤ (maxInProof_2 M n : ℝ) := hM.trans (by exact_mod_cast maxLeMaxRightMap)
  have lifts := hL d c₀ hc n 10 (maxInProof_2 M n) (rootsInProof_2 M n) (cW n) 2 J le_rfl m1 prodEqMul modelInProof sizeInProof le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (rootsInProof_2 M n) (maxInProof_13 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show powerSeries ≤ Real.log W.J
  rw [hW]
  exact h0

theorem arithmeticInProof_292 (h : PrimesConditionCondition_2) (i : PrimesConditionCondition_3) (ii : ErrCondition) (liftsInProof : PrimesConditionCondition) (lieLeNorm : SubringMembershipSubmoduleCondition) (k : SubringMembershipCondition)
    (w : PrimesCondition_4) (l : ErrPrimesCondition) (c : PrimeNeZeroCondition_40) : CardSizesCondition :=
  h (i w) (ii l) (liftsInProof c) lieLeNorm k

theorem analyticAtInProof_42 (b1Impl : MaxCondition_10) (b2Impl : MaxCondition_15) (b3Impl : MaxCondition_14) (b4Impl : CardConditionCondition_17) (pointSubmoduleLePow : CardCondition_41) (phiInProof : CardCondition_34) (phiInProof_2 : CardCondition_32)
    (m1 : PrimesCondition) (prodEqMul : PrimesCondition_2) (maxLeMaxRightMap : PrimesCardCondition_5) (modelInProof : PrimesCardCondition_6) (sizeInProof : PrimesLogCondition_6) (modelInProof_3 : PrimesLogCondition_7)
    (lieInProof_5 : ExpIsUnitCondition) (w1Impl : ContainsSpecialLinearLogCondition) (w2Impl : LogResLogCondition) (submoduleExpSym : SubmodulePowerSeriesCondition) (analyticAtInProof : PrimesConditionCondition_2) (l1 : ErrPrimesCondition)
    (l2Impl : PrimeNeZeroCondition_40) (expLeNorm : PrimesCondition_4) (logLeMul : SubringMembershipCondition) (e1 : PrimesConditionCondition_3) (e2 : ErrCondition) (e3Impl : PrimesConditionCondition) (e4 : SubringMembershipSubmoduleCondition)
    (evalEqOne : ContainsSpecialLinearLamCondition) : MaxConditionCardConditionCondition :=
  ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, maxLeTrans_2 w1Impl w2Impl submoduleExpSym, arithmeticInProof_292 analyticAtInProof e1 e2 e3Impl e4 logLeMul expLeNorm l1 l2Impl, evalEqOne⟩

end Arithmetic.E
