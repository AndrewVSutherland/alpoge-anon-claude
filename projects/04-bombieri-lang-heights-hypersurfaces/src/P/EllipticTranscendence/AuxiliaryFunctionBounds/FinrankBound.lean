import P.EllipticTranscendence.AuxiliaryFunctionBounds.Arithmetic2
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldPolynomialCondition

namespace Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition

open Corollaries IsogenyEstimates IsogenyEstimates.TranscendenceMethod IsogenyEstimates.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem nLeLog_2 (hW : PeriodPairLatticeCondition_2 W) (hst : AddOrderOfAlgebraicClosureCondition W N) {l : AlgebraicClosure K} (hValueNeZero_21 : SubmonoidEndWeierstrassCurve W l) :
    N ≤ logInProof_39 (finrank ℚ K) (affineHeightImpl l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, hMulEqMulNonneg_10, K1, _, _, complexInProof_18, l1, r, hl1Impl, hg, hd1Impl⟩ := mapB K W N l hValueNeZero_21 hst hN
  have hHiLeMul : affineHeightImpl l1 = affineHeightImpl l := by rw [← maxSynthPendingDepthInProof K1 ℂ complexInProof_18 l1, hl1Impl, maxSynthPendingDepthInProof _ ℂ ι l]
  have hnn : 0 ≤ affineHeightImpl l := AbsLogHeightAbsMulHeightTheory.affineHeightNonneg_3 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have hFinrankIdentity_9 : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast hd1Impl
  have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hLogIdentity_127 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h6Impl := AbsLogHeightAbsMulHeightTheory.logStrictBound_3
  have hH : 26 ≤ 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logInProof_39 (finrank ℚ K) (affineHeightImpl l) N : ℝ) := Nat.le_ceil _
  have listHeightLog : canonicalHeights_2 l1 Λ.N = 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by rw [canonicalHeights_2, hHiLeMul, hMulEqMulNonneg_10]
  have hLe_16 : (46000 : ℝ) ≤ (logInProof_39 (finrank ℚ K) (affineHeightImpl l) N : ℝ) := by nlinarith
  have hFinrankIdentity := maxSynthPendingDepthInProof_2 (ι l) Λ K1 complexInProof_18 l1 r hl1Impl hg
  obtain ⟨_, hvImpl⟩ := hValueNeZero_21
  refine hMulEqMulNonneg_10.ge.trans (degreeOfDef (ι l) Λ _ K1 complexInProof_18 l1 r hl1Impl hg ?_ ?_ (by exact_mod_cast hLe_16)
    (nIdentity_33 hW hvImpl ι Λ.L1 Λ.sInfExp)).2
  · rw [hMulEqMulNonneg_10, hHiLeMul] at hFinrankIdentity
    linarith
  · rw [listHeightLog]
    nlinarith

theorem finrankBound_99 (hW : PeriodPairLatticeCondition_2 W) (hst : AddOrderOfAlgebraicClosureCondition W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + affineHeightImpl W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, hValueNeZero_21⟩ := IsUnitAbsMulHeightTheory.existsAlgebraicClosure_3 W
  exact IsUnitAbsMulHeightTheory.addBound_69 _ _ _ _ finrank_pos (AbsLogHeightAbsMulHeightTheory.affineHeightNonneg_3 _) (submonoidEndHcoverAdm K W l hValueNeZero_21)
    (nLeLog_2 hW hst hValueNeZero_21)

theorem nLePow_19 {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (hd0Impl : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (aMemB : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases aMemB with h1 | h2
  · have hZImpl : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans hZImpl) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans hZImpl).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact AbsLogHeightAbsMulHeightTheory_2.nLePow_4 n c κ k X d h hn hc hκ hk hX hd0Impl hd hh h2 hE

theorem finrankBound_72 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : NumberFieldFinrankCondition_143 (6 * finrank ℚ K) A B)
    (hW : PeriodPairLatticeCondition_2 W) (hst : AddOrderOfAlgebraicClosureCondition W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (CutOutInWeightContainsSpecial A B (finrank ℚ K) : ℝ) ^ (k1Impl + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (CutOutInWeightContainsSpecial A B (finrank ℚ K) : ℝ) := by exact_mod_cast unfoldHdLe hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact nLePow_19 (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (AbsLogHeightAbsMulHeightTheory_2.unfoldLeTransLe hA B _) (AbsLogHeightAbsMulHeightTheory.affineHeightNonneg_3 _)
    ((ValuationFilterCondition_2.finrankInlMemInsert A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (finrankBound_99 hW hst)

end Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition
