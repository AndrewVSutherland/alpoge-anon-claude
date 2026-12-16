import P.EllipticGaloisImages.NonSplitCartan.DegreeBound
import P.EllipticTranscendence.AuxiliaryFunctionBounds.IsEllipticIsUnit
import P.EllipticTranscendence.AuxiliaryFunctionBounds.FinrankBound

namespace Arithmetic.SubTranscendentalCondition.ToBlocksCondition

open Corollaries Corollaries.LargeModPImage Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition Module

theorem arithmeticInProof_274 {D D' : ℕ} (h : D ≤ D') : IsogenyEstimates.NumberFieldFinrankCondition_143 D (arithmeticInProof_91 D') 1 :=
  fun _ _ _ hF t h0 h1 => affineHeightLeFinrank (hF.trans h) t h0 h1

theorem oneLeCastOneLeTwoLe (D : ℕ) : (1 : ℝ) ≤ arithmeticInProof_91 D :=
  Nat.one_le_cast.2 (one_le_two.trans (leSelfPowTwoPowPosLe D))

theorem finrankBoundMulLeMulLeft : NumberFieldWeierstrassCurveCondition_2 arithmeticInProof_145 :=
  isEllipticIsUnit fun _ _ _ _ _ _ _ hm hValueNonneg_31 hN =>
    finrankBound_72 (oneLeCastOneLeTwoLe _) (arithmeticInProof_274 (Nat.mul_le_mul_left 6 hm)) hValueNonneg_31 hN

theorem nLeFinrank_3 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hValueNonneg_31 : ¬ IsogenyEstimates.AlgebraicClosureToAffineCondition W) (hN : IsogenyEstimates.AddOrderOfAlgebraicClosureCondition W N) : N ≤ arithmeticInProof_145 (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (IsogenyEstimates.CutOutInWeightContainsSpecial (arithmeticInProof_91 (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (IsogenyEstimates.k1Impl + 2)) ^ (2 * 180 : ℝ) :=
    IsogenyEstimates.ValuationFilterCondition_2.coreInProof_75 _ 1 (oneLeCastOneLeTwoLe _) K (arithmeticInProof_274 le_rfl) W N hValueNonneg_31 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (powBoundInProof_365 le_rfl)
  generalize IsogenyEstimates.k1Impl + 2 = k at h1 ⊢
  exact_mod_cast h1

end Arithmetic.SubTranscendentalCondition.ToBlocksCondition

theorem serreUniformityQuestionStrongUniformity : StrongUniformity :=
  Arithmetic.SubTranscendentalCondition.ToBlocksCondition.strongUniformity
    (Arithmetic.SubTranscendentalCondition.ToBlocksCondition.degreeBoundInProof_6 _ Arithmetic.SubTranscendentalCondition.ToBlocksCondition.finrankBoundMulLeMulLeft)
