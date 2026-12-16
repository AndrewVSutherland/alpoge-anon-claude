module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeSubring

@[expose] public section

noncomputable section

namespace ArtinLSeries.ResidueInvariance.PowLeOfLeOneInvPosTheory

theorem matrixLeSubring {β matrixInProof_19 subringInProof_16 T realInProof_3 η t PbImpl matrixSubring_40 lo hi k Or ny hLamEqLamSubmodule hNormIdentity_5 ε rationalPointAlgebraicNumbersMem : ℝ}
    (hβ : 0 < β) (isCoprimeAlgebraMap_2 : β ≤ matrixInProof_19) (insertOnePoint : 1 ≤ subringInProof_16) (hT : 100 ≤ T) (hθ₀ : 0 ≤ realInProof_3) (hX : realInProof_3 + T⁻¹ < 1)
    (hValueNonneg_21 : 0 < η) (hη : η ≤ 1 / 50) (hSubringBound_2 : η⁻¹ ≤ subringInProof_16)
    (ht0Impl : 0 ≤ t) (ht : t ≤ β * subringInProof_16) (hValueNonneg_122 : 0 ≤ PbImpl) (hPb : PbImpl ≤ subringInProof_16 ^ 3) (hValueNonneg_110 : 0 ≤ matrixSubring_40) (hSubringBound_3 : matrixSubring_40 ≤ subringInProof_16 ^ 3)
    (hLoNonneg_2 : 0 ≤ lo) (hlo : matrixSubring_40 * lo ≤ β * subringInProof_16) (hHiNonneg : 0 ≤ hi) (hhi : hi ≤ β * subringInProof_16) (hk : 0 ≤ k)
    (hOr : Or = k * matrixInProof_19 * (hi * realInProof_3 + β * T ^ 2 * T ^ (-8 : ℤ)))
    (hNyNonneg : 0 ≤ ny) (hny : ny ^ 2 ≤ subringInProof_16) (hValueNonneg_88 : 0 ≤ hLamEqLamSubmodule) (hAddBound_16 : hLamEqLamSubmodule ^ 2 ≤ subringInProof_16) (hValueNonneg_170 : 0 ≤ hNormIdentity_5) (hSubringBound_4 : hNormIdentity_5 ≤ 2 * subringInProof_16)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (subringIdentity_58 : rationalPointAlgebraicNumbersMem = matrixSubring_40 * (lo * realInProof_3 + 20 * β * T ^ (-20 : ℤ) + Or / (k * matrixInProof_19)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * matrixInProof_19 ^ 2)) :
    t * realInProof_3 + PbImpl * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * hLamEqLamSubmodule + ε * ny) +
        hNormIdentity_5 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (rationalPointAlgebraicNumbersMem + t * hLamEqLamSubmodule * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / matrixInProof_19))) ≤
      ε * (100 * subringInProof_16 ^ 6 * (realInProof_3 + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have hT0Impl : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have e8 : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have intermediateFieldIndepConditionMap : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have subNeZero_2 : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have e6 : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [e8]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0Impl.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [e6] at hOr
  rw [e8, subNeZero_2] at subringIdentity_58
  rw [e8, intermediateFieldIndepConditionMap, subNeZero_2]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr hT0Impl
  generalize T⁻¹ = s at hs0 hX hOr subringIdentity_58 ⊢
  have hu0 : 0 < realInProof_3 + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (realInProof_3 + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have hPowEqU : w ^ 8 = realInProof_3 + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hw2Impl : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have hOneBound_37 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : realInProof_3 + s ≤ w ^ 4 := by
    rw [← hPowEqU]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, h2InProof_4⟩ := expPos_17 hValueNonneg_21 hη hSubringBound_2
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hSubringBound_5 : β ≤ 2 * subringInProof_16 * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right h2InProof_4 hβ.le]
  have hSubringIdentity_16 : ny ≤ subringInProof_16 := xLeY_7 hNyNonneg insertOnePoint hny
  have hFiniteNormIdentity : hLamEqLamSubmodule ≤ subringInProof_16 := xLeY_7 hValueNonneg_88 insertOnePoint hAddBound_16
  have hXLeExp : hi * realInProof_3 + β * s ^ 6 ≤ β * subringInProof_16 * (realInProof_3 + s) := by
    have h1 : hi * realInProof_3 ≤ β * subringInProof_16 * realInProof_3 := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * subringInProof_16 := le_mul_of_one_le_right (by positivity) insertOnePoint
    linarith
  obtain ⟨hValueNonneg_131, hSubringBound_7, -, hSubringBound_6, hValueNonneg_151, hSubringBound_8⟩ :=
    matrixNonneg_34 hβ isCoprimeAlgebraMap_2 insertOnePoint hk hu0 hPowEqU (by positivity) hXLeExp hOr
  subst subringIdentity_58
  exact powLeSubring_3 hβ insertOnePoint hs0 hθ₀ hX hw0.le huw hOneBound_37 hw2Impl hε0 hSubringBound_5 ht0Impl ht hPb hSubringBound_3 hlo hNyNonneg hSubringIdentity_16
    hValueNonneg_88 hFiniteNormIdentity hSubringBound_4 hValueNonneg_131 hSubringBound_7 hSubringBound_6 hValueNonneg_151 hSubringBound_8

end ArtinLSeries.ResidueInvariance.PowLeOfLeOneInvPosTheory
