module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem mulIdentity_582 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) b = c * rangeIoi n a b := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem mulIdentity_498 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n a (c • b) = c * rangeIoi n a b := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem famSmul (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc)
    (hXInProof_5 : w.AtTopMeasureCondition sc Q a) (powLePowOfLeOne_2 : w.AtTopMeasureCondition sc Q (c • a))
    (hMinGt_4 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {hMinGt : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (hPowEqOne : NeZeroSubmoduleZModData hMinGt) {ofApply_8 : NeZeroFamZModCellData w sc q a} {powLePowOfLeOne : NeZeroFamZModCellData w sc q (c • a)}
    (ha : NeZeroSubmoduleZModData ofApply_8) (hca : NeZeroSubmoduleZModData powLePowOfLeOne) : CondSuccCondition (FamImpl.smul c ofApply_8.toFamImpl) powLePowOfLeOne.toFamImpl ((1 + c) * oneInProof sc 2) := by
  intro X hX
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, starProjectionInProof⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := starProjectionInProof ▸ Real.rpow_pos_of_pos hT0Impl _
  have hu1 : u ≤ 1 := starProjectionInProof ▸ Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hpowImpl : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
  have hPowEqPowNonneg_6 : 1 / sc.T = u ^ 9 := by
    rw [hpowImpl]
    norm_num [Real.rpow_neg_one]
  have he1 : oneInProof sc 1 = u ^ 3 := by
    rw [hpowImpl, oneInProof]
    norm_num
  have he2Impl : oneInProof sc 2 = u := by
    rw [starProjectionInProof, oneInProof]
    norm_num
  have hPowEqPowLePowOfLeOne_9 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hPowEqPowLePowOfLeOne_7 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.powEqFinrank X hX)
  have hnca := abs_le.mp (hca.powEqFinrank X hX)
  have hip := abs_le.mp (matrixLePow_5 hQ hLogLePow_11 hT hXInProof_5 powLePowOfLeOne_2 hMinGt_4 hPowEqOne ha hca hX)
  rw [mulIdentity_582, mulIdentity_498] at hnca
  rw [mulIdentity_498] at hip
  rw [hPowEqPowNonneg_6] at hna hnca
  rw [he2Impl] at hip
  set g := rangeIoi sc.n a a
  set A := radius (ofApply_8.Y X)
  set B := radius (powLePowOfLeOne.Y X)
  set P := conePairing (ofApply_8.Y X) (powLePowOfLeOne.Y X)
  have hd : dist ((FamImpl.smul c ofApply_8.toFamImpl).Y X) (powLePowOfLeOne.toFamImpl.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • ofApply_8.Y X) (powLePowOfLeOne.Y X) ^ 2 = _
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((FamImpl.smul c ofApply_8.toFamImpl).Y X) (powLePowOfLeOne.toFamImpl.Y X) ^ 2 ≤ ((1 + c) * oneInProof sc 2) ^ 2 := by
    rw [hd, he2Impl]
    have k1Impl : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hPowEqPowLePowOfLeOne_9 (by positivity)
    have k2Impl : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * oneInProof sc 2 := by rw [he2Impl]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end ArtinLSeries.ResidueFamilyEstimates
