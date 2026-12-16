module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.AddIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem unfoldArtinLSeries (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (hXInProof_5 : w.AtTopMeasureCondition sc Q a)
    (indepInProof_52 : w.AtTopMeasureCondition sc Q b) (leOne_4 : w.AtTopMeasureCondition sc Q (a + b))
    (hZeroGe_21 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + b))) {hZeroGe_16 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (leOne_3 : NeZeroSubmoduleZModData hZeroGe_16)
    (hZeroGe_19 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {hZeroGe_12 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (leOne : NeZeroSubmoduleZModData hZeroGe_12)
    (hZeroGe_20 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {hZeroGe_14 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (leOne_2 : NeZeroSubmoduleZModData hZeroGe_14) {ofApply_8 : NeZeroFamZModCellData w sc q a} {hMinGt_3 : NeZeroFamZModCellData w sc q b}
    {leOne_5 : NeZeroFamZModCellData w sc q (a + b)} (ha : NeZeroSubmoduleZModData ofApply_8) (hb : NeZeroSubmoduleZModData hMinGt_3) (hab : NeZeroSubmoduleZModData leOne_5) :
    CondSuccCondition (add ofApply_8.toFamImpl hMinGt_3.toFamImpl) leOne_5.toFamImpl (oneInProof sc 2) := by
  unfold ArtinLSeries.FamilyOperations.CondSuccCondition
  intro X hX
  show dist (ofApply_8.Y X ⊞₂ hMinGt_3.Y X) (leOne_5.Y X) ≤ oneInProof sc 2
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowLeT_3
  have hBaseIdentity_8 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 hXInProof_5.of_applyInProof.1 hXInProof_5.of_applyInProof.1 hXInProof_5.le_one hXInProof_5.le_one hXInProof_5.supp
  have hOfApplyIdentity_9 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 hXInProof_5.of_applyInProof.1 indepInProof_52.of_applyInProof.1 hXInProof_5.le_one indepInProof_52.le_one hXInProof_5.supp
  have hOfApplyIdentity_7 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 indepInProof_52.of_applyInProof.1 hXInProof_5.of_applyInProof.1 indepInProof_52.le_one hXInProof_5.le_one indepInProof_52.supp
  have hOfApplyIdentity := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 indepInProof_52.of_applyInProof.1 indepInProof_52.of_applyInProof.1 indepInProof_52.le_one indepInProof_52.le_one indepInProof_52.supp
  have hOfApplyIdentity_14 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 leOne_4.of_applyInProof.1 hXInProof_5.of_applyInProof.1 leOne_4.le_one hXInProof_5.le_one leOne_4.supp
  have cardFactorial_9 := ContinuousOnInvIooSubsetIccSelfTheory.integrableGtVolume_2 leOne_4.of_applyInProof.1 indepInProof_52.of_applyInProof.1 leOne_4.le_one indepInProof_52.le_one leOne_4.supp
  have hRangeIoiIdentity_2 : rangeIoi sc.n (a + b) a = rangeIoi sc.n a a + rangeIoi sc.n a b := by
    rw [ContinuousOnInvIooSubsetIccSelfTheory.unfoldSumCongrEq, ContinuousOnInvIooSubsetIccSelfTheory.addIdentity_334 _ _ _ _ hBaseIdentity_8 hOfApplyIdentity_9]
  have hRangeIoiIdentity_4 : rangeIoi sc.n (a + b) b = rangeIoi sc.n a b + rangeIoi sc.n b b := by
    rw [ContinuousOnInvIooSubsetIccSelfTheory.unfoldSumCongrEq, ContinuousOnInvIooSubsetIccSelfTheory.addIdentity_334 _ _ _ _ hOfApplyIdentity_7 hOfApplyIdentity, ContinuousOnInvIooSubsetIccSelfTheory.unfoldSumCongrEq sc.n b a]
  have uniformPoints_14 : rangeIoi sc.n (a + b) (a + b) =
      rangeIoi sc.n a a + 2 * rangeIoi sc.n a b + rangeIoi sc.n b b := by
    rw [ContinuousOnInvIooSubsetIccSelfTheory.addIdentity_334 _ _ _ _ hOfApplyIdentity_14 cardFactorial_9, hRangeIoiIdentity_2, hRangeIoiIdentity_4]
    ring
  have h1 := matrixLePow_5 hQ hLogLePow_11 hT hXInProof_5 indepInProof_52 hZeroGe_21 leOne_3 ha hb hX
  have h2 := matrixLePow_5 hQ hLogLePow_11 hT leOne_4 hXInProof_5 hZeroGe_19 leOne hab ha hX
  have h3 := matrixLePow_5 hQ hLogLePow_11 hT leOne_4 indepInProof_52 hZeroGe_20 leOne_2 hab hb hX
  rw [hRangeIoiIdentity_2] at h2
  rw [hRangeIoiIdentity_4] at h3
  have n1 := ha.powEqFinrank X hX
  have n2Impl := hb.powEqFinrank X hX
  have toNNRealSubmodule := hab.powEqFinrank X hX
  rw [uniformPoints_14] at toNNRealSubmodule
  have key := ContinuousOnInvIooSubsetIccSelfTheory.distBound_78 (u := ofApply_8.Y X) (v := hMinGt_3.Y X) (z := leOne_5.Y X) (η := 1 / sc.T)
    (δ := oneInProof sc 2 ^ 2 / 100) (A := rangeIoi sc.n a a) (B := rangeIoi sc.n b b) (C := rangeIoi sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp n2Impl).2]) (by linarith [(abs_le.mp toNNRealSubmodule).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have coefficientNormInProof_3 : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hAlgebraMapNeMapNeZero_2 : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos hAlgebraMapNeMapNeZero_2 _
  have hPowEqPowNonneg_6 : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAlgebraMapNeMapNeZero_2.le]
    norm_num [Real.rpow_neg_one]
  have he2Impl : oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold oneInProof
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [hPowEqPowNonneg_6, div_le_iff₀ hAlgebraMapNeMapNeZero_2]
    nlinarith
  have hsq : dist (ofApply_8.Y X ⊞₂ hMinGt_3.Y X) (leOne_5.Y X) ^ 2 ≤ oneInProof sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← hPowEqPowNonneg_6, he2Impl]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [he2Impl]; positivity) two_ne_zero).1 hsq

end ArtinLSeries.ResidueFamilyEstimates
