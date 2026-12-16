module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLeOne
public import P.LogMeasureWeights.LatticeResidueCounting.PowNonneg
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def cardInProof_9 (Y : ℕ) (S : ℝ) : ℕ := ⌊w.cardInProof_8 Y * S⁻¹ ^ 200⌋₊

def rangeCard_2 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * PowLeNamesEtaSideData.rangeInProof_2 P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def rangeCardLog (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * toFunToLex (w.rangeCard_2 S P n Y N') (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N') + 2)

def cardAlgebraMap (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.algebraMapInProof * S⁻¹ ^ 300 * w.cardInProof_8 Y / w.cardInProof_9 Y S

set_option maxHeartbeats 800000 in
theorem logBound_162 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ^ 10 ≤ S)
    (hc1 : 100 ≤ w.algebraMapInProof) (hd1Impl : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (hPY : Y < P)
    (realInProof_144 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N')) + 1 ≤ S) ∧
    (1 ≤ w.cardInProof_9 Y S ∧ k ≤ w.cardInProof_9 Y S ∧ 2 * w.cardInProof_9 Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y ∧ (2 * w.algebraMapInProof ^ 3 * w.cardInProof_9 Y S) ^ Fintype.card w.D < P ∧ 2 * w.algebraMapInProof * w.cardInProof_8 Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ PowLeNamesEtaSideData.rangeInProof_2 P n N' ∧ PowLeNamesEtaSideData.rangeInProof_2 P n N' ≤ 1 / 8 ∧
      PowLeNamesEtaSideData.rangeInProof_2 P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.rangeCard_2 S P n Y N' ∧ w.rangeCard_2 S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.rangeCardLog S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (PowLeNamesEtaSideData.injectiveEqCard S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.rangeCardLog S P n Y N' + PowLeNamesEtaSideData.sqrtLeOne S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.cardAlgebraMap Y S ∧ w.cardAlgebraMap Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.cardAlgebraMap Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.cardInProof_9 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.cardInProof_9 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have logInProof_5 : w.cardInProof_9 Y S = ⌊w.cardInProof_8 Y * S⁻¹ ^ 200⌋₊ := rfl
  have hPowIdentity_20 : w.rangeCard_2 S P n Y N' = 4 * PowLeNamesEtaSideData.rangeInProof_2 P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.rangeCardLog S P n Y N' = 2 * Real.sqrt (3 * w.rangeCard_2 S P n Y N' ^ ((3 : ℝ) / 4) +
      w.rangeCard_2 S P n Y N' * (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N') + 2)) := rfl
  have commuteInProof_58 : w.cardAlgebraMap Y S = (Fintype.card w.D : ℝ) * w.algebraMapInProof * S⁻¹ ^ 300 * w.cardInProof_8 Y / w.cardInProof_9 Y S := rfl
  have mulBoundInProof_3 : w.cardInProof_5 Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have erImpl : w.cardInProof_8 Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold PairMemDomUpperData.cardInProof_8; rw [one_div]
  generalize w.rangeCardLog S P n Y N' = η at *
  generalize w.cardAlgebraMap Y S = ζ at *
  generalize w.rangeCard_2 S P n Y N' = τ at *
  generalize w.cardInProof_9 Y S = H at *
  generalize w.cardInProof_5 Y N' = M at *
  generalize w.cardInProof_8 Y = r at *
  generalize w.algebraMapInProof = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hd0Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hFderivDistinct : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have extInProof_4 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hk1Impl : (1 : ℝ) ≤ k := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe_4 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le hk1Impl ht1Impl
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_4 (by omega)).trans hY
  have hHrank : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have hPowIdentity_332 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    realInProof_144.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe_4) hY'
  have hq1Impl : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have hLogNonneg : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg hq1Impl
  have hLogIdentity_15 : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left hLogNonneg hd0Impl) hlq
  obtain ⟨⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, -⟩, -, ⟨hSource, hLift, -, hAddIdentity_79⟩, ⟨hHY_3, hHY, hHY_4, detFinThree_30, hHY_2, -, -⟩,
    ⟨logBoundHt_3, -, logBoundHt, logBoundHt_2⟩, -, -⟩ := PowLeNamesEtaSideData.logBound_156 hS ht' hk' hY' hPY hPowIdentity_332 hq hLogIdentity_15
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at hHrank hPowIdentity_332 hHY_2 logBoundHt_3 logBoundHt logBoundHt_2 logInProof_5 hPowIdentity_20 commuteInProof_58 ⊢
  have factInProof_2 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, factInProof_2, one_pow, one_mul]
  have eSImpl_2 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hupImpl : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hPlaceIdentity_3 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have hsmImpl : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have hcSImpl : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hdSImpl : (d : ℝ) ≤ S := hd.trans hcSImpl
  obtain ⟨⟨b1Impl, b2Impl, b3Impl, b4Impl, phiInProof, pointSubmoduleLePow⟩, expInProof_149, hLinearMapEqInfEqRight, hruImpl, hr0, hPowEqLeTrans_46⟩ :=
    PowRpowInvNatCastRpowInvNatCastPowTheory.sqrtBound hS hu hc hc1 hd1Impl ht hk hY hPY erImpl logInProof_5
  have hY0Impl : (0 : ℝ) < Y := by linarith
  have hPowEqKey : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have hPowEqMulAssoc_3 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, hPowEqKey, mul_one]
  have hMulLeMulOfNonnegRightIdentity_16 := mul_le_mul_of_nonneg_right hLinearMapEqInfEqRight (pow_nonneg hu0.le 800)
  have hYBound : (Y : ℝ) < P := by exact_mod_cast hPY
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [hPlaceIdentity_3 300]) hY0Impl.le
    linarith
  have hExpEqLogLeIffLeExp : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq0Impl : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' hY0Impl
  have hPowEqBy_107 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ hHahnSeriesIdentity (show 5 ≠ 0 by norm_num); linarith
  have hMDivisibility : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have hPowEqOneLePow_42 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ hExpEqLogLeIffLeExp
  have hSumMemRange : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have inlInr : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_42) hN; linarith
  have hYLePow : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_46 (pow_nonneg hu0.le 1000)
    linarith
  have hUnfoldIdentity_6 : PowLeNamesEtaSideData.rangeInProof_2 P n N' ≤ u ^ 1000 := by
    unfold PowLeNamesEtaSideData.rangeInProof_2
    rw [div_le_iff₀ inlInr]
    have e2 := mul_le_mul hPowEqBy_107 hSumMemRange (by positivity) (by positivity)
    have e3Impl := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) hYLePow
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have hE2Impl : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ hq0Impl]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul hSumMemRange (by linarith) (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_left hYLePow inlInr.le
    linarith
  have hMle : Y * M ≤ (Y * N') ^ d := by rw [mulBoundInProof_3]; exact Nat.mul_div_le _ _
  have hMeasureLeAdd : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast hMle
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨inlInProof_57, hPowEqBy_145, hη⟩ := PowRpowInvNatCastRpowInvNatCastPowTheory.powNonneg_7 hS hu hc hc1 hd hHY_4 hUnfoldIdentity_6 (by positivity) hE2Impl hMeasureLeAdd hPowIdentity_20 eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have hWittVectorIdentity_2 : PowLeNamesEtaSideData.sqrtLeOne S k ≤ 20 * u ^ 298 := by
    unfold PowLeNamesEtaSideData.sqrtLeOne
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have hValueNonneg_2 : 0 ≤ ζ := by
    rw [commuteInProof_58]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [commuteInProof_58, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul hdSImpl hcSImpl hc0 hS0.le
    have hPowEqBy_298 : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul hPowEqBy_298 hruImpl (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have e3Impl := hupImpl 31 98 (by norm_num)
    have e4 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hsmImpl 30 1
    have e5 : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have hk3 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have e3Impl : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1Impl (by norm_num)
    linarith
  have hFinrankEqSubmodule : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := hupImpl 31 300 (by norm_num)
      have e2 := hupImpl 31 800 (by norm_num)
      have e3Impl : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hsmImpl 30 1
      have e4 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have e3Impl : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := hsmImpl 16 10
    have e4 := pow_pos hu0 16
    have e5 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [e5]
    linarith
  have hfin2 : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have hkkImpl : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have e3Impl : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1Impl (by norm_num)
      have e4 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hk1Impl (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right hkkImpl (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := hupImpl 10 798 (by norm_num)
    have e3Impl : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := hsmImpl 8 2
    have e4 := pow_pos hu0 8
    linarith
  refine ⟨⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, ?_⟩, ⟨b1Impl, b2Impl, b3Impl, b4Impl, phiInProof, pointSubmoduleLePow, hHrank⟩, ⟨hSource, hLift, hAddIdentity_79⟩,
    ⟨hHY_3, hHY, hHY_4, detFinThree_30, hHY_2, inlInProof_57, hPowEqBy_145, ?_⟩, ⟨logBoundHt_3, ?_, logBoundHt, logBoundHt_2⟩, ⟨hValueNonneg_2, hζ⟩, hFinrankEqSubmodule, hfin2⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := hsmImpl 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := hupImpl 61 73 (by norm_num)
    have e2 := hupImpl 61 298 (by norm_num)
    have e3Impl : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := hsmImpl 60 1
    have e5 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have e6 := pow_pos hu0 60
    rw [e5]
    linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
