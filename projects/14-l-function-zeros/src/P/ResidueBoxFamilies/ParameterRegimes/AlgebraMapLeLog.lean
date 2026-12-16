module
public import P.ResidueBoxFamilies.ParameterRegimes.LamSqrtNonneg
public import P.ResidueBoxFamilies.ParameterRegimes.MatrixMatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition

set_option maxHeartbeats 800000 in
theorem algebraMapLeLog (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) * minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) ≤ 2 ^ G) ∧
    (matrixMatrix_3 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      elimInrDep_3 η m f m) + L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ)
      (Θ ^ (-c₁) / 4) (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (matrixValuationSubring algebraMapInProof Θ) + (70 + algebraMapInProof) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (matrixInProof_11 + 30) * Real.log sc.T) + (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ matrixMatrix_3 h η m f e E) ∧
    (0 ≤ lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ) + (70 + algebraMapInProof) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (matrixInProof_11 + 30) * Real.log sc.T) ∧
    (matrixMatrix_3 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have hMulLeJ : 10 ^ 6 * (algebraMapInProof + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have hPowEqLeTrans_24 : (10 : ℝ) ^ 9 ≤ Θ := F.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hPowEqLeTrans_24
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowEqLeTrans_45 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.tEqLeSelfPowLe
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogBound_42 : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR hLogEqLogNonneg_5) F.hLogLeMul
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hTBound_3 : Θ ^ 2 ≤ sc.T := F.hPowBound_7 2 (by omega)
  have hMulEqMulLeMulOfNonnegRight_2 : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_24 hFrameIdentity_4.le
    linarith
  have hPowBound_3 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have coefficientNormMvPolynomial : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have hPowEqBy_610 : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 2) hT0Impl.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have listHeightLog : 0 ≤ h := by linarith
  have inlInr : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.finBound.trans F.expBound_3
  have hM0Impl : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have hLogLePow_14 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.hCardLePow, F.hMBound_5, mul_le_mul_of_nonneg_left hOneStrictBound_2 hM0Impl]
  have hMBound_6 : (m : ℝ) ≤ Θ := by
    have := F.addBound_122
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hByIdentity_630 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ hFrameIdentity_4.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 hFrameIdentity_4.le)
    linarith
  have hOneBound_22 : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.hLe_3]
  obtain ⟨hLeq, hD0, hD', hw0, hValuationEqBy_2⟩ :=
    matrixMatrixIdentity_3 listHeightLog F.hValuePos_2 hOneBound_22 H.subInProof H.valuationLeOne_2 H.addLeLog F.realInProof_25 H.hENonneg H.ackBound_10 hOneStrictBound_2 hMBound_6
  obtain ⟨hK0, hMulEqLeTrans_2, isAlgebraicInProof_149, -⟩ := lamSqrtNonneg algebraMapInProof c₁ hc₁ c hMulLeJ F
  have hClosedBallMembership : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) coefficientNormInProof)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hwmImpl : elimInrDep_3 η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := hValuationEqBy_2 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have hHEqEval : h * Real.log 2 * elimInrDep_3 η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right hl2Impl (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) listHeightLog
  have hdivImpl : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg listHeightLog hM0Impl) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul hLogLePow_14 hTBound_3 (by positivity) hT0Impl.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 listHeightLog
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg listHeightLog (pow_nonneg hT0Impl.le 3))
        (by have := mul_le_mul hh hh (by norm_num) listHeightLog; linarith)
    linarith
  have hCardIdentity_187 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg listHeightLog hM0Impl) (one_le_pow₀ hOneStrictBound_2)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.hMBound_5])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul hM0Impl]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left hl2Impl (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq hFrameIdentity_4.le
  have hLogEqLogLeLog_9 : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have hA0Impl : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [hLogEqLogLeLog_9]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [hLogEqLogLeLog_9]; linarith)
      (by rw [hLogEqLogLeLog_9]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hFrameIdentity_4.le))
  have hNoetherian := mul_le_mul F.expBound_3 hA hA0Impl (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 hT0Impl.le
  have hEvalGtInl : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hPowEqMulAssoc_4 : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, hEvalGtInl, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have hPowEqLeTrans_31 : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_45 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left hPowEqLeTrans_31 hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have hSubfieldIdentity_9 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right hPowBound_3 (sq_nonneg sc.T⁻¹)]
  have hPowEqBy_427 : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have hEquivIdentity : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hmarkedImpl : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hmarkedImpl (mul_nonneg hFrameIdentity_4.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have hSBound_4 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right hFrameIdentity_4.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.hTotalDegreeLeN (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * algebraMapInProof + 10) := div_pos (by linarith) (pow_pos hFrameIdentity_4 _)
  have hPowBound_74 : 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 30 * Θ ^ (4 * algebraMapInProof + 10) / h := by
    calc 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * algebraMapInProof + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.hLe_6
      _ = 30 * Θ ^ (4 * algebraMapInProof + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * algebraMapInProof + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have hPowEqHc : Θ ^ (4 * algebraMapInProof + 11) ≤ sc.T := F.hPowBound_7 _ (by omega)
    calc Θ ^ (4 * algebraMapInProof + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right hPowEqHc listHeightLog
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left hT0Impl.le (pow_pos hT0Impl 3) coefficientNormMvPolynomial
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have hPowIdentity_42 : Θ * (30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left hPowBound_74 hFrameIdentity_4.le
    have a2 : Θ * (30 * Θ ^ (4 * algebraMapInProof + 10) / h) = 30 * (Θ ^ (4 * algebraMapInProof + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have ht0Impl : 0 ≤ 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.expBound_3 (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) by positivity)
  have coeEvalRingHom := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add hFrameIdentity_4]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg hFrameIdentity_4.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.cardDepLe
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hOneStrictBound_2)) (one_le_pow₀ hOneStrictBound_2)
  have hk1Impl : (1 : ℝ) ≤ (matrixValuationSubring algebraMapInProof Θ : ℝ) := le_trans hX1 F.powLeCur
  have hkT : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 * Θ = Θ ^ (4 * algebraMapInProof + 21) := by ring
    have h1 : Θ ^ (4 * algebraMapInProof + 21) ≤ sc.T := F.hPowBound_7 _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20)
    linarith [F.submoduleMatrixBound]
  have hLamLeOne_2 : 0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ : ℝ) := Real.log_nonneg hk1Impl
  have hLogEqLogLeLog_48 : Real.log (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) hkT
  have hAU : (L.sum : ℝ) * (Real.log (matrixValuationSubring algebraMapInProof Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.expBound_3 (show 0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have p3Impl := mul_le_mul_of_nonneg_left hLogEqLogLeLog_48 hFrameIdentity_4.le
    have primrecGtPair := mul_le_mul_of_nonneg_left hLogBound_42 hFrameIdentity_4.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.hPowBound_7 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg hFrameIdentity_4.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul hFrameIdentity_4.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have hPowEqRpowNonneg_4 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hPowEqBy_437 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg hFrameIdentity_4.le 4)]
  have hPowEqPowLePowRight_97 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hPowEqPowLePowRight_215 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ 4 by norm_num)
  have hPowEqBy_578 : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have hPowIdentity_954 : 6 * Θ ≤ Θ ^ 2 := by linarith
  have hPowEqPowNonneg_7 : 0 ≤ Θ ^ 3 := pow_nonneg hFrameIdentity_4.le 3
  have hU := H.arithmeticAllDegreesFormLe
  have hMulLeMulOfNonnegLeftIdentity_46 := mul_le_mul_of_nonneg_left hl2Impl (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have hPowEqLeTrans_26 : ((70 : ℝ) + algebraMapInProof) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + algebraMapInProof ≤ c by omega)) hLogEqLogNonneg_5) F.hLogLeMul
  have hMatrixIdentity_118 : ((matrixInProof_11 : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show matrixInProof_11 + 30 ≤ c by omega)) hLogEqLogNonneg_5) F.hLogLeMul
  have hPowLeA : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) hLogEqLogNonneg_5) F.hLogLeMul
  have hlo := H.lo_le
  have hLoNonneg_2 : 0 ≤ lo := le_trans H.hZcNonneg H.addLeMul_4
  have hONonneg_2 : 0 ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have hG : 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) * minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) ≤ 2 ^ G := by
    have hk0Impl : (0 : ℝ) < (matrixValuationSubring algebraMapInProof Θ : ℝ) := by linarith
    calc 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) * minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) ≤ 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) * (2 ^ G / (2 * (matrixValuationSubring algebraMapInProof Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold minSqrt; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, hClosedBallMembership, hA0Impl, hy0, by positivity, by positivity, ?_, hONonneg_2,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg hFrameIdentity_4.le 4) algebraMapInProof)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.hValuePos_2.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) hONonneg_2)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + algebraMapInProof by positivity) hLogEqLogNonneg_5
    have := pow_nonneg hFrameIdentity_4.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ matrixInProof_11 + 30 by positivity) hLogEqLogNonneg_5
    linarith
  · linarith [mul_nonneg listHeightLog hM0Impl]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.realInProof_25 s hs
      have := mul_le_mul_of_nonneg_left hl2Impl (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end ArtinLSeries.FilterExpCondition.NSideTheory_2
