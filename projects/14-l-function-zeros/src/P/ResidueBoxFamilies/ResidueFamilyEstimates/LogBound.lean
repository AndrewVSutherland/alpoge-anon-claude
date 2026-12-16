module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {sc : UltrafilterTendstoAtTopRepData}

theorem mulBoundInProof_42 (hT : TendstoNhdsCondition sc) : 1000 * sc.T * sc.e ≤ oneInProof sc 1 := by
  obtain ⟨hT0Impl, -, he⟩ := hT
  have coefficientNormInProof : (1000 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 4) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT0Impl)
  clear hT0Impl
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hsplit : sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ)) := by
    calc sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) := by rw [Real.rpow_one]
      _ = sc.T ^ ((1 : ℝ) + -20) := (Real.rpow_add hLtOfLtOfLeIdentity _ _).symm
      _ = sc.T ^ (-(1 / 3 : ℝ) + -(56 / 3)) := by norm_num
      _ = _ := Real.rpow_add hLtOfLtOfLeIdentity _ _
  have finsuppSingle_53 : sc.T ^ (-(56 / 3 : ℝ)) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv : sc.T ^ (-1 : ℝ) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) coefficientNormInProof
  have hpos : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  unfold oneInProof
  rw [pow_one]
  calc 1000 * sc.T * sc.e ≤ 1000 * (sc.T * sc.T ^ (-20 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hLtOfLtOfLeIdentity.le) (by norm_num)
    _ = 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ))) := by rw [hsplit]
    _ ≤ 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * (1 / 1000)) := by gcongr; linarith
    _ = sc.T ^ (-(1 / 3 : ℝ)) := by ring

theorem powBoundInProof_220 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have inlInProof_57 := sc.valuePos_2
  have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.hPowBound_2
  have coefficientNormMvPolynomial : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 / sc.T ^ 4 * sc.T ^ 4 := by gcongr
    _ = sc.e ^ 4 := by field_simp

theorem binEntropyLePow_2 {π L : ℝ} (h0 : 0 ≤ π) (hπ : π ≤ sc.e ^ 4) (hL : π * L ≤ sc.e ^ 4) :
    Real.binEntropy π + π * L ≤ (2 * sc.e) ^ 2 := by
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hsq1 : sc.e ^ 2 ≤ 1 := by nlinarith
  have hBijectiveKerEqSpanEq : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hb := binEntropyLePow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ sc.e ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (sc.e ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = sc.e ^ 3 := by rw [← Real.rpow_natCast sc.e 4, ← Real.rpow_mul he.le]; norm_num
  have hExpIdentity_2 : sc.e ^ 3 ≤ sc.e ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (sq_nonneg sc.e)
    nlinarith
  have hPowEqBy_407 : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg sc.e)
    nlinarith
  nlinarith

theorem mulBoundInProof_129 : binEntropyBound (sc.τ / 5) sc.T ≤ 2 * sc.e := by
  have he := sc.valuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have inlInProof_57 := sc.valuePos_2
  have hc := powBoundInProof_220 (sc := sc)
  have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h1 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left coefficientNormMvPolynomial inlInProof_57.le) hc
  have h2 : sc.τ ≤ sc.e ^ 4 := by nlinarith
  unfold binEntropyBound
  rw [show 2 * sc.e = √((2 * sc.e) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (binEntropyLePow_2 (by positivity) (by linarith) (by nlinarith))

theorem powBoundInProof_133 (hT : TendstoNhdsCondition sc) : 10 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have hPowEqLeTrans_2 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowEqLeTrans_2
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hTuImpl : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hCoeffIdentity_3 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hTuImpl] at hPowEqLeTrans_2
    exact (not_le.2 hlt) hPowEqLeTrans_2
  have hu2 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hCoeffIdentity_3 hu0
  rw [hTuImpl]
  nlinarith

theorem logBound_130 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ^ 2 ≤ Λ := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = N * (G + 2) := ⟨_, rfl⟩
  rw [← hS']
  have hG1Impl : 1 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hHSIdentity : 0 < S' := by rw [hS']; positivity
  have hMatrixEqBy_10 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hLe_116 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by rw [le_div_iff₀ he]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have differentiableOnEqExp : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨I, hI⟩ : ∃ I, I = N * G + 2000 * N * S' * Real.log (2 * S' / e) := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hLe_116 (by linarith)) (by positivity) (by norm_num)
      have hG2Impl : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hG1Impl (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hLe_116 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hsq : (e * I) ^ 2 ≤ (16001 * G ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hinner 2
  have hPowEqLeTrans_13 : (16001 : ℝ) ^ 2 ≤ G ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h10Impl : (16001 * G ^ 5) ^ 2 ≤ G ^ 20 := by
    have e1 : (16001 * G ^ 5) ^ 2 = 16001 ^ 2 * G ^ 10 := by ring
    have e2 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hPowEqLeTrans_13 (by positivity)
  have logSc : G ^ 20 ≤ Λ * e ^ 2 := by
    have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 2 = G ^ 20 * (1 / e) ^ 18 := by field_simp <;> ring
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 18 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hie)
    have h3 : (G / e) ^ 20 * e ^ 2 ≤ Λ * e ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hfin : I ^ 2 * e ^ 2 ≤ Λ * e ^ 2 := by
    have : (e * I) ^ 2 = I ^ 2 * e ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin (by positivity)

end ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory
