module
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogBound2

@[expose] public section

noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.MaxLeIffLogRpowTheory

theorem powLeLog_15 (CP ϑ ofRealIdentity_2 A' h₀ B : ℝ) (cG cS countableAlgebraicNumbers : ℕ) (hValuePos_4 : 0 < ϑ) (matrixIdentity_56 : 12 ≤ ofRealIdentity_2) (hh₀ : 2 * A' + 60 ≤ h₀)
    (hBoundedDegreeIdentity_3 : 1000 * (⌈A'⌉₊ + ⌈ofRealIdentity_2⌉₊ + cG + cS + 20) ≤ countableAlgebraicNumbers) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ countableAlgebraicNumbers ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ ofRealIdentity_2 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ ofRealIdentity_2 ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨SubmoduleSubmonoidMatrixCondition, h5⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLePow_63 ϑ hValuePos_4 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨hMinInProof, h6Impl⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLePow_63 ϑ hValuePos_4 3 (2 / Real.log 2) 0
  obtain ⟨SubmoduleSubmonoidMatrixCondition_4, h7⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLePow_63 ϑ hValuePos_4 1 (max CP 0) 1
  obtain ⟨NiceSpanSubsetSpanTheory, h8Impl⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLePow_63 ϑ hValuePos_4 1 |B| 0
  obtain ⟨InlHomIsUnitIffIsUnitFstTheory, h9Impl⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLePow_63 ϑ hValuePos_4 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨hRpowAdd_10, h13⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLeY 3 1 0
  obtain ⟨hRpowAdd_12, depCondition_6⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logLeY 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max SubmoduleSubmonoidMatrixCondition hMinInProof)) (max (max SubmoduleSubmonoidMatrixCondition_4 NiceSpanSubsetSpanTheory) (max InlHomIsUnitIffIsUnitFstTheory (max hRpowAdd_10 hRpowAdd_12))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hMDivisibility, hex⟩, extInProof_19, hPowEqLeTrans_9⟩, ⟨extInProof_21, hNDistinct⟩, hPowEqLeTrans_38, hRpowAdd_11, hPowEqMapPow_5⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hLogLeLx : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 hValuePos_4.le).trans hxn
  have hSqrtIdentity_3 : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have hn0Impl : (0 : ℝ) ≤ n := by linarith
  have powBoundInProof_12 : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x extInProof_19
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have powDivisibility : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := h6Impl x hPowEqLeTrans_9
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have mulLePow_6 : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x extInProof_21; rw [pow_one] at this; linarith
  have addBound_23 : |B| * Real.log x ≤ n := by
    have := h8Impl x hNDistinct; rw [pow_one] at this; linarith
  have oneBound_24 : (cG : ℝ) + cS + 2 ≤ n := by
    have := h9Impl x hPowEqLeTrans_38
    simp only [zero_mul, zero_add] at this
    linarith
  have hT0Impl : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have hAddIdentity_376 : (1000 : ℝ) * (⌈A'⌉₊ + ⌈ofRealIdentity_2⌉₊ + cG + cS + 20) ≤ countableAlgebraicNumbers := by exact_mod_cast hBoundedDegreeIdentity_3
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : ofRealIdentity_2 ≤ (⌈ofRealIdentity_2⌉₊ : ℝ) := Nat.le_ceil ofRealIdentity_2
  have hA0Impl : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have hG0Impl : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hAddIdentity_396 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ countableAlgebraicNumbers := by linarith
  have hAddIdentity_408 : ofRealIdentity_2 + 20 ≤ (countableAlgebraicNumbers : ℝ) * (1 / 1000) := by linarith
  have hxTImpl : x ≤ T := (le_self_pow₀ hx1 (by omega : countableAlgebraicNumbers ≠ 0)).trans hT
  have coefficientNormInProof : 1 ≤ T := by linarith
  have powStrictBound_4 : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have oneBound_20 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg hT0Impl.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have hL3 : Real.log x ^ 3 ≤ x := by have := h13 x hRpowAdd_11; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have cardBound_23 : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have hAlgebraMapNeZero : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) hL3 hAlgebraMapNeZero (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hPowEqPowLePowRight_94 : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have powBoundInProof_110 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := depCondition_6 (T ^ (1 / 1000 : ℝ)) (hPowEqMapPow_5.trans hyx)
    rw [pow_one, Real.log_rpow hT0Impl] at h1
    linarith
  have hSubmoduleIdentity_10 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hn0Impl hSqrtIdentity_3 _
  have memComplSingletonIff_4 : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have hz0Impl : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have powBoundInProof_102 : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) hz0Impl
    linarith
  have powBoundInProof_98 : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have smallInProof : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_577 (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ ofRealIdentity_2 := Real.rpow_nonneg hx0.le _
  have cardLePow_8 : x ^ ofRealIdentity_2 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hn0Impl hSqrtIdentity_3 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have a4Impl := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have ackBound_2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have hExpIdentity_20 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ ofRealIdentity_2 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ ofRealIdentity_2 * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ ofRealIdentity_2 * x ^ 15 := mul_le_mul_of_nonneg_left ackBound_2 hxa
      _ = x ^ (ofRealIdentity_2 + 15) := by rw [Real.rpow_add hx0, hExpIdentity_20]
      _ ≤ T ^ (1 / 1000 : ℝ) := RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_590 hx1 hT (by norm_num) (by linarith)
  have powBoundInProof_119 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ ofRealIdentity_2 := by
    have e12Impl : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := hSubmoduleIdentity_10
      _ = x ^ (12 : ℝ) := e12Impl.symm
      _ ≤ x ^ ofRealIdentity_2 := Real.rpow_le_rpow_of_exponent_le hx1 matrixIdentity_56
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have hPowEqRpowNegOne : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have linearIndependentLePow : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg hT0Impl.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl, ← Real.rpow_neg_one T]; norm_num
    have b1Impl : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_402 hx1 hT (by norm_num) (by linarith)
    have b2Impl : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_402 hx1 hT (by norm_num) (by linarith)
    rw [hPowEqRpowNegOne] at b1Impl b2Impl
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left b1Impl hw
    have c2 := mul_le_mul_of_nonneg_left b2Impl hw
    have c3Impl := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, hLogLeLx, hn1, hSqrtIdentity_3, powBoundInProof_12, powDivisibility, mulLePow_6, addBound_23, oneBound_24, hT0Impl, powStrictBound_4, oneBound_20, cardBound_23, powBoundInProof_110, powBoundInProof_102, powBoundInProof_98, smallInProof, cardLePow_8, powBoundInProof_119, linearIndependentLePow, ?_⟩
  intro η hη hPowBound_101
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, hPowEqRpowNegOne]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    RpowInvRpowIsLittleOPowLogIdAtTopTheory.powBoundInProof_402 hx1 hT (by positivity) (by norm_num; linarith)
  have continuousLinearMapInProof : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt hPowBound_101
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hColIdentityNonneg : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg hT0Impl.le _) (Real.rpow_nonneg hT0Impl.le _)) (Real.sqrt_nonneg _)
  have hPowEqBy_668 : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hn0Impl hSqrtIdentity_3 _
  have hMulIdentityEqSqrt : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul hPowEqBy_668 (by linarith) hColIdentityNonneg (pow_nonneg hx0.le _)
  have c3Impl := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.MaxLeIffLogRpowTheory
