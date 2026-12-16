module

public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem heightImpl {a ρ rr ν o matrixE M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (algebraMapInProof_148 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (realInProof_32 : 0 ≤ ν) (hPowLeMul_3 : ν ^ 2 ≤ M * matrixE) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1)
    (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hLe_139 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (hMulBound_38 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (matrixE + 1) := by
  have hT := b.tEqLeSelfPowLe
  have hh1Impl := b.oneLeH
  have hΘ := b.leTransLe
  have hPowEqBy_32 := b.kBound_4
  have hK1 := b.hOneLeK
  have hK0 : 0 ≤ K := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  have hTransLeIdentity : 0 ≤ |C₁| := abs_nonneg _
  have hLe_102 : 0 ≤ matrixE := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have hCardEqCardPosIff : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (matrixE + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCardEqCardPosIff algebraMapInProof_148) (by linarith)
  have hPowBound_126 : h ≤ h * M' * ρ * (matrixE + 1) := by
    have e : h * M' * ρ * (matrixE + 1) = h * (M' * ρ * (matrixE + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have hClosedBallMembership : 0 ≤ h * M' * ρ * (matrixE + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have hPrimrecSuccIdentity_2 : o ^ 2 ≤ 1 := by nlinarith
  have hMulEqMulNonneg_57 : 0 ≤ M * matrixE := mul_nonneg (by linarith) hLe_102
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (matrixE + 1) := by nlinarith
  have hAddIdentity_450 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (matrixE + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (matrixE + 1)) :=
          mul_le_mul_of_nonneg_left hS hAddIdentity_450
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (matrixE + 1)) := by ring
  have ht1Impl : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (matrixE + 1))) := by
    have hAevalGtElim : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg hAddIdentity_450 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hAevalGtElim
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (matrixE + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) hTransLeIdentity
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (matrixE + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have hPowEqPowPos_2 : 0 ≤ Θ ^ 4 := pow_nonneg hFrameIdentity_4 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hPowEqPowPos_2) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right hPowEqBy_32 hPowEqPowPos_2]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul hPowEqBy_32 s0 hpos hFrameIdentity_4
    have s3Impl : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have s4Impl : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg hFrameIdentity_4 7)
    have cardGt : 0 ≤ Θ ^ 7 := pow_nonneg hFrameIdentity_4 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have hPowIdentity_810 : Θ ^ 8 ≤ h := ((b.powLeS_6 (by norm_num)).trans b.sLeT).trans b.tLeH
  have ht2Impl : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (matrixE + 1) := by
    rcases hLe_139 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact hClosedBallMembership
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left algebraMapInProof_148 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.tLeH]
    have hL0Impl : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.mulPos_4.ne'] at l1
      have l2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.logBound_214, b.hLe_14, b.hLe_20]
    have hRD : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have hFinrankIdentity_48 : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have hY0Impl : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg hFinrankIdentity_48 hL0Impl
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul hRD hL hL0Impl (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg hFrameIdentity_4 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) hY0Impl
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY hY0Impl hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (matrixE + 1) := (hb2.trans hPowIdentity_810).trans hPowBound_126
  have hLogEqLogNonneg_62 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hh1Impl (one_le_pow₀ (by linarith)))
  have hLogBound_47 : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.mulPos_4.ne' (by linarith)]
    linarith [b.logBound_214, b.logBound_211, b.hLe_14]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have hr2Impl : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.hLe_14, b.hLe_20]) 2
  have subgroupInProof_18 : 0 ≤ T ^ 6 := pow_nonneg hT0Impl 6
  have hZ0 : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) subgroupInProof_18) hLogEqLogNonneg_62
  have hZImpl : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hr2Impl subgroupInProof_18) hLogBound_47 hLogEqLogNonneg_62 (mul_nonneg (sq_nonneg _) subgroupInProof_18)
  have coeffInProof_53 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have hPowEqLeTrans : 0 ≤ Θ ^ 3 := pow_nonneg hFrameIdentity_4 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hPowEqBy_32 hPowEqLeTrans
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have e5 : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [e5]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg hFrameIdentity_4 hPowEqLeTrans)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.powLeS_6 (by norm_num)
    have h8Impl : 8 * K * Θ ^ 3 ≤ T := by linarith [b.sLeT]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right h8Impl subgroupInProof_18
      _ = T ^ 7 := by ring
  have hLe_56 : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.hPowLeH
  have addBound_7 : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (matrixE + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) hZ0
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ hZImpl hZ0 hK0
      _ ≤ h * M' * ρ * (matrixE + 1) := (coeffInProof_53.trans hLe_56).trans hPowBound_126
  have eRImpl : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (matrixE + 1) =
      9 * (|C₁| * (h * M' * ρ * (matrixE + 1))) + |C₃| * (h * M' * ρ * (matrixE + 1)) + 2 * (h * M' * ρ * (matrixE + 1)) := by
    ring
  rw [eRImpl]
  have p1 := mul_nonneg hTransLeIdentity hClosedBallMembership
  have p2 := mul_nonneg (abs_nonneg C₃) hClosedBallMembership
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base
