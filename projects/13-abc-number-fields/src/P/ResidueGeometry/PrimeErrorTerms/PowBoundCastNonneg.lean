import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData

theorem powBoundCastNonneg : ContainsSpecialLinearLamCondition := by
  intro A d n S b C J t hN hB
  have hByIdentity_5 := hB.powBoundInProof_9
  have hJ0Impl : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  obtain ⟨_, subIff_4, _⟩ := hB.hLe_6
  have hn0Impl : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLogIdentity_12 : (20:ℝ) ≤ t := by linarith
  have ht1Impl : (1:ℝ) ≤ t := by linarith
  have ht0Impl : (0:ℝ) < t := by linarith
  have hPowEqBy_109 : t ^ 500 ≤ J := by
    have hb := hB.hBBound
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Impl (by omega)
      _ ≤ J := hB.hPowLeJ
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hIdealEqBy _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl]; norm_num
  have vAdd_7 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl]; norm_num
  have hMapDivIdentity_4 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have hPowEqU : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have isLtInProof_6 : (S.ratFuncSubmodule : ℝ) ≤ w ^ 6 := by
    rw [hN.ratFuncSubmodule, ← vAdd_7]; exact Nat.floor_le (Real.rpow_nonneg hJ0Impl _)
  have ht2Impl : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ ht1Impl (by norm_num)) hPowEqBy_109
  have hByIdentity_2 : S.lamBinEntropy_2 ≤ 5 * J ^ 5 := by
    have hR2Impl : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
      calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) isLtInProof_6 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hX : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (S.ratFuncSubmodule : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul ht2Impl hR2Impl (by positivity) hJ0Impl
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJne : J ≠ 0 := hIdealEqBy.ne'
    show 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.TrdegOverCondition, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have htrImpl : S.algebraicIndependentEqZero ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hMapDivIdentity_4]
    show Real.sqrt (8 * S.ratFuncSubmodule * S.η) ≤ _
    rw [hN.η, ← hwJ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hwne : w ≠ 0 := hw0.ne'
    calc 8 * (S.ratFuncSubmodule : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨hByIdentity_2, htrImpl, ?_⟩
  intro p hp0 hp
  rw [hPowEqU] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have idealMembershipAddBound : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hLogIdentity_12 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at idealMembershipAddBound; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ ht1Impl (by norm_num)
        _ ≤ J := hPowEqBy_109
        _ = w ^ 24 := hwJ.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hPowIdentity_347 : 0 < w ^ 8 := by positivity
  have hPowEqOneLePow_32 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ ht1Impl
  have hPowIdentity_381 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hCastPosIdentity : 0 < q := by positivity
  have hByIdentity_278 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hq1Impl : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hByIdentity_278⟩ ⟨hCastPosIdentity.le, hByIdentity_278⟩ hp
  have mvPolynomialEval_43 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hInvLtOneOfOneLtIdentity : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwJ]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hCastPosIdentity) hInvLtOneOfOneLtIdentity
        _ ≤ t := hB.logBound_7
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq1Impl
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 hq1Impl.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hq1Impl.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hCastPosIdentity.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.memOfValuationLeOne) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.memOfValuationLeOne]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have httImpl : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left subIff_4 ht0Impl.le
    have hkeyImpl : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hkeyImpl hCastPosIdentity.le
    have hq2Impl : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hq2Impl]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hPowIdentity_347 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne)) ≤ S.lam / t ^ 6
  have hlam : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.memOfValuationLeOne))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end Arithmetic.E.PairMemDomUpperData
