module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.DivAddHoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

private lemma powBoundInProof_1823 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hbig : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem sqrtLeAdd {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (hLogLePow_14 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (ResidueFamilyEstimates.oneInProof sc 1 + 30 / t)) +
        ResidueFamilyEstimates.oneInProof sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * ResidueFamilyEstimates.oneInProof sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨coefficientNormInProof_3, -, he⟩ := hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  set o := o₁ sc with inlLogInr
  set s := Real.sqrt (M : ℝ) with hsdef
  set p := Real.sqrt (P : ℝ) with hSpanIdentity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [hsdef]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have hPowBound_76 : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have hOneLeSM : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have hONonneg_2 : 0 < o := by rw [inlLogInr, o₁, ResidueFamilyEstimates.oneInProof]; exact Real.rpow_pos_of_pos hT0Impl _
  have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have ht0Impl : (0 : ℝ) < t := lt_of_lt_of_le hExpBound_10 ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [inlLogInr, o₁, ResidueFamilyEstimates.oneInProof]; norm_num
  have hE1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
  have hE2Impl : ResidueFamilyEstimates.oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
  have hMap_3 : ResidueFamilyEstimates.oneInProof sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
  have k1Impl : ResidueFamilyEstimates.oneInProof sc 1 ≤ o / 10 ^ 5 := by rw [hE1, ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have k2Impl : ResidueFamilyEstimates.oneInProof sc 2 ≤ o / 10 ^ 5 := by rw [hE2Impl, ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have k3 : ResidueFamilyEstimates.oneInProof sc 3 ≤ o / 10 ^ 5 := by rw [hMap_3, ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have hPowEqBy_449 : M * ResidueFamilyEstimates.oneInProof sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [hE1]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hT0Impl]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have hPowEqBy_583 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right hLogLePow_14 (Real.rpow_nonneg hT0Impl.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hT0Impl]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have hPowEqBy_318 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have h10Impl : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg hT0Impl.le, h10Impl, one_div]
      exact inv_anti₀ hExpBound_10 ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hT0Impl]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact powBoundInProof_1823 coefficientNormInProof_3 (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr ht0Impl.le
  have hPowEqDivEqMulInv : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact hPowEqBy_318
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans hOneLeSM) hu
  have f3Impl : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have f4 : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have f5 : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 hONonneg_2.le
  have pairIdentity_2 : o ≤ s * o := le_mul_of_one_le_left hONonneg_2.le hs1
  have valueEqZero_24 : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have subgroupRelFderivIdentity : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : ResidueFamilyEstimates.oneInProof sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right k1Impl hs0.le
  have g2 : ResidueFamilyEstimates.oneInProof sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right k2Impl hs0.le
  have continuousLinearMapInProof : ResidueFamilyEstimates.oneInProof sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right k3 hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [hONonneg_2]) (by linarith [hPowEqBy_583])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hPowEqBy_449 g1 g2 continuousLinearMapInProof hmax
  linarith [hPowEqBy_449, g1, g2, continuousLinearMapInProof, hmax, f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity, hPowEqDivEqMulInv]

end ArtinLSeries.BoxShearEstimates.DivAddHoTheory
