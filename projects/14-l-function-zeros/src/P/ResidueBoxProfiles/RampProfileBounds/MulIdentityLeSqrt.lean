module
public import P.ResidueBoxFamilies.OrderReduction.SqrtMulIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.SumEqCard

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.InvRpowSqrtLeOneTheory

open ZeroFreeHalfPlane ArtinLSeries.CutOutInWeightImpl

theorem submoduleLePow_16 {submoduleInProof_3 D C h W ρ E T Θ : ℝ} {K : ℕ} (hSubmoduleNonneg_3 : 0 ≤ submoduleInProof_3) (hWt : submoduleInProof_3 ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (hC0Impl : 0 ≤ C) (hC : C ≤ Θ ^ K) (hPolynomialGtAlgebraMap : 0 ≤ W) (hW : W ≤ Θ ^ 2) (kInProof : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (hE0 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (differentiableOnEqExp : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    submoduleInProof_3 * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ hOneStrictBound_2
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hOneStrictBound_2) hTK
  have listHeightLog : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : submoduleInProof_3 * D ≤ H := by
    calc submoduleInProof_3 * D ≤ Θ * (h * Θ) := mul_le_mul hWt hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) listHeightLog
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC listHeightLog) hW hPolynomialGtAlgebraMap (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ kInProof (by positivity)
    have e3Impl : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := e3Impl
      _ = 4 * H := by rw [hH]; ring
  have hPowEqLeTrans_4 : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have expInProof_148 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have b1Impl : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left hPowEqLeTrans_4 listHeightLog
    have b2Impl : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) listHeightLog
    have hH0 : 0 ≤ H := by positivity
    nlinarith
  have subgroupInProof_18 : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hPowBound_3 : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) hPowEqLeTrans_4
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have c3Impl : T ≤ T ^ 4 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith
  have hExpBound_10 : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left hPowBound_3 (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have hH0 : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem submoduleLeAdd_9 {submoduleInProof_3 R1Impl D C h W ρ E T Θ : ℝ} (hWt : submoduleInProof_3 ≤ R1Impl) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (hE0 : 0 ≤ E) (hΘ : 100 ≤ Θ) (hExpBound_12 : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (differentiableOnEqExp : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    submoduleInProof_3 * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      R1Impl * D + (C + 1) * h * W * ρ * (E + 1) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by nlinarith) hExpBound_12
  have listHeightLog : 0 ≤ h := le_trans (by positivity) hh
  have a1 : submoduleInProof_3 * D ≤ R1Impl * D := mul_le_mul_of_nonneg_right hWt hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have b1Impl : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
    have b2Impl : 6 * Θ ≤ T ^ 2 := by nlinarith
    have b3Impl : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left b2Impl (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem mulLePow_99 {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have hT0Impl : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr hT0Impl.le)

theorem powBoundInProof_931 {carrierInProof o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    carrierInProof * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ carrierInProof * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := mulLePow_99 hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem powBoundInProof_729 {U Θ locInProof_64 : ℝ} (hl : locInProof_64 ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * locInProof_64 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sqrtLeMulIdentity {G M mulIdentity δ a c e b : ℝ} (hM : 1 ≤ M) (hG0Impl : 0 ≤ G) (hG : G ≤ M * mulIdentity ^ 2) (hMulIdentityEqSqrt : 1 ≤ mulIdentity)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * mulIdentity ≤
      M * (mulIdentity * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have hM0Impl : 0 ≤ M := by linarith
  have hOneLeSM : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have hSqrtEqCard : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0Impl
  have hsG : Real.sqrt G ≤ Real.sqrt M * mulIdentity := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ mulIdentity), ← Real.sqrt_mul hM0Impl]; exact Real.sqrt_le_sqrt hG
  have hPowEqLeSelfPow_24 : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0Impl
  have hSqrtEqSqrtNonneg_6 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination hPowEqLeSelfPow_24
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * mulIdentity * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * mulIdentity) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * mulIdentity * s := by ring
      _ = 2 * M * mulIdentity * s := by rw [hSqrtEqCard]
  have e3Impl : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * mulIdentity * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [hSqrtEqCard]; gcongr
      _ ≤ 10 * M * mulIdentity * s := by nlinarith [mul_nonneg (mul_nonneg hM0Impl hs0) (sub_nonneg.mpr hMulIdentityEqSqrt)]
  rw [e1]
  nlinarith

theorem powLeS0 {M T S s0 : ℝ} (hT : 1 ≤ T) (hM0Impl : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : toFunToLex (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have hT0Impl : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ hT0Impl (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow hT0Impl.le, Real.rpow_neg hT0Impl.le]
  unfold toFunToLex
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem sqrtBound_6 {sc : UltrafilterTendstoAtTopRepData} {η P : ℝ} (hT : 1 ≤ sc.T) (hValueNonneg_21 : 0 < η) (hOneBound_22 : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * ResidueFamilyEstimates.oneInProof sc 9 ≤ η) :
    ResidueFamilyEstimates.oneInProof sc 4 ≤ Real.sqrt η / 200 ∧ ResidueFamilyEstimates.artinLSeries_4 sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have hT0Impl : 0 < sc.T := by linarith
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hExpEqBy_11 : ResidueFamilyEstimates.oneInProof sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hValueNonneg_21.le
  have hSupportMembership_2 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact hOneBound_22
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have ltTransPolynomialIdentityLt : sc.T ^ (-(3 / 4 : ℝ)) ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 9 := RpowNegOneStopTheory.analyticAtBound hT (by norm_num)
  have h3 : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 9 := RpowNegOneStopTheory.analyticAtBound hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem mulIdentityLeSqrt {mulIdentity n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (hMulIdentityNonneg : 0 ≤ mulIdentity) (hMulIdentityEqSqrt : mulIdentity ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    mulIdentity * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have hinImpl : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have hLogEqAddNonneg : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ mulIdentity * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left hinImpl hMulIdentityNonneg
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right hMulIdentityEqSqrt hLogEqAddNonneg
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end ArtinLSeries.CutOutInWeightImpl.PermCondition.InvRpowSqrtLeOneTheory

end
