module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.CeilNonnegHxposTheory

theorem sqrtLeR {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (coefficientNormInProof : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (hOneBound_45 : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (hL0Impl : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have varsX : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [varsX] at hR
  have kInProof : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases kInProof with kInProof | kInProof
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg kInProof.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have hs2Impl : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le hOneBound_45 (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ hs2Impl).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have e3Impl : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL hL0Impl (by positivity)
  have e4 : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have e5 : 1 / T ≤ 1 := (div_le_one hT0Impl).mpr coefficientNormInProof
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have ecInProof_2 : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right ecInProof_2 (by positivity : (0 : ℝ) ≤ x ^ 7)
  have f3Impl := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have h10Impl : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have f4 := mul_le_mul_of_nonneg_left h10Impl (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem sqrtBound_70 {x A ε o T Φ F c c' w oneMemPow : ℝ} (castInProof_2 a : ℕ) (hx : 10000 ≤ x) (coefficientNormInProof : 1 ≤ T)
    (hw : x ^ (castInProof_2 + a + 6) ≤ w) (hwTImpl : w ≤ T) (hw2Impl : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ castInProof_2) (ho : o ≤ w⁻¹) (hPrimrecSuccIdentity : oneMemPow = w⁻¹) (castAddCard : 1 ≤ Φ) (hPowBound_123 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + oneMemPow + oneMemPow + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have hSymIdentity_3 : 0 ≤ w⁻¹ := by positivity
  have hSqrtEqSqrtPos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0Impl
  have hZ0 : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have hAlgebraMapEqBy : (x ^ castInProof_2)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have hPowEqMono_9 : ε ≤ x ^ (-A) / x := by
    refine hSubMemPow.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have infinitePlaceInProof_41 : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt infinitePlaceInProof_41
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + oneMemPow + oneMemPow ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul hPowEqMono_9 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) hZ0.le
      linarith
    rw [hPrimrecSuccIdentity]
    linarith
  have hPointSubmoduleBound : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 hwTImpl
  have onePointZMod_41 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 hw2Impl) (by positivity) (by linarith)
  have hGetIdentity : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hPointSubmoduleBound (by linarith)
  have hkeyImpl : 26 * Φ * x ^ castInProof_2 ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have memComplSingletonIff_7 : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left memComplSingletonIff_7 (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ castInProof_2)
    linarith
  have hPowEqBy_568 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ castInProof_2 := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ castInProof_2)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ castInProof_2)⁻¹ / 2 * (26 * Φ * x ^ castInProof_2) ≤ (x ^ castInProof_2)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left hkeyImpl (by positivity)
      have h3 : (x ^ castInProof_2)⁻¹ / 2 * (26 * Φ * x ^ castInProof_2) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have hMapMulDistinct : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt castAddCard
  have hsum : ε * Real.sqrt (c / c') + oneMemPow + oneMemPow + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right hSymIdentity_3 hMapMulDistinct
    linarith
  have continuousLinearMapInProof : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) hMapMulDistinct
  have subgroupInProof_2 : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have decayLog := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right castAddCard hSymIdentity_3) (Real.sqrt_nonneg Φ)
  linarith

theorem artinLSeries_56 {H T : ℝ} {ω : ZeroFreeHalfPlane.TotalDegreeRegularCondition} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    ArtinLSeries.FamilyOperations.ElimBoundHRData ((H * T) ^ 2) T (1 / T) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have expInProof_149 : 1 ≤ H := le_trans (one_le_pow₀ coefficientNormInProof) hH
  have hScEqLeMulOfOneLeLeft : T ≤ H * T := le_mul_of_one_le_left hT0Impl.le expInProof_149
  have hScEqCoefficientNorm : 1 ≤ H * T := coefficientNormInProof.trans hScEqLeMulOfOneLeLeft
  have hPowEqBy_535 : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hScEqCoefficientNorm (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (hScEqLeMulOfOneLeLeft.trans hPowEqBy_535)), le_trans (by norm_num) hT, hScEqLeMulOfOneLeLeft.trans hPowEqBy_535, ?_,
    le_rfl, (div_le_one hT0Impl).mpr coefficientNormInProof, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem powBoundInProof_304 {x T : ℝ} (hx1 : 1 ≤ x) (hT0Impl : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow hT0Impl.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem powLeT_2 {T : ℝ} (hT0Impl : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have hPowIdentity_60 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [hPowIdentity_60] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem sqrtBound_45 {x A ε o T Φ F c c' oneMemPow : ℝ} (castInProof_2 a : ℕ) (hx : 10000 ≤ x) (coefficientNormInProof : 1 ≤ T)
    (hw : x ^ (castInProof_2 + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ x ^ (-(A + 1))) (hA : A ≤ castInProof_2)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (hPrimrecSuccIdentity : oneMemPow = T ^ (-((1 / 3 : ℝ) ^ 5))) (castAddCard : 1 ≤ Φ) (hPowBound_123 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + oneMemPow + oneMemPow + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have hwTImpl : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one _
  have hw2Impl : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hInlLogIdentity : oneMemPow = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [hPrimrecSuccIdentity, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg hT0Impl.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg hT0Impl.le]
    exact inv_anti₀ hw0 hw2Impl
  refine sqrtBound_70 castInProof_2 a hx coefficientNormInProof hw hwTImpl ?_ hε0 hSubMemPow hA ho' hInlLogIdentity castAddCard hPowBound_123 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact hw2Impl

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.CeilNonnegHxposTheory
