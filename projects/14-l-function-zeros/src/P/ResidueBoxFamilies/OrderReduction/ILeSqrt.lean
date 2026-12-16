module

public import P.ResidueBoxFamilies.OrderReduction.TopValLt

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ValLtAddMulDivLeftTheory

open ZeroFreeHalfPlane

set_option maxHeartbeats 800000 in
theorem iLeSqrt {T Θ θ I R P S ν C : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ 3000 ≤ T)
    (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ 5 * Θ) (hI0 : 0 ≤ I) (hI : I ≤ 2 * Θ ^ 2) (hR0Impl : 0 ≤ R)
    (hP : 4 * R * T ^ 20 ≤ P) (hP0 : 0 < P) (hS0 : 0 ≤ S) (hS : S ≤ I * T ^ (1 / 1000 : ℝ))
    (realInProof_32 : 0 ≤ ν) (hν : ν * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) / 2) (hC0Impl : 0 ≤ C) (hC : C ≤ Θ) :
    I ≤ T ^ (1 / 1000 : ℝ) ∧ 0 ≤ I * R / P ∧ I * R / P ≤ 1 ∧
      θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) + θ * 8 * toFunToLex (I * R / P) S +
          2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) := by
  have hPowEqPowSucc_6 : (16 : ℝ) ≤ T := by
    refine le_trans ?_ hT
    calc (16 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  clear hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = I * R / P := ⟨_, rfl⟩
  rw [← hu] at hS hν ⊢
  rw [← hτ]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hT0Impl.le _
  have hAevalGtElim : 0 ≤ Q := hQ ▸ Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_60 : u ^ 1000 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le,
      show (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hMapSubLeIdentity : Q ^ 4 = T := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hQ2Impl : 2 ≤ Q := by
    have expInProof_148 : (2 : ℝ) ^ 4 ≤ Q ^ 4 := by
      rw [hMapSubLeIdentity]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hAevalGtElim (by norm_num)).1 expInProof_148
  have hQ1Impl : 1 ≤ Q := by linarith
  have hQPos : 0 < Q := by linarith
  have hMulLeU : Θ ^ 3 ≤ u := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hFrameIdentity_4 3) hu0 (n := 1000) (by norm_num)).1 ?_
    calc (Θ ^ 3) ^ 1000 = Θ ^ 3000 := by ring
      _ ≤ T := hPowBound_3
      _ = u ^ 1000 := hPowIdentity_60.symm
  have hCastRingHomEqMvPolynomial : u ≤ Q := by
    refine (pow_le_pow_iff_left₀ hu0 hAevalGtElim (n := 1000) (by norm_num)).1 ?_
    rw [hPowIdentity_60, ← hMapSubLeIdentity]
    exact pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hu3 : u ^ 3 ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hu0 3) (pow_nonneg hAevalGtElim 2) (n := 1000) (by norm_num)).1 ?_
    calc (u ^ 3) ^ 1000 = (u ^ 1000) ^ 3 := by ring
      _ = Q ^ 12 := by rw [hPowIdentity_60, ← hMapSubLeIdentity]; ring
      _ ≤ Q ^ 2000 := pow_le_pow_right₀ hQ1Impl (by norm_num)
      _ = (Q ^ 2) ^ 1000 := by ring
  have hPowEqBy_456 : I ≤ Θ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg Θ) (show (0 : ℝ) ≤ Θ - 2 by linarith)]
  have hSupportMonomialIdentity : I ≤ u := hPowEqBy_456.trans hMulLeU
  have hIQ : I ≤ Q := hSupportMonomialIdentity.trans hCastRingHomEqMvPolynomial
  have inlInProof_57 : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg hI0 hR0Impl) hP0.le
  have hPBound_7 : τ * (4 * T ^ 20) ≤ I := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hI0]
  have hW : 4 * (τ * Q ^ 79) ≤ 1 := by
    have h1 : Q * (4 * (τ * Q ^ 79)) ≤ Q * 1 := by
      have e : τ * (4 * T ^ 20) = Q * (4 * (τ * Q ^ 79)) := by rw [← hMapSubLeIdentity]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hQPos
  have hPolynomialGtAlgebraMap : 0 ≤ τ * Q ^ 79 := mul_nonneg inlInProof_57 (pow_nonneg hAevalGtElim 79)
  have hLe_10 : τ ≤ τ * Q ^ 79 := le_mul_of_one_le_right inlInProof_57 (one_le_pow₀ hQ1Impl)
  have extInProof_25 : S ≤ Q ^ 2 := by
    have : I * u ≤ Q * Q := mul_le_mul hIQ hCastRingHomEqMvPolynomial hu0 hAevalGtElim
    nlinarith
  have hSMembership_3 : τ * S * Q ^ 4 ≤ 1 := by
    have h1 : τ * S * Q ^ 4 ≤ τ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left extInProof_25 inlInProof_57) (pow_nonneg hAevalGtElim 4)
    have h2 : τ * Q ^ 2 * Q ^ 4 ≤ τ * Q ^ 79 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1Impl (by norm_num)) inlInProof_57
    linarith
  have ha0 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg inlInProof_57 _
  have ha4 : (τ ^ ((3 : ℝ) / 4)) ^ 4 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul inlInProof_57,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have fixInProof_2 : τ ^ ((3 : ℝ) / 4) * Q ^ 4 ≤ 1 := by
    have h : (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 ≤ 1 ^ 4 := by
      calc (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 = τ ^ 3 * Q ^ 16 := by rw [mul_pow, ha4]; ring
        _ ≤ τ ^ 3 * Q ^ 237 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1Impl (by norm_num)) (pow_nonneg inlInProof_57 3)
        _ = (τ * Q ^ 79) ^ 3 := by ring
        _ ≤ 1 := pow_le_one₀ hPolynomialGtAlgebraMap (by linarith)
        _ = 1 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 (pow_nonneg hAevalGtElim 4)) zero_le_one (by norm_num)).1 h
  have hk : toFunToLex τ S ≤ 1 / Q := by
    have hx : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2 ≤ 1 := by
      have h4 : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 ≤ 4 := by
        have e : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4
            = 3 * (τ ^ ((3 : ℝ) / 4) * Q ^ 4) + τ * S * Q ^ 4 := by ring
        linarith
      have hSquarefreeEqBy : 4 ≤ Q ^ 2 := by nlinarith
      have h5 : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2) ≤ Q ^ 2 * 1 := by
        have e : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2)
            = (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 := by ring
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    unfold toFunToLex
    calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ Real.sqrt ((1 / Q) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
          exact hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have differentiableOnEqExp : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hMulLeMulOfNonnegLeftIdentity_67 : ν ≤ u := by nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp.le realInProof_32]
  have hCuImpl : C ≤ u := by
    have : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    linarith
  have h3 : Real.sqrt (I * (C * ν / T)) ≤ 1 / Q := by
    have hPowEqBy_341 : I * C * ν ≤ Q ^ 2 := by
      have h1 : I * C * ν ≤ u * u * u :=
        mul_le_mul (mul_le_mul hSupportMonomialIdentity hCuImpl hC0Impl hu0) hMulLeMulOfNonnegLeftIdentity_67 realInProof_32 (mul_nonneg hu0 hu0)
      have e : u * u * u = u ^ 3 := by ring
      linarith
    have hx : I * (C * ν / T) ≤ (1 / Q) ^ 2 := by
      rw [div_pow, one_pow, ← hMapSubLeIdentity, show I * (C * ν / Q ^ 4) = (I * C * ν) / Q ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc I * C * ν * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right hPowEqBy_341 (sq_nonneg Q)
        _ = 1 * Q ^ 4 := by ring
    calc Real.sqrt (I * (C * ν / T)) ≤ Real.sqrt ((1 / Q) ^ 2) := Real.sqrt_le_sqrt hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have hsIImpl : Real.sqrt I ≤ 2 * Θ := by
    calc Real.sqrt I ≤ Real.sqrt ((2 * Θ) ^ 2) := Real.sqrt_le_sqrt (by
          have e : (2 * Θ) ^ 2 = 4 * Θ ^ 2 := by ring
          have := sq_nonneg Θ
          linarith)
      _ = 2 * Θ := Real.sqrt_sq (by linarith)
  have hMatrixIdentity_24 : T ^ (-(1 / 4 : ℝ)) = 1 / Q := by rw [hQ, Real.rpow_neg hT0Impl.le, inv_eq_one_div]
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ 1 / Q := by
    rw [← hMatrixIdentity_24]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hExpEqBy_4 : 1 / Q ≤ T ^ (-(1 / 81 : ℝ)) := by
    rw [← hMatrixIdentity_24]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have he0 : 0 ≤ 1 / Q := by positivity
  refine ⟨hSupportMonomialIdentity, inlInProof_57, by linarith, ?_⟩
  have b1Impl : θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) ≤ (5 * Θ) * (1 / Q * (2 * Θ)) :=
    mul_le_mul hθ (mul_le_mul h13 hsIImpl (Real.sqrt_nonneg _) he0)
      (mul_nonneg (Real.rpow_nonneg hT0Impl.le _) (Real.sqrt_nonneg _)) (by linarith)
  have b2Impl : θ * 8 * toFunToLex τ S ≤ (5 * Θ) * 8 * (1 / Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ (by norm_num)) hk (Real.sqrt_nonneg _) (by linarith)
  have b3Impl : 2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ 2 * ((5 * Θ) * (1 / Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ h3 (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have relIndexInProof_2 : 10 * Θ ^ 2 + 50 * Θ ≤ Θ ^ 10 := by
    have hTBound_3 : Θ ≤ Θ ^ 2 := by
      calc Θ = Θ * 1 := (mul_one Θ).symm
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hOneStrictBound_2 hFrameIdentity_4
        _ = Θ ^ 2 := (sq Θ).symm
    have hPowLeT_4 : (60 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
    have h1 : 60 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right hPowLeT_4 (sq_nonneg Θ)
    have e : Θ ^ 10 = Θ ^ 8 * Θ ^ 2 := by ring
    linarith only [h1, e, hTBound_3]
  have hfin : (10 * Θ ^ 2 + 50 * Θ) * (1 / Q) ≤ Θ ^ 10 * (1 / Q) := mul_le_mul_of_nonneg_right relIndexInProof_2 he0
  have hlast : Θ ^ 10 * (1 / Q) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) :=
    mul_le_mul_of_nonneg_left hExpEqBy_4 (pow_nonneg hFrameIdentity_4 10)
  linarith only [b1Impl, b2Impl, b3Impl, hfin, hlast]

end ArtinLSeries.Filter.ValLtAddMulDivLeftTheory
