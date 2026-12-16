module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.ClearValueLogLeSelfTheory

theorem isAlgebraicLeAffineHeight {ε A S Λ τ : ℝ} (hε : ε ≤ 1 / 2) (hΛ : 0 < Λ) (hτ : 0 ≤ τ)
    (hbig : 8 * S * (4 * |A| + 4) ≤ τ ^ 2 * Λ) :
    ∃ K : ℝ, 0 < K ∧ ε + A / (K * Λ) < 1 ∧ √(8 * S * K) ≤ τ := by
  have hM : 0 < 4 * |A| + 4 := by positivity
  refine ⟨(4 * |A| + 4) / Λ, div_pos hM hΛ, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hΛ.ne']
    have h1 : A / (4 * |A| + 4) ≤ |A| / (4 * |A| + 4) :=
      div_le_div_of_nonneg_right (le_abs_self A) hM.le
    have h2 : |A| / (4 * |A| + 4) < 1 / 2 := by
      rw [div_lt_iff₀ hM]; nlinarith [abs_nonneg A]
    linarith
  · have h3 : 8 * S * ((4 * |A| + 4) / Λ) ≤ τ ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hΛ]; exact hbig
    calc √(8 * S * ((4 * |A| + 4) / Λ)) ≤ √(τ ^ 2) := Real.sqrt_le_sqrt h3
      _ = τ := Real.sqrt_sq hτ

theorem divisorsImageLePow_3 {T G σ' dEqAdd divisorsImage Λ t S : ℝ} {c c₂ : ℕ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hσ : 1 ≤ σ')
    (flipApply : 1 ≤ dEqAdd) (hCardLeR : dEqAdd ≤ 2 * (σ' * G * T) ^ 8) (hDivisorsImageNonneg : 0 ≤ divisorsImage) (numInProof_5 : divisorsImage ≤ 4 * (σ' * G * T) ^ 23)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (hc : 46 + 3 * c₂ ≤ c) (ht : t = (T ^ c₂)⁻¹) (hS : S = 2 * dEqAdd + G ^ 4 + 2) :
    8 * S * (4 * |2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) +
      (divisorsImage + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) + G ^ 20 + 2000 * S * (2 * S / t))| + 4)
      ≤ t ^ 2 * Λ := by
  set X := σ' * G * T with hX
  clear_value X
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have isometryInProof_8 : T ≤ X := by
    have : T ≤ σ' * G * T := by nlinarith [mul_le_mul hσ hG1Impl zero_le_one (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have hGX : G ≤ X := by
    have : G ≤ σ' * G * T := by nlinarith [mul_le_mul hσ coefficientNormInProof zero_le_one (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have hX1 : (1 : ℝ) ≤ X := coefficientNormInProof.trans isometryInProof_8
  have hMulLeMulLeftIdentity : (10000 : ℝ) ≤ X := by
    have : (10000 : ℝ) ≤ σ' * G * T := by nlinarith [mul_le_mul hσ (by linarith : (100:ℝ) ≤ G) (by norm_num) (by linarith : (0:ℝ) ≤ σ')]
    simpa [hX] using this
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have finrankEqSubmodule : ∀ a b : ℕ, a ≤ b → X ^ a ≤ X ^ b := fun a b h => pow_le_pow_right₀ hX1 h
  have hLogNonneg : 0 ≤ Real.log (2 * dEqAdd) := Real.log_nonneg (by linarith)
  have differentiableOnEqExp : Real.log (2 * dEqAdd) ≤ 2 * dEqAdd := Real.log_le_self (by linarith)
  have e8 : dEqAdd ≤ 2 * X ^ 8 := hCardLeR
  have hT2Impl : T ^ 2 ≤ X ^ 8 := (pow_le_pow_left₀ (by linarith) isometryInProof_8 2).trans (finrankEqSubmodule 2 8 (by norm_num))
  have subgroupInProof_13 : G ^ 4 ≤ X ^ 8 := (pow_le_pow_left₀ (by linarith) hGX 4).trans (finrankEqSubmodule 4 8 (by norm_num))
  have hPowEqPowLePowLeft_2 : G ^ 20 ≤ X ^ 20 := pow_le_pow_left₀ (by linarith) hGX 20
  have hPowEqOneLePow_3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
  have hsum : T ^ 2 + Real.log (2 * dEqAdd) ≤ 5 * X ^ 8 := by linarith
  have hDistEqBy_2 : dEqAdd ^ 2 ≤ 4 * X ^ 16 := by
    have := pow_le_pow_left₀ (by linarith) e8 2
    calc dEqAdd ^ 2 ≤ (2 * X ^ 8) ^ 2 := this
      _ = 4 * X ^ 16 := by ring
  have hB : 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) ≤ 40000 * X ^ 24 := by
    have h1 : 0 ≤ T ^ 2 + Real.log (2 * dEqAdd) := by positivity
    calc 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) ≤ 2000 * (4 * X ^ 16) * (5 * X ^ 8) := by
          gcongr
      _ = 40000 * X ^ 24 := by ring
  have hCorollariesBound : divisorsImage ≤ 4 * X ^ 24 := numInProof_5.trans (by linarith [finrankEqSubmodule 23 24 (by norm_num)])
  have hRT : dEqAdd ^ 2 * T ^ 2 ≤ 4 * X ^ 24 := by
    calc dEqAdd ^ 2 * T ^ 2 ≤ (4 * X ^ 16) * X ^ 8 := by gcongr
      _ = 4 * X ^ 24 := by ring
  have hLogIdentity_48 : 2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) ≤ 4 * X ^ 8 * (40004 * X ^ 24) := by
    have h0 : 0 ≤ divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) := by positivity
    exact mul_le_mul (by linarith) (by linarith) h0 (by positivity)
  have frameInProof_11 : S ≤ 7 * X ^ 8 := by rw [hS]; linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have htposImpl : 0 < t := by rw [ht]; positivity
  have hAlgOfSizeIdentity : t⁻¹ = T ^ c₂ := by rw [ht, inv_inv]
  have isPreconnectedInProof_12 : T ^ c₂ ≤ X ^ c₂ := pow_le_pow_left₀ (by linarith) isometryInProof_8 c₂
  have extInProof_4 : 2000 * S * (2 * S / t) ≤ 4000 * (49 * X ^ 16) * X ^ c₂ := by
    have : 2000 * S * (2 * S / t) = 4000 * S ^ 2 * t⁻¹ := by field_simp; ring
    rw [this, hAlgOfSizeIdentity]
    have hS2 : S ^ 2 ≤ 49 * X ^ 16 := by
      calc S ^ 2 ≤ (7 * X ^ 8) ^ 2 := pow_le_pow_left₀ hS0 frameInProof_11 2
        _ = 49 * X ^ 16 := by ring
    gcongr
  have hP : ∀ a : ℕ, a ≤ 32 → X ^ a ≤ X ^ (32 + c₂) := fun a ha => finrankEqSubmodule a _ (by omega)
  have hXc : X ^ 16 * X ^ c₂ ≤ X ^ (32 + c₂) := by rw [← pow_add]; exact finrankEqSubmodule _ _ (by omega)
  have hA0Impl : 0 ≤ 2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) +
      (divisorsImage + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) + G ^ 20 + 2000 * S * (2 * S / t)) := by
    have : 0 ≤ 2000 * S * (2 * S / t) := by positivity
    positivity
  rw [abs_of_nonneg hA0Impl]
  have hA : 2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) +
      (divisorsImage + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) + G ^ 20 + 2000 * S * (2 * S / t)) ≤
      400000 * X ^ (32 + c₂) := by
    have h32 : 4 * X ^ 8 * (40004 * X ^ 24) = 160016 * X ^ 32 := by ring
    have a1 := hP 32 le_rfl
    have a2 := hP 24 (by norm_num)
    have a3 := hP 20 (by norm_num)
    have h4 : 4000 * (49 * X ^ 16) * X ^ c₂ = 196000 * (X ^ 16 * X ^ c₂) := by ring
    linarith [hLogIdentity_48, hCorollariesBound, hRT, hB, hPowEqPowLePowLeft_2, extInProof_4, hXc, h32, h4]
  have hX2 : (100000000 : ℝ) ≤ X ^ 2 := by
    calc (100000000 : ℝ) = 10000 ^ 2 := by norm_num
      _ ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hMulLeMulLeftIdentity 2
  have hM : 4 * (400000 * X ^ (32 + c₂)) + 4 ≤ X ^ (34 + c₂) := by
    have e1 : X ^ (34 + c₂) = X ^ 2 * X ^ (32 + c₂) := by rw [show 34 + c₂ = 2 + (32 + c₂) by omega, pow_add]
    have h1 : (1 : ℝ) ≤ X ^ (32 + c₂) := one_le_pow₀ hX1
    rw [e1]
    calc 4 * (400000 * X ^ (32 + c₂)) + 4 ≤ 100000000 * X ^ (32 + c₂) := by linarith
      _ ≤ X ^ 2 * X ^ (32 + c₂) := mul_le_mul_of_nonneg_right hX2 (by positivity)
  have hL : 8 * S * (4 * (2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) +
      (divisorsImage + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) + G ^ 20 + 2000 * S * (2 * S / t))) + 4) ≤
      X ^ (44 + c₂) := by
    have e1 : X ^ (44 + c₂) = X ^ 10 * X ^ (34 + c₂) := by rw [show 44 + c₂ = 10 + (34 + c₂) by omega, pow_add]
    have h10Impl : 56 * X ^ 8 ≤ X ^ 10 := by
      have e2 : X ^ 10 = X ^ 2 * X ^ 8 := by rw [← pow_add]
      rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hq : 0 ≤ 4 * (2 * dEqAdd * (divisorsImage + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) +
      (divisorsImage + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) + G ^ 20 + 2000 * S * (2 * S / t))) + 4 := by
      linarith
    calc _ ≤ 8 * (7 * X ^ 8) * X ^ (34 + c₂) := by gcongr; linarith
      _ = 56 * X ^ 8 * X ^ (34 + c₂) := by ring
      _ ≤ X ^ 10 * X ^ (34 + c₂) := by gcongr
      _ = X ^ (44 + c₂) := e1.symm
  have hR : X ^ (44 + c₂) ≤ t ^ 2 * Λ := by
    have hPowIdentity_417 : X ^ (44 + 3 * c₂) ≤ X ^ c := finrankEqSubmodule _ _ (by omega)
    have e1 : X ^ (44 + 3 * c₂) = X ^ (44 + c₂) * (X ^ c₂) ^ 2 := by
      rw [← pow_mul, ← pow_add, show 44 + c₂ + c₂ * 2 = 44 + 3 * c₂ by omega]
    have ht2Impl : t ^ 2 * (T ^ c₂) ^ 2 = 1 := by rw [ht, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have hPowEqPowLePowLeft_19 : (T ^ c₂) ^ 2 ≤ (X ^ c₂) ^ 2 := pow_le_pow_left₀ (by positivity) isPreconnectedInProof_12 2
    have hmainImpl : X ^ (44 + c₂) * (T ^ c₂) ^ 2 ≤ Λ := by
      calc X ^ (44 + c₂) * (T ^ c₂) ^ 2 ≤ X ^ (44 + c₂) * (X ^ c₂) ^ 2 := by gcongr
        _ = X ^ (44 + 3 * c₂) := e1.symm
        _ ≤ X ^ c := hPowIdentity_417
        _ ≤ Λ := hΛ
    calc X ^ (44 + c₂) = X ^ (44 + c₂) * (t ^ 2 * (T ^ c₂) ^ 2) := by rw [ht2Impl, mul_one]
      _ = t ^ 2 * (X ^ (44 + c₂) * (T ^ c₂) ^ 2) := by ring
      _ ≤ t ^ 2 * Λ := by gcongr
  exact hL.trans hR

end ArtinLSeries.BoxTileEstimates.ClearValueLogLeSelfTheory
