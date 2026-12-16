module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory

open ZeroFreeHalfPlane

theorem expLePow_20 {T c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hc : 0 < c) : Real.exp (5000 * c) ≤ T ^ c := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [Real.rpow_def_of_pos hT0Impl]
  apply Real.exp_le_exp.mpr
  have h10Impl : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log T := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith

theorem powBoundInProof_1225 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (inlInProof_57 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 2 * (T ^ 2)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof))
  have hEBound : e / T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have hLe_54 : τ ≤ (T ^ 20)⁻¹ := by
    have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) hEBound (by norm_num)
    have h2 : e / T ≤ e := div_le_self he0 coefficientNormInProof
    linarith
  have memComplSingletonIff : (T ^ 20)⁻¹ ≤ (T ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  set π := 2 * (T ^ 10)⁻¹ + 2 * τ with hπ
  have hValueNeZero : 0 ≤ π := by positivity
  have hPowIdentity_479 : π ≤ 4 * (T ^ 10)⁻¹ := by linarith
  have hx : (0 : ℝ) < (T ^ 2)⁻¹ := by positivity
  have hx1 : (T ^ 2)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hA : π ≤ ((T ^ 2)⁻¹) ^ 4 := by
    have : 4 * (T ^ 10)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 10)⁻¹ = (T ^ 10 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
      rw [this, show 2 * 4 = 8 by norm_num]
      have h8Impl : 0 < T ^ 8 := by positivity
      have h2 : 4 ≤ T ^ 2 := by nlinarith
      nlinarith
    linarith
  have hB : π * T ≤ ((T ^ 2)⁻¹) ^ 2 := by
    have h1 : π * T ≤ 4 * (T ^ 10)⁻¹ * T := mul_le_mul_of_nonneg_right hPowIdentity_479 hT0Impl.le
    have h2 : 4 * (T ^ 10)⁻¹ * T = 4 * (T ^ 9)⁻¹ := by field_simp
    have h3 : 4 * (T ^ 9)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 9)⁻¹ = (T ^ 9 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 9 = T ^ 5 * T ^ 4 := by ring
      rw [this]
      have h5 : 4 ≤ T ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 5)
      have h4 : 0 < T ^ 4 := by positivity
      nlinarith
    linarith
  have h := ArtinLSeries.ResidueFamilyEstimates.AddLeftHconeTheory.binEntropyLePow_3 hValueNeZero hx hx1 hA hB
  unfold binEntropyBound
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  exact Real.sqrt_le_sqrt h

theorem powBoundInProof_416 {T τ' S : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ') (hτ' : τ' ≤ (T ^ 9)⁻¹) (hS0 : 0 ≤ S)
    (hS : S ≤ T ^ 2) : toFunToLex τ' S ≤ 2 * (T ^ 2)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hi0Impl : 0 < (T ^ 9)⁻¹ := by positivity
  have hi1 : (T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have h1 : τ' ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ' (by norm_num)
  have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hi0Impl hi1 (by norm_num)
  have h3 : ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) ≤ (T ^ 4)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 4)⁻¹)]
    apply Real.sqrt_le_sqrt
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have h4 : τ' * S ≤ (T ^ 4)⁻¹ := by
    have h5 : τ' * S ≤ (T ^ 9)⁻¹ * T ^ 2 := mul_le_mul hτ' hS hS0 hi0Impl.le
    have h6Impl : (T ^ 9)⁻¹ * T ^ 2 = (T ^ 7)⁻¹ := by field_simp
    have h7 : (T ^ 7)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
    linarith
  unfold toFunToLex
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  apply Real.sqrt_le_sqrt
  have h8Impl : (2 * (T ^ 2)⁻¹) ^ 2 = 4 * (T ^ 4)⁻¹ := by field_simp; ring
  rw [h8Impl]
  linarith

theorem sqrtBound_18 {T e τ τ' S d : ℝ} {M : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ T ^ (-20 : ℝ)) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (e / T) ^ 4) (hM : (M : ℝ) ≤ T ^ (1 / 1000 : ℝ))
    (h0 : 0 ≤ τ') (hτ' : τ' ≤ M * (T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ M * T ^ (1 / 1000 : ℝ)) :
    d + M * (50 * e + 20 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * τ) T) + T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M +
        8 * toFunToLex τ' S ≤ d + T ^ (-((1 / 3 : ℝ) ^ 2)) * Real.sqrt M := by
  have hTBound_2 : (100 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hPowIdentity_305 : (2 : ℝ) ≤ T ^ (2 / 9 : ℝ) := by
    refine le_trans ?_ (expLePow_20 hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (2 / 9 : ℝ))]
  have hPowEqBy_561 : (212 : ℝ) ≤ T ^ (8 / 9 : ℝ) := by
    refine le_trans ?_ (expLePow_20 hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (8 / 9 : ℝ))]
  clear hT
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  rcases Nat.eq_zero_or_pos M with hM0Impl | hM0Impl
  · subst hM0Impl
    have hScIdentity_8 : τ' = 0 := by simp at hτ'; linarith
    have hSumNonnegIdentity_5 : S = 0 := by simp at hS; linarith
    subst hScIdentity_8 hSumNonnegIdentity_5
    simp [toFunToLex]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0Impl
  have hLogLePow_14 : (M : ℝ) ≤ T := by
    refine hM.trans ?_
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T
  have heImpl : e ≤ (T ^ 20)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le] at he
    exact_mod_cast he
  have hf := powBoundInProof_1225 hTBound_2 he0 heImpl inlInProof_57 hτ
  have memComplSingletonIff : (T ^ 20)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hδ : (M : ℝ) * (50 * e + 20 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ 90 * T⁻¹ := by
    have h1 : 50 * e + 20 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 90 * (T ^ 2)⁻¹ := by linarith
    have h2 : (M : ℝ) * (50 * e + 20 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ T * (90 * (T ^ 2)⁻¹) :=
      mul_le_mul hLogLePow_14 h1 (by unfold binEntropyBound; positivity) hT0Impl.le
    have h3 : T * (90 * (T ^ 2)⁻¹) = 90 * T⁻¹ := by field_simp
    linarith
  have hPowEqBy_528 : τ' ≤ (T ^ 9)⁻¹ := by
    have h1 : (M : ℝ) * (T ^ 10)⁻¹ ≤ T * (T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hLogLePow_14 (by positivity)
    have h2 : T * (T ^ 10)⁻¹ = (T ^ 9)⁻¹ := by field_simp
    linarith
  have hS2 : S ≤ T ^ 2 := by
    have h1 : T ^ (1 / 1000 : ℝ) ≤ T := by
      calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = T := Real.rpow_one T
    have h2 : (M : ℝ) * T ^ (1 / 1000 : ℝ) ≤ T * T := mul_le_mul hLogLePow_14 h1 (by positivity) hT0Impl.le
    nlinarith
  have hκ := powBoundInProof_416 hTBound_2 h0 hPowEqBy_528 hS0 hS2
  have hκ' : 8 * toFunToLex τ' S ≤ 16 * T⁻¹ := by
    have h1 : (T ^ 2)⁻¹ ≤ T⁻¹ := inv_anti₀ hT0Impl (by nlinarith)
    linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM1
  set a := T ^ (-((1 / 3 : ℝ) ^ 2)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0Impl _
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a * (T ^ (2 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    norm_num
  have hEncardEqLtOfLeOfLt : T⁻¹ = a * (T ^ (8 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl, ← Real.rpow_neg_one]
    norm_num
  have hPowEqBy_364 : (T ^ (2 / 9 : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hPowIdentity_305
  have hPowEqBy_416 : (T ^ (8 / 9 : ℝ))⁻¹ ≤ 1 / 212 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hPowEqBy_561
  have hA : T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M ≤ a / 2 * Real.sqrt M := by
    rw [h13]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left hPowEqBy_364 ha0.le
    linarith
  have hB : 106 * T⁻¹ ≤ a / 2 * Real.sqrt M := by
    rw [hEncardEqLtOfLeOfLt]
    have h1 := mul_le_mul_of_nonneg_left hPowEqBy_416 ha0.le
    have h2 : a / 2 ≤ a / 2 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
    nlinarith
  have hsum : a / 2 * Real.sqrt M + a / 2 * Real.sqrt M = a * Real.sqrt M := by ring
  linarith

end ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory
