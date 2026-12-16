module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.BaseRpowNonnegTheory.RpowSubLogLeRpowDivTheory

theorem powBoundInProof_304 {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem logLePow_47 {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem powBoundInProof_651 {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add hFrameIdentity_4, Real.rpow_one, Real.rpow_neg hFrameIdentity_4.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hFrameIdentity_4 _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hFrameIdentity_4 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos hFrameIdentity_4 _) (by rw [← e1]; exact hA.trans hp)

theorem powBoundInProof_420 {submonoidEnd_2 : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (hcoverAdm : (submonoidEnd_2 : ℝ) ≤ Θ) :
    (submonoidEnd_2 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub hFrameIdentity_4, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have hmarkedImpl : (submonoidEnd_2 : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) submonoidEnd_2]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hmarkedImpl hpos.le]

theorem logNonneg_51 {HasDerivAtCondition n κ subringInProof_13 : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (realInProof_162 : (HasDerivAtCondition : ℝ) ≤ Θ) (hNBound_8 : (n : ℝ) ≤ Θ)
    (hLe_51 : (κ : ℝ) ≤ Θ) (hOneBound_61 : 1 ≤ (κ : ℝ) * n) (hLogBound : 1 ≤ (subringInProof_13 : ℝ)) (hLogBound_38 : Real.log subringInProof_13 ≤ Θ)
    (hValueNeZero_16 : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (HasDerivAtCondition : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n))) ∧
      (HasDerivAtCondition : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n))) ≤ h * T / 4 := by
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hLogEqLogNonneg_80 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hOneBound_61
  have hLogEqLogNonneg_10 : 0 ≤ Real.log (subringInProof_13 : ℝ) := Real.log_nonneg hLogBound
  have hLogEqBy_280 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul hLe_51 hNBound_8 (by positivity) (by linarith)
    nlinarith
  have hL0Impl : 0 ≤ Real.log (subringInProof_13 : ℝ) + (HasDerivAtCondition : ℝ) * n + HasDerivAtCondition * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg hLogEqLogNonneg_10 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_80)
  have hL : Real.log (subringInProof_13 : ℝ) + (HasDerivAtCondition : ℝ) * n + HasDerivAtCondition * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (HasDerivAtCondition : ℝ) * n ≤ Θ * Θ := mul_le_mul realInProof_162 hNBound_8 (by positivity) (by linarith)
    have a2 : (HasDerivAtCondition : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul realInProof_162 hLogEqBy_280 hLogEqLogNonneg_80 (by linarith)
    have b1Impl : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have b2Impl : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) hL0Impl), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (HasDerivAtCondition : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    have listHeightLog : 0 ≤ h := le_trans hValueNeZero_16 hϖ
    gcongr
  have zModCastHom_3 : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have h10Impl : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right zModCastHom_3 (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have e3Impl : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have e4 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem logBound_411 {HasDerivAtCondition n κ subringInProof_13 : ℕ} {ϖ h CastCharZeroIntegerData t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (hLogBound : 1 ≤ (subringInProof_13 : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (hPowDvdAdd : t₄ * 100 ≤ h) (hCwImpl : (HasDerivAtCondition : ℝ) * (HasDerivAtCondition + 1) + 1 ≤ CastCharZeroIntegerData) :
    5 * ((5 * (n : ℝ))⁻¹ * ((HasDerivAtCondition : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ CastCharZeroIntegerData * h * (κ * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log (κ * n)) := by
  have hn0Impl : (n : ℝ) ≠ 0 := by linarith
  have hOneBound_61 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have hLogEqLogNonneg_80 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hOneBound_61
  have hLogEqLogNonneg_10 : 0 ≤ Real.log (subringInProof_13 : ℝ) := Real.log_nonneg hLogBound
  have hB1 : 1 ≤ Real.log (subringInProof_13 : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have hAddEqOneLeMulOfOneLeOfOneLe_2 : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have hQ1Impl : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log subringInProof_13 + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAddEqOneLeMulOfOneLeOfOneLe_2 hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have houseInProof_7 : h ≤ P := by
    have := mul_le_mul_of_nonneg_left hQ1Impl (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have hlowerEq : Real.log (subringInProof_13 : ℝ) + HasDerivAtCondition * n + HasDerivAtCondition * Real.log ((κ : ℝ) * n)
      ≤ (HasDerivAtCondition + 1) * (Real.log subringInProof_13 + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) HasDerivAtCondition) hLogEqLogNonneg_10]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((HasDerivAtCondition : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (HasDerivAtCondition : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (HasDerivAtCondition : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log subringInProof_13 + HasDerivAtCondition * n + HasDerivAtCondition * Real.log (κ * n)))
      ≤ HasDerivAtCondition * (HasDerivAtCondition + 1) * P := by
    have hL0Impl : 0 ≤ Real.log (subringInProof_13 : ℝ) + (HasDerivAtCondition : ℝ) * n + HasDerivAtCondition * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg hLogEqLogNonneg_10 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_80)
    calc _ ≤ (HasDerivAtCondition : ℝ) * h * n * (κ * (n + 1) * ((HasDerivAtCondition + 1) * (Real.log subringInProof_13 + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have hValuationIdentityEqInvAnti : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have e3Impl : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ hValuationIdentityEqInvAnti
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ HasDerivAtCondition * (HasDerivAtCondition + 1) * P + P := add_le_add e2 e3Impl
    _ = ((HasDerivAtCondition : ℝ) * (HasDerivAtCondition + 1) + 1) * P := by ring
    _ ≤ CastCharZeroIntegerData * P := mul_le_mul_of_nonneg_right hCwImpl hP0
    _ = _ := by rw [hP]; ring

theorem logLeS_5 {TorsionValuationSubringCondition n κ subringInProof_13 : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (TorsionValuationSubringCondition : ℝ) + 1 ≤ Θ) (hNBound_8 : (n : ℝ) ≤ Θ)
    (hLe_51 : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (hLogBound : 1 ≤ (subringInProof_13 : ℝ)) (hLogBound_38 : Real.log subringInProof_13 ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition) + 1) ≤ S := by
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hOneBound_61 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have hSubringIdentity_37 : (0 : ℝ) < subringInProof_13 := by linarith
  have hC0Impl : (0 : ℝ) < (TorsionValuationSubringCondition : ℝ) + 1 := by positivity
  have hMulIdentity_370 : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition ≤ (subringInProof_13 : ℝ) * ((TorsionValuationSubringCondition : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition := by
    gcongr; linarith
  have hSubringIdentity_14 : 1 ≤ (subringInProof_13 : ℝ) * ((TorsionValuationSubringCondition : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLogBound (one_le_pow₀ (by linarith)))
      (one_le_pow₀ hOneBound_61)
  have hB0 : 0 ≤ (subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition := by positivity
  have logInProof_152 : Real.log (2 * ((subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition) + 1)
      ≤ Real.log (3 * ((subringInProof_13 : ℝ) * ((TorsionValuationSubringCondition : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogIdentity_3 : Real.log (3 * ((subringInProof_13 : ℝ) * ((TorsionValuationSubringCondition : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition))
      = Real.log 3 + Real.log subringInProof_13 + n * Real.log ((TorsionValuationSubringCondition : ℝ) + 1) + TorsionValuationSubringCondition * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hSubringIdentity_37.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [hLogIdentity_3] at logInProof_152
  have expLeNorm : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLinearMapEqInfLeLeft : Real.log ((TorsionValuationSubringCondition : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos hC0Impl; linarith
  have hOnePointEqIndicatorIdentity : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos hMulIdentity_370
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul hLe_51 hNBound_8 (by positivity) (by linarith)
    nlinarith
  have hLogEqLogNonneg_121 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hOneBound_61
  have a1 : (n : ℝ) * Real.log ((TorsionValuationSubringCondition : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul hNBound_8 hLinearMapEqInfLeLeft (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (TorsionValuationSubringCondition : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) hOnePointEqIndicatorIdentity hLogEqLogNonneg_121 (by linarith)
  have b1Impl : Θ ≤ Θ ^ 2 := by nlinarith
  have b2Impl : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hsum : Real.log (2 * ((subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have hAlgebraMapNeZero : 0 ≤ Real.log (2 * ((subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition) + 1) := Real.log_nonneg (by linarith)
  have h8Impl := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((subringInProof_13 : ℝ) * (TorsionValuationSubringCondition : ℝ) ^ n * ((κ : ℝ) * n) ^ TorsionValuationSubringCondition) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum hAlgebraMapNeZero (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end ArtinLSeries.Base.BaseRpowNonnegTheory.RpowSubLogLeRpowDivTheory
