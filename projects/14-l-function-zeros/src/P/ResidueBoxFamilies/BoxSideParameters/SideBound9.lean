module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

theorem powBoundInProof_1661 {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem sideBound_8 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun padicIntDistinct algebraMapInProof_149 B => ?_⟩
  by_cases hValuePos_4 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.hValuePos_18 hValuePos_4⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (ofNatCond C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := logBound_97 K ϑ hValuePos_4
  refine ⟨x₀, fun x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨hScInProof_4, hKLeL, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hCBound_7 : (0 : ℝ) ≤ ofNatCond C := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hl1Impl : 1 ≤ Real.log x := le_trans hK1 hKLeL
  have hx1 : 1 ≤ x := h0.hOneLeX
  have hOneBound_36 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ hl1Impl (by norm_num)
  have realInProof_36 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ hl1Impl (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans hScInProof_4 h0.hNBound
  have hLogIdentity_241 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left hOneBound_36 (by linarith)) hn_ge
  have hLogEqBy_254 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.tEqLeSelfPowLe
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hW.hPowLeH
  have hT0Impl : 0 < T := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * T := by nlinarith
  have hSubalgebraEqLeTrans_5 : 0 < h * T := by linarith
  have logInProof_166 : 0 ≤ Real.log (h * T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogBound_42 : Real.log T ≤ Real.log (h * T) := Real.log_le_log hT0Impl (by nlinarith)
  have hDepIdentity_12 : (c : ℝ) + 10 ≤ padicIntDistinct := by exact_mod_cast algebraMapInProof_149
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (padicIntDistinct : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.hLogBound_21
  have hbasisInl : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hLogIdentity_3 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h10Impl : (10 : ℝ) * Real.log (h * T) ≤ padicIntDistinct * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) logInProof_166
  have hcc : (c : ℝ) * Real.log (h * T) ≤ padicIntDistinct * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) logInProof_166
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have hExpBound_10 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos hT0Impl _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hc4Impl : 3 ≤ ofNatCond C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have hLogIdentity_283 : (ofNatCond C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at hKLeL; linarith
  have hRealEqTrue : ((ofNatCond C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right hLogIdentity_283 hn0Impl
    have hs := h0.hLogLeSide
    linarith
  have coprimeCard : ofNatCond C * n + 6 * n ≤ side := by
    have : ((ofNatCond C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ ofNatCond C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + ofNatCond C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.hPowLeEq
    have h3 := hw.hEqIdentity
    have h4 := hw.hSubIdentity_2
    have h5 := hw.hSubIdentity
    generalize ofNatCond C * n = p at h2 coprimeCard hnp ⊢
    omega
  obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6, frameInProof_6, frameInProof_7⟩ := key
  have hOneBound_34 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have h8Impl : ((e₃ + 6 * n + ofNatCond C * n : ℕ) : ℝ) = side := by rw [frameInProof_7]
    push_cast at h8Impl
    have hs := h0.hLogLeSide
    linarith
  have hHahnSeriesIdentity : 1 ≤ Y := hW.hMulLeY
  have hY0Impl : 0 < Y := by linarith
  have hLogEqLogNonneg_33 : 0 ≤ Real.log Y := Real.log_nonneg hHahnSeriesIdentity
  have hLLeY : Real.log Y ≤ |B| * Real.log x := le_trans hW.hLogBound_5 hbasisInl
  have h6Impl : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos hY0Impl _) (pow_pos hSubalgebraEqLeTrans_5 _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos hY0Impl _).ne' (pow_pos hSubalgebraEqLeTrans_5 _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at hKLeL; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have hLogEqMulNonneg_35 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have hLogIdentity_220 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have a4Impl : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right hLogIdentity_220 hn0Impl
    have ackBound_2 : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left hLogIdentity_3.le he0
    have ackBound_3 : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 hLogEqMulNonneg_35
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left hLLeY (by linarith)
    linarith
  have h9Impl : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ h6Impl
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHahnSeriesIdentity (by omega)) (pow_nonneg hSubalgebraEqLeTrans_5.le _)
  exact ⟨powBoundInProof_1661 k1Impl hExpBound_10, powBoundInProof_1661 k2Impl hExpBound_10, powBoundInProof_1661 k3 hExpBound_10,
    powBoundInProof_1661 k4 hExpBound_10, powBoundInProof_1661 k5 hExpBound_10, h6Impl, k6,
    powBoundInProof_1661 frameInProof_6 hExpBound_10, h9Impl⟩

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
