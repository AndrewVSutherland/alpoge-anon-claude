module
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2.EqEqRpowLogbTheory

theorem powEqExp_2 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem addLeLog_4 (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem powLeExp_2 {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem yLeExp {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem arithmeticPos {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2.EqEqRpowLogbTheory

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

set_option maxHeartbeats 800000 in
open EqEqRpowLogbTheory in
theorem sideBound_11 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun padicIntDistinct algebraMapInProof_149 B => ?_⟩
  by_cases hValuePos_4 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.hValuePos_18 hValuePos_4⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := logBound_97 (D + 2 * K' + 4) ϑ hValuePos_4
  obtain ⟨x₃, hx₃⟩ := sideBound C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨frameInProof_14, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, hAddNeZero, hc4Impl, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 W
  have hx1 : 1 ≤ x := h0.hOneLeX
  have hx0 : 0 < x := by linarith
  have hcomapImpl : 1 ≤ C := h0.hOneLeC
  have hA₁ : 20 ≤ A₁ := h0.hLe_31
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hFinrankIdentity_21 : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have hl1Impl : 1 ≤ Real.log x := by linarith
  have hAlgebraMapNeZero : 0 < Real.log x := by linarith
  have hLogIdentity_3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLogEqLogNonneg_9 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogEqLogPos_9 : 0 < Real.log 2 := by linarith
  have hPowEqOneLeRpow_2 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 hValuePos_4.le
  have hn : x ^ ϑ ≤ n := h0.hNBound
  have hn1 : (1 : ℝ) ≤ n := hPowEqOneLeRpow_2.trans hn
  have hKn : K' * Real.log x ≤ n * Real.log 2 := by
    have hOneBound_36 : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ hl1Impl (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left hOneBound_36 (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hHahnSeriesIdentity : 1 ≤ Y := hW.hMulLeY
  have hY0Impl : 0 < Y := by linarith
  have coefficientNormInProof : 1 ≤ T := (one_le_pow₀ hx1).trans hW.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hW.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hLogEqLogNonneg_12 : 0 ≤ Real.log Y := Real.log_nonneg hHahnSeriesIdentity
  have hLogBound_41 : Real.log Y ≤ B * Real.log x := hW.hLogBound_5
  have hbasisInl : 0 ≤ B * Real.log x := hLogEqLogNonneg_12.trans hLogBound_41
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right hAlgebraMapNeZero).mp hbasisInl
  have hLogEqLogNonneg_78 : 0 ≤ Real.log (h * T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hDepIdentity_12 : (1 : ℝ) ≤ padicIntDistinct := by exact_mod_cast algebraMapInProof_149
  have hLogIdentity_118 : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.hLogBound_21
    have h2 : 1 * Real.log (h * T) ≤ padicIntDistinct * Real.log (h * T) := mul_le_mul_of_nonneg_right hDepIdentity_12 hLogEqLogNonneg_78
    linarith
  have hLogBound_37 : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
    linarith
  have hDifferentiableOnIdentity : Y ≤ Real.exp (B * Real.log x) := yLeExp hY0Impl hLogBound_41
  have hExpIdentity_96 : h * T ≤ Real.exp (B * Real.log x) := yLeExp (by linarith) hLogIdentity_118
  have hTe : T ≤ Real.exp (B * Real.log x) := yLeExp hT0Impl hLogBound_37
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have hLogEqMulNonneg_22 : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) hbasisInl
  have hLogIdentity_275 : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hAlgebraMapNeZero.le
  have hSideEqBy_6 : (ofNatCond C : ℝ) * n + 7 * n ≤ side := by
    have := hc4Impl
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have hSideEqBy_2 : ofNatCond C * n + 7 * n ≤ side := by
    have : ((ofNatCond C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = ofNatCond C * n := ⟨_, rfl⟩
  rw [← hP] at hSideEqBy_2
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.hPowLeEq, ← hP]; omega
  have hSideIdentity_4 : e₁ ≤ side := by omega
  have hEqIdentity_2 : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have hAddEqEq : (e₁ : ℝ) + ofNatCond C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have hSideEqBy_8 : (side : ℝ) / 2 ≤ e₁ := by
    have := hc4Impl
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hLogIdentity_250 : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.hLogLeSide
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg hcomapImpl)]
      exact le_mul_of_one_le_right (Real.log_nonneg hcomapImpl) hl1Impl
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hAlgebraMapNeZero.le
    have e3Impl : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hAlgebraMapNeZero.le
    have e4 : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left e3Impl (by positivity)
    have e5 : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have hLogEqBy_161 : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have hLogEqLogNonneg_66 : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul hLogEqLogNonneg_66 hLogEqLogNonneg_66 (by linarith) (by linarith)
    have i1Impl : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq hLogEqLogPos_9.le
    have i2Impl : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hLogIdentity_3.le (by positivity)
    have i3Impl : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have hLogEqBy_119 : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right hLogEqBy_161 hAlgebraMapNeZero.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have hCBound_2 : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 hLogEqMulNonneg_22
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left hLogEqBy_119 (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right hLogIdentity_250 hLogEqLogPos_9.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hLogEqLogPos_9.le
    linarith
  have hLogIdentity_296 : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg hcomapImpl) (mul_nonneg (by linarith) hAlgebraMapNeZero.le))
  have hLogEqMulNonneg_37 : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) hbasisInl
  have hYBound : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [powEqExp_2]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (powLeExp_2 hY0Impl.le hDifferentiableOnIdentity _) (powLeExp_2 (by linarith) hExpIdentity_96 _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have hCdiv : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le hcomapImpl this
  have hLogEqBy_18 : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← hLogEqBy_18, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := hAddNeZero
  have hFinrankLinearMap : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [hCdiv, powEqExp_2]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (powLeExp_2 (by linarith) hwe _) (powLeExp_2 hT0Impl.le hTe _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hExpBound_10 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [powEqExp_2]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := powLeExp_2 hT0Impl.le hTe 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have h6Impl : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (addLeLog_4 r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) hFinrankLinearMap
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have hExpSymNonneg : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ hcomapImpl hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) hExpSymNonneg n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.hPowIdentity, zilberPinkHeightsIdentity]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have injectivePos_2 : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast hFinrankLinearMap
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have hLogEqBy_5 : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log injectivePos_2 hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have finsuppSingle_53 : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have hprodImpl : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right finsuppSingle_53 (by linarith)
      rw [powEqExp_2, Real.rpow_def_of_pos injectivePos_2]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right hLogEqBy_5 (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [powEqExp_2]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := powLeExp_2 hT0Impl.le hTe _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h6Impl : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, ofNatCond, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hLogEqBy_134 : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have hCastNonnegIdentity_4 : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast hEqIdentity_2
    linarith
  have hEqIdentity_3 : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.hLe_3
  have hOneBound_22 : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply arithmeticPos (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right hLogEqBy_134.le (by linarith)
    linarith
  have hLe_52 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply arithmeticPos (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right hCastNonnegIdentity_4.le (by linarith)
    linarith
  refine ⟨hYBound.trans (pow_le_pow_right₀ (by norm_num) hSideIdentity_4), hOneBound_22, by omega, h4,
    hYBound.trans (pow_le_pow_right₀ (by norm_num) hEqIdentity_2), h6Impl, h7, ?_, hLe_52⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHahnSeriesIdentity (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := hYBound

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
