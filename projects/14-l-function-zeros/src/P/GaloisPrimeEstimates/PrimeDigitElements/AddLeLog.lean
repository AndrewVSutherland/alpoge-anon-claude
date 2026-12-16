module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory

theorem addLeLog_10 {T β Y d algebraMapInProof : ℝ} {n R a cH aH ddImpl Cc c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hd1Impl : 1 ≤ d) (hd : d ≤ T) (hOneLeC_2 : 1 ≤ algebraMapInProof) (hAlgebraMapLeT : algebraMapInProof ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (invNonneg : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (logInProof_151 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * Cc + 5) (haHImpl : aH = a * cH) (hdd : ddImpl = aH + a + 200) (hCc : 2 ≤ Cc)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * Cc))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * Cc))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * Cc))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * algebraMapInProof * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ ddImpl ∧
    (50 * algebraMapInProof * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ ddImpl ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * Cc))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * Cc))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hPowEqPolynomial : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos hT0Impl k
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  have hT2Impl : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) hT0Impl.le]
  have ha0 : a ≠ 0 := by omega
  have hEqInProof_37 : T ^ a = T ^ (20 * Cc) * T ^ 5 := by rw [ha, pow_add]
  have hE1 : (100 : ℝ) ≤ T ^ (20 * Cc) := hT.trans (le_self_pow₀ coefficientNormInProof (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hd0Impl (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) hd0Impl
  have ncardInProof_6 : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT hT2Impl (by norm_num) hT0Impl.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (hPowEqPolynomial 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hd0Impl (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * Cc))⁻¹ := by
    rw [hEqInProof_37, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * Cc))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * Cc))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * Cc))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (hPowEqPolynomial 5)).2 ncardInProof_6) (inv_nonneg.2 (hPowEqPolynomial _).le)
      _ = (T ^ (20 * Cc))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (hPowEqPolynomial a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * Cc))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * Cc))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * Cc))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hE1
    linarith [h4, hX, hE]
  have filterInProof_54 : 0 < β := by linarith
  have logInProof_149 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hPowEqPowPos_3 : 0 < β * T := by linarith
  have hMulEqLeMulOfOneLeLeft_2 : T ≤ β * T := le_mul_of_one_le_left hT0Impl.le hβ
  have hPowEqPowBound_4 : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (hPowEqPolynomial a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg filterInProof_54.le (hPowEqPolynomial a).le) hPowEqPowBound_4 _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, haHImpl]; congr 1
  have hG0Impl : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos filterInProof_54 (hPowEqPolynomial a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ hT0Impl.le hMulEqLeMulOfOneLeLeft_2 a) (hPowEqPolynomial a).le (pow_pos hPowEqPowPos_3 _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ logInProof_149 (by omega)
        _ ≤ Y := invNonneg
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos hG0Impl (hPowEqPolynomial a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := logInProof_151
      _ ≤ T ^ 20 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ ddImpl := by
    intro Q hAevalGtElim hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ hT0Impl.le hMulEqLeMulOfOneLeLeft_2 200)) hG hG0Impl.le (pow_pos hPowEqPowPos_3 _).le
      _ = (β * T) ^ ddImpl := by rw [← pow_add, hdd]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * algebraMapInProof * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * algebraMapInProof * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hAlgebraMapLeT (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (hPowEqPolynomial 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (hPowEqPolynomial 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * algebraMapInProof * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (hPowEqPolynomial 20).le
  have h6Impl : 50 * algebraMapInProof * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ ddImpl :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
  have h7 : (50 * algebraMapInProof * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ ddImpl := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * algebraMapInProof * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have h8Impl : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have hInsertNotMem : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hd0Impl (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInsertNotMem (by norm_num)) (hPowEqPolynomial 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (hPowEqPolynomial 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (hPowEqPolynomial a)).2 hnum
  have h9Impl : 100 * d ^ 2 * (T ^ (20 * Cc))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (hPowEqPolynomial 10).le
    have hd2Impl : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
    have hPowEqPowLePowRight_65 : T ^ 15 ≤ T ^ (20 * Cc) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * Cc))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * Cc) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (hPowEqPolynomial _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd2Impl (hPowEqPolynomial 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (hPowEqPolynomial 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * Cc) := by rw [one_mul]; exact hPowEqPowLePowRight_65
  have h10Impl : (T ^ (20 * Cc))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (hPowEqPolynomial _) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  exact ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
