module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeOne

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory

theorem addLePow_15 {Θ P M n : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (hM0Impl : 0 ≤ M) (hM : M ≤ Θ) (hn0Impl : 0 ≤ n)
    (hn : n ≤ Θ) : P * 2 * (M * (1200 * n + 1)) ≤ Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : P * 2 * (M * (1200 * n + 1)) ≤ Θ * 2 * (Θ * (1201 * Θ)) := by
    gcongr; linarith
  have e2 : Θ * 2 * (Θ * (1201 * Θ)) ≤ Θ ^ 5 := by
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h3 : 0 ≤ Θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  exact e1.trans (e2.trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem inrLeCard {C h M n D matrixE Θ : ℝ} (hΘ : 100 ≤ Θ) (hcomapImpl : 1 ≤ C) (shortInProof_3 : C * 10 ^ 7 ≤ n) (hn : n ≤ Θ) (hM0Impl : 0 ≤ M)
    (hM : M ≤ Θ) (hh : 0 ≤ h) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ) (hValueNonneg_148 : 0 ≤ matrixE) (hLe_102 : matrixE ≤ Θ) :
    (1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1) ≤ h * Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hn0Impl : 0 ≤ n := by nlinarith
  have e1 : (1200 * n + 1) * D ≤ (1201 * Θ) * (h * Θ) := mul_le_mul (by linarith) hD (by positivity) (by positivity)
  have e2 : C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1) ≤
      (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) := by
    have hC : C ≤ Θ / 10 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hC0Impl : 0 ≤ C := by linarith
    gcongr <;> linarith
  have e3Impl : (1201 * Θ) * (h * Θ) + (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ h * Θ ^ 40 := by
    have : (1201 * Θ) * Θ + (Θ / 10 ^ 7) * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ Θ ^ 5 := by
      have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have h5 : Θ ^ 5 ≤ Θ ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h5) hh]
  linarith

theorem powBoundInProof_625 {T Θ o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (hONonneg_2 : 0 ≤ o) (ho : o ≤ T ^ (-(3 / 5 : ℝ))) :
    Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g1 := powBoundInProof_811 hT hΘ hPowBound_3 (a := 1 / 2) (b := 3 / 5) (by norm_num)
  have g2 := powBoundInProof_811 hT hΘ hPowBound_3 (a := 1 / 2) (b := 9 / 10) (by norm_num)
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hTBound_3 : Θ ^ 2 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have a0 := Real.rpow_nonneg hT0Impl.le (-(3 / 5 : ℝ))
  have b0Impl := Real.rpow_nonneg hT0Impl.le (-(9 / 10 : ℝ))
  have hFrameIdentity_4 : 0 ≤ Θ ^ 1000 := by positivity
  have e1 : Θ ^ 2 * o ≤ Θ ^ 1000 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul hTBound_3 ho hONonneg_2 hFrameIdentity_4
  have e2 : 1 ≤ Θ ^ 1000 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_right e2 b0Impl]

theorem sqrtLeOne {n X P : ℝ} (hP : 1 ≤ P) (h : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) :
    Real.sqrt (400 * n * X) ≤ 1 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have := Real.sqrt_nonneg (n * X)
  nlinarith

theorem addBound_2 {Θ M n P q : ℝ} (hΘ : 100 ≤ Θ) (hM0Impl : 0 ≤ M) (hM : M ≤ Θ) (hn0Impl : 0 ≤ n) (hn : n ≤ Θ) (hP0 : 0 ≤ P)
    (hP : P ≤ Θ) (hq0Impl : 0 ≤ q) (hq : q ≤ Θ) : M * (1200 * n + 1) * P * q * 10 ^ 100 ≤ Θ ^ 110 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : M * (1200 * n + 1) * P * q ≤ Θ * (1201 * Θ) * Θ * Θ := by gcongr; linarith
  have e2 : (10 : ℝ) ^ 104 ≤ Θ ^ 106 := by
    calc (10 : ℝ) ^ 104 = 100 ^ 52 := by norm_num
      _ ≤ Θ ^ 52 := by gcongr
      _ ≤ Θ ^ 106 := pow_le_pow_right₀ h1 (by norm_num)
  have e3Impl : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 ≤ Θ ^ 110 := by
    have : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 = 1201 * 10 ^ 100 * Θ ^ 4 := by ring
    rw [this, show Θ ^ 110 = Θ ^ 106 * Θ ^ 4 by ring]
    have h4 : 0 ≤ Θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 h4]
  nlinarith

theorem derivationMvPolynomial {P X h Θ t : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ h * Θ ^ 40)
    (hh : 1 ≤ h) (ht : Θ ^ 41 * 10 ^ 200 ≤ t) : P * (X + h) * 10 ^ 150 ≤ h * t := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : X + h ≤ 2 * h * Θ ^ 40 := by nlinarith [one_le_pow₀ h1 (n := 40)]
  have e2 : P * (X + h) ≤ Θ * (2 * h * Θ ^ 40) := mul_le_mul hP e1 (by linarith) (by linarith)
  have e3Impl : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 ≤ h * t := by
    have : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 = h * (Θ ^ 41 * (2 * 10 ^ 150)) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Θ ^ 41 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Θ ^ 41 * (2 * 10 ^ 150) ≤ t by nlinarith) (by linarith : (0:ℝ) ≤ h)]
  nlinarith

theorem oneLtValuation {N X T : ℝ} (coefficientNormInProof : 1 ≤ T) (inlInr : 0 ≤ N) (hN : N ≤ T ^ (1 / 2000 : ℝ)) (hClosedBallMembership : 0 ≤ X)
    (hX : X ≤ T ^ (1 / 10 ^ 5 : ℝ)) : N * X ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) < T := by linarith
  have e : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hX' : X ≤ T ^ (1 / 2000 : ℝ) := hX.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  rw [e]; exact mul_le_mul hN hX' hClosedBallMembership (Real.rpow_nonneg h0.le _)

theorem powBoundInProof_784 {N X h T logLeNatAbs : ℝ} (coefficientNormInProof : 1 ≤ T) (inlInr : 0 ≤ N) (hN : N ≤ T) (hClosedBallMembership : 0 ≤ X)
    (hX : X * T * 10 ^ 20 ≤ h * T ^ 2) (hValueNonneg_53 : 0 ≤ logLeNatAbs) (hlg : T ^ 8 * logLeNatAbs * 10 ^ 12 ≤ h * T ^ 2) :
    N * (X + T ^ 6 * logLeNatAbs) + T ^ 5 * logLeNatAbs ≤ h * T ^ 2 / 10 ^ 10 := by
  have h5 : T ^ 5 ≤ T ^ 8 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have h7 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have e1 : N * X ≤ T * X := mul_le_mul_of_nonneg_right hN hClosedBallMembership
  have e2 : N * (T ^ 6 * logLeNatAbs) ≤ T ^ 7 * logLeNatAbs := by
    have : N * (T ^ 6 * logLeNatAbs) ≤ T * (T ^ 6 * logLeNatAbs) := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have e3Impl : T ^ 7 * logLeNatAbs ≤ T ^ 8 * logLeNatAbs := mul_le_mul_of_nonneg_right h7 hValueNonneg_53
  have e4 : T ^ 5 * logLeNatAbs ≤ T ^ 8 * logLeNatAbs := mul_le_mul_of_nonneg_right h5 hValueNonneg_53
  nlinarith

theorem sqrtLeAdd_7 {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem sqrtBound_28 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ Real.sqrt η := by
  rw [Real.le_sqrt h0 h0]; nlinarith

theorem idealEqLog {N L n ε o locInProof_64 T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hps : Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ)) (htT : T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ T) (hN1 : 1 ≤ N)
    (hN : N ≤ T ^ (1 / 2000 : ℝ)) (hL0Impl : 0 ≤ L) (hL : L ≤ Θ ^ 4) (hn0Impl : 0 ≤ n) (hn : n + 1 ≤ Θ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2) (hONonneg_2 : 0 ≤ o) (ho : o ≤ 1) (hValueNonneg_49 : 0 ≤ locInProof_64) (hLogBound_42 : locInProof_64 ≤ Θ) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * locInProof_64 ≤ T / 2 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h1
  have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h1
  have frameInProof_10 : L * (n + 1) ≤ Θ ^ 5 := by
    rw [show Θ ^ 5 = Θ ^ 4 * Θ by ring]; exact mul_le_mul hL hn (by linarith) (by positivity)
  have spanToList : Real.sqrt N ≤ 2 * N := by linarith [sqrtLeAdd_7 (by linarith : (0 : ℝ) ≤ N)]
  have linearMapFstAdd : Real.sqrt L ≤ 2 * Θ ^ 4 := by linarith [sqrtLeAdd_7 hL0Impl]
  have hSqrtEqBy_42 : Real.sqrt (L * (n + 1)) ≤ 2 * Θ ^ 5 := by
    linarith [sqrtLeAdd_7 (by positivity : (0 : ℝ) ≤ L * (n + 1))]
  have hA : ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 ≤ 8 * Θ ^ 5 := by
    have : ε * Real.sqrt L ≤ 2 * (2 * Θ ^ 4) := mul_le_mul hε linearMapFstAdd (Real.sqrt_nonneg _) (by norm_num)
    have : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have hA0Impl : 0 ≤ ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 := by positivity
  have e1 : 10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * locInProof_64 ≤
      10 * (2 * N) * (8 * Θ ^ 5) * Θ := by
    gcongr
  have e2 : 10 * (2 * N) * (8 * Θ ^ 5) * Θ ≤ N * T ^ (1 / 10 ^ 5 : ℝ) := by
    have : 160 * Θ ^ 6 ≤ Θ ^ 1000 * 10 ^ 100 := by
      have : Θ ^ 6 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
      nlinarith [one_le_pow₀ h1 (n := 6)]
    have : 10 * (2 * N) * (8 * Θ ^ 5) * Θ = N * (160 * Θ ^ 6) := by ring
    rw [this]; gcongr; linarith
  have hAlgebraMapNeMapNeZero_2 : (0 : ℝ) ≤ T := le_trans zero_le_one coefficientNormInProof
  have e3Impl := oneLtValuation (N := N) (X := T ^ (1 / 10 ^ 5 : ℝ)) coefficientNormInProof (le_trans zero_le_one hN1) hN (Real.rpow_nonneg hAlgebraMapNeMapNeZero_2 _) le_rfl
  have ht0Impl : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hAlgebraMapNeMapNeZero_2 _
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ ≤ T ^ (1 / 1000 : ℝ) := e3Impl
    _ ≤ T / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : T ^ (1 / 1000 : ℝ) * 2 ≤ T ^ (1 / 1000 : ℝ) * 10 ^ 100 := mul_le_mul_of_nonneg_left (by norm_num) ht0Impl
      exact this.trans htT

theorem sqrtBound_46 {n X P η r oneMemPow : ℝ} (hP : 1 ≤ P) (hValueNonneg_21 : 0 ≤ η) (hSqrtBound_7 : η ≤ Real.sqrt (n * X))
    (hs : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) (hr0 : 0 ≤ r) (hr : r * 10 ^ 12 ≤ 1) (ho : oneMemPow ≤ 1) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + oneMemPow ≤ 2 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hSqrtEqMulLeMulOfNonnegLeft : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left hSqrtBound_7 (by linarith)
  nlinarith

theorem sqrtBound_30 {n X P η r oneMemPow K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (hValueNonneg_21 : 0 ≤ η)
    (hSqrtBound_7 : η ≤ Real.sqrt (n * X)) (hr0 : 0 ≤ r) (hONonneg_2 : 0 ≤ oneMemPow) (aMemB : oneMemPow ≤ r) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + oneMemPow + 2 * oneMemPow ≤ K * (P * Real.sqrt (n * X) + r) := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hs0 := Real.sqrt_nonneg (n * X)
  have hSqrtEqMulLeMulOfNonnegLeft : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left hSqrtBound_7 (by linarith)
  have hPs : 0 ≤ P * Real.sqrt (n * X) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hPs hr0)]

theorem sqrtBound_43 {P δ η oneMemPow K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (hValueNonneg : 0 ≤ δ) (hValueNonneg_21 : 0 ≤ η) (hOneBound_22 : η ≤ 1)
    (hONonneg_2 : 0 ≤ oneMemPow) (ho : oneMemPow ≤ Real.sqrt η) :
    800 * (P * 2 * (δ + 2 * Real.sqrt η + η)) + oneMemPow + 2 * oneMemPow ≤ K * P * (δ + Real.sqrt η) := by
  have hη := sqrtBound_28 hValueNonneg_21 hOneBound_22
  have hs0 := Real.sqrt_nonneg η
  have hNatDegreeLeN : 0 ≤ P * (δ + Real.sqrt η) := by positivity
  have : K * P * (δ + Real.sqrt η) = K * (P * (δ + Real.sqrt η)) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK hNatDegreeLeN, mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ P)]

theorem oBound_2 {o Θ η : ℝ} (hη : 0 < η) (hLe_80 : η⁻¹ ≤ Θ) (hONonneg_2 : 0 ≤ o) (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ η := by
  have h1 : 1 ≤ Θ * η := by
    have := mul_le_mul_of_nonneg_right hLe_80 hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 hONonneg_2]

theorem oLeSqrt {o Θ n P : ℝ} (hΘ : 1 ≤ Θ) (hn : 1 ≤ n) (hP0 : 0 < P) (hP : P ≤ Θ) (hONonneg_2 : 0 ≤ o)
    (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ Real.sqrt (n / P) := by
  rw [Real.le_sqrt hONonneg_2 (by positivity)]
  have hMulIdentity_309 : o * Θ ≤ 1 := by nlinarith
  have hPrimrecSuccIdentity : o ≤ 1 := by nlinarith
  rw [le_div_iff₀ hP0]
  nlinarith [mul_le_mul_of_nonneg_left hP hONonneg_2]

theorem powLeOne_12 {T Θ E : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (hE0 : 0 ≤ E) (hE : E ≤ T ^ (-(1 / 2 : ℝ))) : Θ ^ 40 * E + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹ ≤ 1 := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have g := powBoundInProof_811 hT hΘ hPowBound_3 (a := 0) (b := 1 / 2) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have g2 := powBoundInProof_811 hT hΘ hPowBound_3 (a := 0) (b := 9 / 10) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g2
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hOrderBound : Θ ^ 40 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have a0 := Real.rpow_nonneg hT0Impl.le (-(1 / 2 : ℝ))
  have b0Impl := Real.rpow_nonneg hT0Impl.le (-(9 / 10 : ℝ))
  have hTi : T⁻¹ ≤ 1 / 10 := by
    rw [inv_le_comm₀ hT0Impl (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    norm_num; exact le_trans this hT
  have e1 : Θ ^ 40 * E ≤ Θ ^ 1000 * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hOrderBound hE hE0 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp a0, mul_le_mul_of_nonneg_right hp b0Impl]

theorem sqrtBound_37 {T Θ o N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN1 : 1 ≤ N) (hONonneg_2 : 0 ≤ o) :
    Real.sqrt N * (Θ ^ 40 * (Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹) + 1 / T +
      5 * T⁻¹ ≤ Real.sqrt N * Θ ^ 200 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := powBoundInProof_811 hT hΘ hPowBound_3 (a := 9 / 10) (b := 1) (by norm_num)
  rw [Real.rpow_neg_one] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have hi0Impl : 0 ≤ T⁻¹ := inv_nonneg.mpr hT0Impl.le
  have hTi : T⁻¹ * 10 ^ 100 ≤ T ^ (-(9 / 10 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hp hi0Impl]
  have b0Impl := Real.rpow_nonneg hT0Impl.le (-(9 / 10 : ℝ))
  have h42 : Θ ^ 42 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have hOrderBound : 2 * Θ ^ 40 + 2 ≤ Θ ^ 200 := by
    have : Θ ^ 40 * 100 ≤ Θ ^ 41 := by rw [show Θ ^ 41 = Θ ^ 40 * Θ by ring]; gcongr
    have : Θ ^ 41 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [one_le_pow₀ h1 (n := 40)]
  rw [one_div]
  have hs0 : 0 ≤ Real.sqrt N := by linarith
  have hInrEqSub : Θ ^ 40 * (Θ ^ 2 * o) ≤ Θ ^ 200 * o := by
    rw [show Θ ^ 40 * (Θ ^ 2 * o) = Θ ^ 42 * o by ring]; exact mul_le_mul_of_nonneg_right h42 hONonneg_2
  have eA := mul_le_mul_of_nonneg_left hInrEqSub hs0
  nlinarith [mul_le_mul_of_nonneg_left hTi hs0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOrderBound b0Impl) hs0]

theorem powLeN_2 {Θ T N : ℝ} (hΘ : 100 ≤ Θ) (coefficientNormInProof : 1 ≤ T) (hN : Θ ^ 1000 ≤ N) : ((Θ ^ 40) ^ 4 + T⁻¹) ^ 2 ≤ N := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
  have hi0Impl : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hp : (1 : ℝ) ≤ Θ ^ 160 := one_le_pow₀ h1
  have e1 : (Θ ^ 40) ^ 4 + T⁻¹ ≤ 2 * Θ ^ 160 := by rw [← pow_mul]; linarith
  have e2 : (2 * Θ ^ 160) ^ 2 ≤ Θ ^ 1000 := by
    have : (2 * Θ ^ 160) ^ 2 = 4 * Θ ^ 320 := by ring
    rw [this, show Θ ^ 1000 = Θ ^ 320 * Θ ^ 680 by ring]
    have : (4 : ℝ) ≤ Θ ^ 680 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    nlinarith [one_le_pow₀ h1 (n := 320)]
  calc _ ≤ (2 * Θ ^ 160) ^ 2 := by gcongr
    _ ≤ N := e2.trans hN

end ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory
