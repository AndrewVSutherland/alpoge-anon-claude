module

public import Mathlib

@[expose] public section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory

theorem xLeSqrt_2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem sqrtLeX {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

theorem sqrtBound_17 {k : ℕ} (hk : 1 ≤ k) {t P P' E₁ E₂ η' endInProof : ℝ} (ht : 0 ≤ t) (hP' : 0 ≤ P')
    (logHeightInProof_11 : P' ≤ P) (hCoeffMemExpBound : 0 ≤ E₁) (monicInProof_35 : 0 ≤ E₂) (hη : 0 ≤ η') (hlowImpl : k * t * (P' - E₂) ≤ η')
    (hbasisInr : endInProof ≤ (k * (t * (P + E₁)) - η') * η' + (k * (t * (P + E₁)) - η') ^ 2 / (2 * k)) :
    endInProof ≤ (k * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 + (k * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ P := hP'.trans logHeightInProof_11
  have hAlgebraMapNeZero : 0 ≤ (k : ℝ) * t := by positivity
  have hExpLeMul_4 : (k : ℝ) * (t * (P + E₁)) = k * t * (P + E₁) := by ring
  rw [hExpLeMul_4] at hbasisInr
  have hClosedBallMembership : 0 ≤ (k : ℝ) * t * (P + E₁) := by positivity
  rcases le_or_gt ((k : ℝ) * t * (P + E₁)) η' with h | h
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ 0 := by
      have e : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) =
          ((k : ℝ) * t * (P + E₁) - η') * ((2 * k - 1) * η' + k * t * (P + E₁)) / (2 * k) := by
        field_simp
        ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 ≤ (2 * (k : ℝ) - 1) * η' := mul_nonneg (by linarith) hη
      linarith
    have h2 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 := by
      have : 0 ≤ P ^ 2 - P' ^ 2 := by nlinarith
      positivity
    have h3 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by positivity
    linarith
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ ((k : ℝ) * t * (P + E₁) - η') ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h3 : ((k : ℝ) * t) ^ 2 * (P' ^ 2 - 2 * P * E₂) ≤ η' ^ 2 := by
      rcases le_or_gt E₂ P' with h4 | h4
      · have h5 : 0 ≤ (k : ℝ) * t * (P' - E₂) := mul_nonneg hAlgebraMapNeZero (by linarith)
        have h6Impl : ((k : ℝ) * t * (P' - E₂)) ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ h5 hlowImpl 2
        have h7 : P' ^ 2 - 2 * P * E₂ ≤ (P' - E₂) ^ 2 := by nlinarith
        have h8Impl := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith
      · have h7 : P' ^ 2 - 2 * P * E₂ ≤ 0 := by nlinarith
        have h8Impl := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith [sq_nonneg η']
    have h9Impl : ((k : ℝ) * t * (P + E₁)) ^ 2 = ((k : ℝ) * t) ^ 2 * (P + E₁) ^ 2 := by ring
    nlinarith

theorem sqrtLeMax {S S' : ℝ} (ltTransPolynomialIdentityLt : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') :
    Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 ≤ max 0 (S - S') := by
  rcases le_or_gt 0 S' with hS' | hS'
  · rcases le_or_gt 0 S with hS | hS
    · rw [Real.sq_sqrt hS, Real.sq_sqrt hS']
      exact le_max_right _ _
    · rw [Real.sqrt_eq_zero'.2 hS.le, Real.sq_sqrt hS']
      calc (0 : ℝ) ^ 2 - S' ≤ 0 := by nlinarith
        _ ≤ max 0 (S - S') := le_max_left _ _
  · have h0 : Real.sqrt S' = 0 := Real.sqrt_eq_zero'.2 hS'.le
    have h1 : Real.sqrt S = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    calc Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 = 0 := by rw [h0, h1]; ring
      _ ≤ max 0 (S - S') := le_max_left _ _

theorem sqrtBound_10 {k : ℕ} (hk : 1 ≤ k) {t S S' E₁ E₂ η' endInProof Q : ℝ} (ht : 0 ≤ t) (hCoeffMemExpBound : 0 ≤ E₁)
    (monicInProof_35 : 0 ≤ E₂) (hη : 0 ≤ η') (hlowImpl : k * t * (Real.sqrt S' - E₂) ≤ η')
    (hbasisInr : endInProof ≤ (k * (t * (Real.sqrt S + E₁)) - η') * η' + (k * (t * (Real.sqrt S + E₁)) - η') ^ 2 / (2 * k))
    (ltTransPolynomialIdentityLt : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S)
    (transvectionInProof_6 : k * t * (S - S') / 2 ≤ Q) (hQ : 0 ≤ Q) :
    endInProof ≤ k * t * Q + (k * t) ^ 2 * (Real.sqrt S * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have h1 := sqrtBound_17 hk ht (Real.sqrt_nonneg _) hle hCoeffMemExpBound monicInProof_35 hη hlowImpl hbasisInr
  have h2 := sqrtLeMax ltTransPolynomialIdentityLt
  have hl : 0 ≤ (k : ℝ) * t := by positivity
  have h4 : (k : ℝ) * t * max 0 (S - S') / 2 ≤ Q := by
    rcases le_total (S - S') 0 with h | h
    · rw [max_eq_left h]; simpa using hQ
    · rw [max_eq_right h]; exact transvectionInProof_6
  have h3 : ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2 ≤ k * t * Q := by
    calc ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2
        ≤ ((k : ℝ) * t) ^ 2 * max 0 (S - S') / 2 := by gcongr
      _ = k * t * ((k * t) * max 0 (S - S') / 2) := by ring
      _ ≤ k * t * Q := by gcongr
  linarith

theorem powIdentity_1072 {q M k' T h ϖ t s : ℝ} (hk' : k' ≠ 0) (hT : T ≠ 0) :
    q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k' =
      q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T)) := by
  field_simp
  ring

theorem powBoundInProof_1597 {u k' h : ℝ} (hu : 0 < u) (hPowBound_102 : u ^ 30 / 4 ≤ k') :
    h ^ 2 / k' ≤ (2 * h / u ^ 15) ^ 2 := by
  have hValueNonneg_89 : 0 < k' := lt_of_lt_of_le (by positivity) hPowBound_102
  calc h ^ 2 / k' ≤ h ^ 2 / (u ^ 30 / 4) := div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) hPowBound_102
    _ = (2 * h / u ^ 15) ^ 2 := by field_simp; ring

theorem powBoundInProof_1508 {u M k' T t s : ℝ} (hu1 : 1 ≤ u) (boundedDegree_139 : M ≤ u ^ 3) (hValueNonneg_89 : 0 ≤ k')
    (hPowBound_99 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (htsImpl : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    M * k' * s ^ 3 + k' * t ^ 2 / T ≤ (2 * t / u ^ 50) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e1 : M * k' * s ^ 3 ≤ t ^ 2 / u ^ 100 := by
    rw [le_div_iff₀ (by positivity), htsImpl]
    have hMk : M * k' ≤ u ^ 33 := by
      calc M * k' ≤ u ^ 3 * u ^ 30 := mul_le_mul boundedDegree_139 hPowBound_99 hValueNonneg_89 (by positivity)
        _ = u ^ 33 := by ring
    have hPowEqLeTrans_115 : u ^ 133 ≤ s := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hs
    calc M * k' * s ^ 3 * u ^ 100 = (M * k') * u ^ 100 * s ^ 3 := by ring
      _ ≤ u ^ 33 * u ^ 100 * s ^ 3 := by gcongr
      _ = u ^ 133 * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
  have e2 : k' * t ^ 2 / T ≤ t ^ 2 / u ^ 100 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k' * t ^ 2 * u ^ 100 ≤ u ^ 30 * t ^ 2 * u ^ 100 := by gcongr
      _ = t ^ 2 * u ^ 130 := by ring
      _ ≤ t ^ 2 * u ^ 3000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have e3Impl : (2 * t / u ^ 50) ^ 2 = 4 * (t ^ 2 / u ^ 100) := by field_simp; ring
  have e4 : 0 ≤ t ^ 2 / u ^ 100 := by positivity
  rw [e3Impl]
  linarith

theorem normLeRange {X q M a₁ a₂ a₃ : ℝ} (hq0Impl : 0 ≤ q) (hM0Impl : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hX : X ≤ q * M * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) :
    Real.sqrt X ≤ Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃) := by
  have hsum : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (a₁ + a₂ + a₃) ^ 2 := by
    have := mul_nonneg h₁ h₂
    have := mul_nonneg h₁ h₃
    have := mul_nonneg h₂ h₃
    have e : (a₁ + a₂ + a₃) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by ring
    linarith
  have hmainImpl : X ≤ (Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq0Impl, Real.sq_sqrt hM0Impl]
    exact le_trans hX (mul_le_mul_of_nonneg_left hsum (mul_nonneg hq0Impl hM0Impl))
  calc Real.sqrt X ≤ Real.sqrt ((Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2) := Real.sqrt_le_sqrt hmainImpl
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrtBound_52 {q k h ϖ t : ℝ} (hq0Impl : 0 ≤ q) (hϖ : 0 ≤ ϖ) (ht : 0 ≤ t) (hMulLeOne_9 : q * k * ϖ ≤ 1)
    (hhk : 16 * h ≤ k * t) : Real.sqrt q * Real.sqrt (t * h * ϖ) ≤ t / 4 := by
  rw [← Real.sqrt_mul hq0Impl]
  have e3Impl := mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg hq0Impl ht) hϖ)
  have e4 := mul_le_mul_of_nonneg_left hMulLeOne_9 (sq_nonneg t)
  have e : q * (t * h * ϖ) ≤ (t / 4) ^ 2 := by
    have e5 : q * t * ϖ * (k * t) = t ^ 2 * (q * k * ϖ) := by ring
    have e6 : q * t * ϖ * (16 * h) = 16 * (q * (t * h * ϖ)) := by ring
    have e7Impl : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    linarith
  calc Real.sqrt (q * (t * h * ϖ)) ≤ Real.sqrt ((t / 4) ^ 2) := Real.sqrt_le_sqrt e
    _ = t / 4 := Real.sqrt_sq (by positivity)

theorem powBoundInProof_1541 {u h t : ℝ} (hu1 : 1 ≤ u) (ht : 0 ≤ t) (hh : 16 * h ≤ u ^ 3 * t) :
    u * (2 * h / u ^ 15) ≤ t / 4 := by
  have hu0 : 0 < u := by linarith
  have e : u * (2 * h / u ^ 15) = 2 * u * h / u ^ 15 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * u)
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 4 ≤ 15)) ht
  have f3Impl : 0 ≤ t * u ^ 15 := by positivity
  have f4 : 2 * u * (u ^ 3 * t) = 2 * (t * u ^ 4) := by ring
  have f5 : 2 * u * (16 * h) = 16 * (2 * u * h) := by ring
  linarith

theorem powBoundInProof_1025 {u t : ℝ} (hu : 100 ≤ u) (ht : 0 ≤ t) : u * (2 * t / u ^ 50) ≤ t / 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e : u * (2 * t / u ^ 50) = 2 * u * t / u ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 : 8 * u ≤ u ^ 2 := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 50)) ht
  have f3Impl := mul_le_mul_of_nonneg_left f1 ht
  have f4 : t * (8 * u) = 4 * (2 * u * t) := by ring
  linarith

theorem powBoundInProof_1785 {u k h t : ℝ} (hu : 100 ≤ u) (hk0Impl : 0 ≤ k) (hku : k ≤ u ^ 3) (h0 : 0 ≤ h) (ht : 0 ≤ t) :
    k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50) ≤ 2 * ((k * t + h) / u ^ 10) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hPowEqBy_408 : k * (2 * h / u ^ 15) ≤ h / u ^ 10 := by
    have e : k * (2 * h / u ^ 15) = 2 * k * h / u ^ 15 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : 2 * u ^ 13 ≤ u ^ 15 := by
      have e2 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u ^ 2 by nlinarith) (pow_pos hu0 13).le
      linarith
    calc 2 * k * h * u ^ 10 ≤ 2 * u ^ 3 * h * u ^ 10 := by gcongr
      _ = h * (2 * u ^ 13) := by ring
      _ ≤ h * u ^ 15 := mul_le_mul_of_nonneg_left f1 h0
  have hPowEqBy_745 : k * (2 * t / u ^ 50) ≤ 2 * k * t / u ^ 10 := by
    have e : k * (2 * t / u ^ 50) = 2 * k * t / u ^ 50 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  have hsplit : 2 * ((k * t + h) / u ^ 10) = h / u ^ 10 + 2 * k * t / u ^ 10 + h / u ^ 10 := by ring
  have logHeightInProof_13 : 0 ≤ h / u ^ 10 := by positivity
  linarith

theorem sqrtBound_38 {q u M k k' T h ϖ t s : ℝ} (hq0Impl : 0 ≤ q) (hLogBound_46 : q ≤ u) (hMulLeOne_9 : q * k * ϖ ≤ 1)
    (hϖ : 0 ≤ ϖ) (hu : 100 ≤ u) (hM1 : 1 ≤ M) (boundedDegree_139 : M ≤ u ^ 3) (hk1Impl : 1 ≤ k) (hku : k ≤ u ^ 3)
    (hPowBound_102 : u ^ 30 / 4 ≤ k') (hPowBound_99 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (h0 : 0 ≤ h)
    (hhk : 16 * h ≤ k * t) (htsImpl : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        t * Real.sqrt M ∧
      k * Real.sqrt M *
          Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have ht0Impl : 0 ≤ t := by rw [htsImpl]; positivity
  have hValueNonneg_89 : 0 < k' := lt_of_lt_of_le (by positivity) hPowBound_102
  have hM0Impl : 0 ≤ M := by linarith
  have hT0Impl : T ≠ 0 := by rw [hT]; positivity
  rw [powIdentity_1072 hValueNonneg_89.ne' hT0Impl]
  have hsq₁ : Real.sqrt (t * h * ϖ) ^ 2 = t * h * ϖ := Real.sq_sqrt (by positivity)
  have h2 := powBoundInProof_1597 (h := h) hu0 hPowBound_102
  have h3 := powBoundInProof_1508 hu1 boundedDegree_139 hValueNonneg_89.le hPowBound_99 hT htsImpl hs
  have oneLeExpExp := normLeRange (X := q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T))) hq0Impl hM0Impl
    (Real.sqrt_nonneg (t * h * ϖ)) (by positivity : 0 ≤ 2 * h / u ^ 15) (by positivity : 0 ≤ 2 * t / u ^ 50)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq0Impl hM0Impl))
  have hSqrtEqLeTrans_2 : Real.sqrt q ≤ u := le_trans (Real.sqrt_le_sqrt hLogBound_46) (sqrtLeX hu1)
  constructor
  · have w1Impl := sqrtBound_52 hq0Impl hϖ ht0Impl hMulLeOne_9 hhk
    have hh : 16 * h ≤ u ^ 3 * t := le_trans hhk (mul_le_mul_of_nonneg_right hku ht0Impl)
    have w2Impl := powBoundInProof_1541 hu1 ht0Impl hh
    have submoduleExpSym := powBoundInProof_1025 hu ht0Impl
    have hConstMulIdentity := mul_le_mul_of_nonneg_right hSqrtEqLeTrans_2 (by positivity : 0 ≤ 2 * h / u ^ 15)
    have hMulLeMulOfNonnegRightIdentity_12 := mul_le_mul_of_nonneg_right hSqrtEqLeTrans_2 (by positivity : 0 ≤ 2 * t / u ^ 50)
    have submoduleInProof_20 : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) ≤ t := by
      have e : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) =
          Real.sqrt q * Real.sqrt (t * h * ϖ) + Real.sqrt q * (2 * h / u ^ 15) +
            Real.sqrt q * (2 * t / u ^ 50) := by ring
      have e2 : u * (2 * h / u ^ 15) = (2 * h / u ^ 15) * u := by ring
      have e3Impl : u * (2 * t / u ^ 50) = (2 * t / u ^ 50) * u := by ring
      have e4 : Real.sqrt q * (2 * h / u ^ 15) = (2 * h / u ^ 15) * Real.sqrt q := by ring
      have e5 : Real.sqrt q * (2 * t / u ^ 50) = (2 * t / u ^ 50) * Real.sqrt q := by ring
      linarith
    calc _ ≤ Real.sqrt q * Real.sqrt M * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) := oneLeExpExp
      _ = Real.sqrt M * (Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := by ring
      _ ≤ Real.sqrt M * t := mul_le_mul_of_nonneg_left submoduleInProof_20 (Real.sqrt_nonneg _)
      _ = t * Real.sqrt M := by ring
  · have hk := powBoundInProof_1785 hu (by linarith) hku h0 ht0Impl
    have hk0Impl : 0 ≤ k * Real.sqrt M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc _ ≤ k * Real.sqrt M * (Real.sqrt q * Real.sqrt M *
            (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := mul_le_mul_of_nonneg_left oneLeExpExp hk0Impl
      _ = Real.sqrt q * (Real.sqrt M * Real.sqrt M) *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by ring
      _ = Real.sqrt q * M *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by
          rw [Real.mul_self_sqrt hM0Impl]
      _ ≤ Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hM0Impl)
          linarith

theorem addIdentity_60 {R₀ k L Y e₁ e₂ b w τ : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hY : 0 ≤ Y) (hw : 0 ≤ w)
    (he₁ : e₁ ≤ w) (he₂ : e₂ ≤ w) (hb : b ≤ w + 1) (hτ : R₀ * k ^ 2 * L ≤ τ) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ ≤ 40 * τ * (Y + w + 1) := by
  have hF : 0 ≤ R₀ * k ^ 2 * L := by positivity
  have h0 : 12 * (2 * (Y + e₁) + b) + 4 * e₂ ≤ 40 * (Y + w + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hF
  have h2 := mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ 40 * (Y + w + 1))
  have e1 : R₀ * k ^ 2 * L * (12 * (2 * (Y + e₁) + b) + 4 * e₂) =
      12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ := by ring
  have e2 : τ * (40 * (Y + w + 1)) = 40 * τ * (Y + w + 1) := by ring
  linarith

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory
