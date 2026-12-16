module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private theorem valuePos_233 (A B : ℤ) : 0 < logCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem powIdentity_40 {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [shortWeierstrass] using h1

private theorem valueNeZero_166 {A B : ℤ} {P : ShortWeierstrassPoint A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem denNeZero_5 {A B : ℤ} {Q : ShortWeierstrassPoint A B} (hQ : Q ≠ 0) : xDen Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem logLeNaiveHeight {A B : ℤ} (Q : ShortWeierstrassPoint A B) :
    Real.log (xDen Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [xDen, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [xDen, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem powIdentity_796 (hQ : CorollariesCondition_29) {A B : ℤ} (hd : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) (k : ℕ) : filterLimUnder (k • P) = (k : ℝ) ^ 2 * filterLimUnder P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem naiveHeightLeLog {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C₂ * logCurveHeight A B)
    {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) {Q : ShortWeierstrassPoint A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (naturalRadical (xDen Q)) + C₂ * logCurveHeight A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, shortWeierstrass]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (powIdentity_40 h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [xDen, Matrix.cons_val_zero]
    linarith

private theorem logBound_577 {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : naturalRadical D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (naturalRadical D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have hprodImpl : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hprodImpl) h
  have hradImpl : 0 < naturalRadical D := by
    unfold naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrad' : (0 : ℝ) < naturalRadical D := by exact_mod_cast hradImpl
  calc 2 * Real.log (naturalRadical D) = Real.log ((naturalRadical D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos hrad' 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem logbLeN {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem powLeAdd_48 {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (hJImpl : 0 < J)
    (hx : 1 ≤ x) (hcJ : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (hk0Impl : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc hJImpl).le.trans hcJ
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have hMulEqMulLeMulOfNonnegRight_16 : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) hJImpl.le
  have hMulEqMulLeMulOfNonnegRight_25 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJImpl.le
  have hMulEqBy_208 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) hJImpl.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegRight_16 hk0Impl).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) hJImpl.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left hcJ hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 hJImpl
  have h6Impl : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have h8Impl : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem xLeMul_4 {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem addIdentity_766 (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(corollariesInProof_13 : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [corollariesInProof_13, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem pushNotInProof_27 : CorollariesCondition_237 := by
  intro D E hH hC₁ hC₂ affineInProof_4 argumentInProof_13 argumentInProof_11
  obtain ⟨hc, hAffine_6⟩ := argumentInProof_11
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra hNeInProof
  push Not at hNeInProof
  have hdivImpl := affineInProof_4 A B hd P hP n hn2 hNeInProof
  have hJImpl := valuePos_233 A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact valueNeZero_166 hP (by omega)
  have hL := naiveHeightLeLog hC₂ hd h2n
  have hHn : (n : ℝ) ^ 2 * filterLimUnder P - (corollariesInProof_13 : ℝ) * logCurveHeight A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [powIdentity_796 hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, xDen ((n / l) • P) ≠ 0 := fun l hl =>
    denNeZero_5 (valueNeZero_166 hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have extInProof := logBound_577 hnz hdivImpl
  have hU2Impl : ∑ l ∈ n.primeFactors, Real.log (xDen ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * filterLimUnder P * (1 / (l : ℝ) ^ 2) +
        (corollariesInProof_13 : ℝ) * logCurveHeight A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have hupImpl := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [powIdentity_796 hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at hupImpl
    have differentiableOnEqExp := logLeNaiveHeight ((n / l) • P)
    have hAlgebraMapNeZero : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * filterLimUnder P =
        (n : ℝ) ^ 2 * filterLimUnder P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hU2Impl
  obtain ⟨hS, hcard⟩ := argumentInProof_13 n (by omega)
  have hCardEqCardLeUniv_3 : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (logbLeN (by omega))
  have hbound := powLeAdd_48 hc hJImpl hx1 (hAffine_6 A B hd hr P hP) hS hCardEqCardLeUniv_3
    (Nat.cast_nonneg _) hL hHn (extInProof.trans hU2Impl)
  have hle := xLeMul_4 hx1 hbound
  rw [addIdentity_766] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end Corollaries
