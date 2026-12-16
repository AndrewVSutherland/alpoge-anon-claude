import P.PointedCurveHeights.PointedCurveCells.InrInl

noncomputable section

open PowerSeries Finset

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CharZeroIntermediateFieldCondition_9

open SumIcoIcoCommCoeffZeroXMulTheory

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem inrInlEqZero (N : ℕ) : inrInl_2 ν r N (0 : PowerSeries R) = 0 := by
  simp [inrInl_2]

private theorem inrInlBound_18 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    inrInl_2 ν r (N + 1) (p * q) ≤ inrInl_2 ν r N p * inrInl_2 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, inrInlIdentity_5]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, inrInl_2 ν r 0 (X * s) = 0 := fun s => by
      simp [inrInl_2, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [inrInlIdentity_5, inrInlIdentity_5, inrInlIdentity_5]
    calc r * (r * inrInl_2 ν r N (p' * q'))
        ≤ r * (r * (inrInl_2 ν r N p' * inrInl_2 ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inrInlBound_4 (ν := ν) hr N p' q') hr) hr
      _ = r * inrInl_2 ν r N p' * (r * inrInl_2 ν r N q') := by ring

private theorem inrInlLeAdd (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : inrInl_2 ν r N (p - 1) ≤ x) (hq : inrInl_2 ν r N (q - 1) ≤ y) :
    inrInl_2 ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := inrInlNonneg (ν := ν) hr N (p - 1)
  have h0q := inrInlNonneg (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := inrInlBound_12 (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := inrInlBound_12 (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := inrInlBound_4 (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem inrInlLePow_3 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : inrInl_2 ν r N (p - 1) ≤ x) (n : ℕ) : inrInl_2 ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [inrInlEqZero]
  | succ n ih =>
    rw [pow_succ]
    have := inrInlLeAdd (ν := ν) hr N ih hp
    calc inrInl_2 ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem rangeLePow_3 {q : ℝ} (hq0Impl : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg hq0Impl _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg hq0Impl _
  linarith

private theorem coeffEqZero_115 (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem inrInlBound_5 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (coefficientNormInProof : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    inrInl_2 ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hT0Impl : 0 < T := by linarith
  have hM0Impl : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have hprodImpl : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1Impl) (one_le_pow₀ coefficientNormInProof)) hM
  obtain ⟨r, aevalCoeff_6⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [aevalCoeff_6]; positivity
  obtain ⟨η, habInProof⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have hValueNonneg_21 : 0 < η := by rw [habInProof]; positivity
  have haTImpl : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le ha1Impl coefficientNormInProof
  have hLe_52 : η ≤ 1 / 2 := by
    rw [habInProof, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hAddEqBy_20 : 2 * a * η ≤ 1 := by
    rw [habInProof, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have hMulEqBy_209 : 2 * B * r ≤ 1 / 2 := by
    rw [aevalCoeff_6, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, gramSchmidtNormedInProof⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [gramSchmidtNormedInProof]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, consInProof_35⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [consInProof_35]; simp [hW]
  have hidImpl : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, consInProof_35, sum_sub_distrib, sum_const, card_range, gramSchmidtNormedInProof, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeffEqZero_115 W (by simp at hk'; omega), mul_zero]
  have hCoeffIdentity_62 : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have hidImpl_2 := congrArg (coeff m) hidImpl
    rw [coeff_C_mul, map_sub] at hidImpl_2
    rw [coeff_C_mul, map_sub, hG, ← hidImpl_2, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, inrInl_2 ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [inrInl_2, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact hValueNonneg_21.le
    | succ n ih =>
      have hToExtEqBy : inrInl_2 ν r n W ≤ 2 := by
        have h1 := inrInlBound_12 (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [gramSchmidtNormedInProof]; ring] at h1
        have h2 := inrInlLeOne (ν := ν) (r := r) hν n
        linarith
      have hSn : inrInl_2 ν r n S ≤ 1 / (2 * T) := by
        have h1 := inrInlBound_6 (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, inrInl_2 ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := inrInlLePow_3 (ν := ν) hr0.le n (p := W) (x := η) (by rw [← gramSchmidtNormedInProof]; exact ih) j
          have hpowImpl : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := sizeBound_8 hValueNonneg_21.le a hAddEqBy_20
          linarith
        calc inrInl_2 ν r n S ≤ ∑ j ∈ range a, inrInl_2 ν r n (W ^ j - 1) := by rw [consInProof_35]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [habInProof]; field_simp; ring
      have hxS : inrInl_2 ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (inrInlBound_18 (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (inrInlNonneg (ν := ν) hr0.le n S) hValueNonneg_21.le)
      have hPolynomialDvdG : inrInl_2 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), inrInl_2 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              inrInlBound_6 (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := inrInlBound_10 (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := inrInlBound_8 (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := inrInlBound_9 (ν := ν) hν hr0.le n (k + 1) W
              have h4 : inrInl_2 ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (inrInlNonneg (ν := ν) hr0.le n W) hToExtEqBy _
              have h6Impl : 0 ≤ inrInl_2 ν r (n + 1) ((X * W) ^ (k + 1)) := inrInlNonneg (ν := ν) hr0.le _ _
              calc inrInl_2 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * inrInl_2 ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) h6Impl
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (rangeLePow_3 (by positivity) hMulEqBy_209 _) hM0Impl.le
          _ = 4 * M * B * r := by ring
      have hstepImpl : inrInl_2 ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [inrInlIdentity (ν := ν) (hCoeffIdentity_62 n)]
        calc _ ≤ ν t * inrInl_2 ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              inrInlBound_10 (ν := ν) hr0.le _ _ _
          _ ≤ T * (inrInl_2 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                inrInl_2 ν r (n + 1) (x * S)) :=
              mul_le_mul hT (inrInlBound_3 (ν := ν) hr0.le _ _ _) (inrInlNonneg (ν := ν) hr0.le _ _) hT0Impl.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add hPolynomialDvdG hxS) hT0Impl.le
      have hvalImpl : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [aevalCoeff_6, habInProof]; field_simp; ring
      linarith
  rw [← aevalCoeff_6, ← gramSchmidtNormedInProof]
  exact (key N).trans hLe_52

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CharZeroIntermediateFieldCondition_9
