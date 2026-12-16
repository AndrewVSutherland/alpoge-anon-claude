module
public import P.DiophantineApplications.SectorPacking.SectorPacking2

@[expose] public section

namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues

private theorem mulIdentity_1278 (x y : ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ X Y : ℤ, (X : ℚ) = N * x ∧ (Y : ℚ) = N * y := by
  refine ⟨x.den * y.den, by positivity, x.num * y.den, y.num * x.den, ?_, ?_⟩
  · push_cast
    rw [← Rat.mul_den_eq_num x]
    ring
  · push_cast
    rw [← Rat.mul_den_eq_num y]
    ring

private theorem addNonneg_8 (c s : ℚ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ c + k * s := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-c / s)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have h : -c / s ≤ k := hK.trans (by exact_mod_cast hk)
  rw [div_le_iff₀ hs] at h
  linarith

private theorem fEqCoeff_6 (f : BinaryPolynomial) (hf : f.totalDegree ≤ 2) :
    f = C (f.coeff (Finsupp.single 0 2)) * X 0 ^ 2
      + C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * (X 0 * X 1)
      + C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2
      + C (f.coeff (Finsupp.single 0 1)) * X 0 + C (f.coeff (Finsupp.single 1 1)) * X 1
      + C (f.coeff 0) := by
  have hXY : (X 0 * X 1 : BinaryPolynomial) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X]
  rw [hXY]
  ext m
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, m = Finsupp.single 0 i + Finsupp.single 1 j :=
    ⟨m 0, m 1, by ext k; fin_cases k <;> simp⟩
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 - i := by omega
    interval_cases i <;> interval_cases j <;>
      simp [coeff_X_pow, coeff_X, coeff_C, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  · have hsum : ∑ k ∈ (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).support,
        (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j : Fin 2 →₀ ℕ) k = i + j := by
      rw [Finset.sum_subset (Finset.subset_univ _) (by intro k _ hk; simpa using hk)]
      simp [Fin.sum_univ_two]
    have h0 : f.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by omega)
    simp [coeff_X_pow, coeff_X, coeff_C, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two, h0]
    split_ifs <;> first | (exfalso; omega) | simp

private theorem aEqPow_4 (a b c : ℚ) (h : b ^ 2 = 4 * a * c) :
    ∃ k p q : ℚ, a = k * p ^ 2 ∧ b = 2 * k * p * q ∧ c = k * q ^ 2 := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      subst ha
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h)
    exact ⟨c, 0, 1, by simp [ha], by simp [hb], by ring⟩
  · refine ⟨a, 1, b / (2 * a), by ring, by field_simp, ?_⟩
    field_simp
    linear_combination -h

private theorem zNePow (a b c d e β : ℚ) (hβ : 0 < β)
    (hD : 4 * a * c - b ^ 2 ≠ 0) :
    ∃ z w : ℤ × ℤ, z ≠ w ∧ 0 ≤ z.2 ∧ (z.2 : ℚ) ≤ β * z.1 ∧ 0 ≤ w.2 ∧ (w.2 : ℚ) ≤ β * w.1 ∧
      a * (z.1 : ℚ) ^ 2 + b * z.1 * z.2 + c * (z.2 : ℚ) ^ 2 + d * z.1 + e * z.2 =
        a * (w.1 : ℚ) ^ 2 + b * w.1 * w.2 + c * (w.2 : ℚ) ^ 2 + d * w.1 + e * w.2 := by
  obtain ⟨x₀, y₀, hc₁, hc₂⟩ : ∃ x₀ y₀ : ℚ, 2 * a * x₀ + b * y₀ + d = 0 ∧
      b * x₀ + 2 * c * y₀ + e = 0 :=
    ⟨(b * e - 2 * c * d) / (4 * a * c - b ^ 2), (b * d - 2 * a * e) / (4 * a * c - b ^ 2),
      by linear_combination (-d) * mul_inv_cancel₀ hD, by linear_combination (-e) * mul_inv_cancel₀ hD⟩
  obtain rfl : d = -2 * a * x₀ - b * y₀ := by linear_combination hc₁
  obtain rfl : e = -b * x₀ - 2 * c * y₀ := by linear_combination hc₂
  obtain ⟨m, hm⟩ := exists_int_gt y₀
  obtain ⟨n, hn⟩ := exists_int_gt (x₀ + (m - y₀) / β)
  have hr : (m - y₀) < β * (n - x₀) := by
    have h := (div_lt_iff₀ hβ).mp (show (m - y₀) / β < n - x₀ by linarith)
    linarith
  obtain ⟨N, hN, X₀, Y₀, hX, hY⟩ := mulIdentity_1278 x₀ y₀
  have hLogBound_45 : (0 : ℚ) < N := by exact_mod_cast hN
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℤ, (A₁ : ℚ) = N * (n - x₀) := ⟨N * n - X₀, by push_cast; rw [hX]; ring⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℤ, (A₂ : ℚ) = N * (m - y₀) := ⟨N * m - Y₀, by push_cast; rw [hY]; ring⟩
  have hMulPosIdentity_15 : (0 : ℚ) < A₂ := by rw [hA₂]; exact mul_pos hLogBound_45 (by linarith)
  have hMulEqBy_186 : (0 : ℚ) < β * A₁ - A₂ := by
    rw [hA₁, hA₂]
    nlinarith [mul_lt_mul_of_pos_left hr hLogBound_45]
  have hn' : (n : ℚ) = x₀ + A₁ / N := by rw [hA₁]; field_simp; ring
  have hm' : (m : ℚ) = y₀ + A₂ / N := by rw [hA₂]; field_simp; ring
  have hu : -(b * A₁ + 2 * c * A₂) ≠ 0 ∨ 2 * a * A₁ + b * A₂ ≠ 0 := by
    by_contra h
    push Not at h
    have h' : (4 * a * c - b ^ 2) * A₂ = 0 := by linear_combination (-2 * a) * h.1 - b * h.2
    exact hMulPosIdentity_15.ne' ((mul_eq_zero.mp h').resolve_left hD)
  obtain ⟨N', hN', W₁, W₂, hW₁, hW₂⟩ :=
    mulIdentity_1278 (-(b * A₁ + 2 * c * A₂)) (2 * a * A₁ + b * A₂)
  have hHNIdentity_3 : (0 : ℚ) < N' := by exact_mod_cast hN'
  have hW : W₁ ≠ 0 ∨ W₂ ≠ 0 := by
    rcases hu with h | h
    · left
      rintro rfl
      exact h ((mul_eq_zero.mp (by rw [← hW₁]; simp)).resolve_left hHNIdentity_3.ne')
    · right
      rintro rfl
      exact h ((mul_eq_zero.mp (by rw [← hW₂]; simp)).resolve_left hHNIdentity_3.ne')
  obtain ⟨k, h₁, h₂, h₃, h₄⟩ := ((addNonneg_8 (m + W₂) A₂ hMulPosIdentity_15).and
    ((addNonneg_8 (m - W₂) A₂ hMulPosIdentity_15).and
    ((addNonneg_8 (β * (n + W₁) - (m + W₂)) (β * A₁ - A₂) hMulEqBy_186).and
    (addNonneg_8 (β * (n - W₁) - (m - W₂)) (β * A₁ - A₂) hMulEqBy_186)))).exists
  refine ⟨(n + k * A₁ + W₁, m + k * A₂ + W₂), (n + k * A₁ - W₁, m + k * A₂ - W₂), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    rcases hW with hW | hW <;> omega
  · have h : (0 : ℚ) ≤ ((m + k * A₂ + W₂ : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h
  · push_cast
    linarith
  · have h : (0 : ℚ) ≤ ((m + k * A₂ - W₂ : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h
  · push_cast
    linarith
  · push_cast
    rw [hn', hm', hW₁, hW₂]
    ring

theorem symIdentity_5 : PermEquivPermPhaseData := by
  intro f α hP hdegImpl
  have hf := fEqCoeff_6 f hdegImpl
  set a := f.coeff (Finsupp.single 0 2)
  set b := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := f.coeff (Finsupp.single 1 2)
  set d := f.coeff (Finsupp.single 0 1)
  set e := f.coeff (Finsupp.single 1 1)
  set g := f.coeff 0
  by_cases hD : 4 * a * c - b ^ 2 = 0
  · obtain ⟨k, p, q, ha, hb, hc⟩ := aEqPow_4 a b c (by linear_combination (-1 : ℚ) * hD)
    refine ⟨k, p, q, d, e, g, ?_⟩
    rw [hf, ha, hb, hc]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  · exfalso
    obtain ⟨β, filterInProof_54, hβα⟩ := exists_rat_btwn hP.1
    have hβ : (0 : ℚ) < β := by exact_mod_cast filterInProof_54
    obtain ⟨z, w, hzw, hz0Impl, hQuot_14, hw0, hValuationIdentity_13, heq⟩ := zNePow a b c d e β hβ hD
    have hvalImpl : ∀ u : ℤ × ℤ, val f u =
        a * (u.1 : ℚ) ^ 2 + b * u.1 * u.2 + c * (u.2 : ℚ) ^ 2 + d * u.1 + e * u.2 + g := by
      intro u
      simp only [val, ev]
      conv_lhs => rw [hf]
      simp
      ring
    have hmem : ∀ u : ℤ × ℤ, 0 ≤ u.2 → (u.2 : ℚ) ≤ β * u.1 →
        u ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α} := by
      intro u h0 h1
      have h0Impl : (0 : ℚ) ≤ u.2 := by exact_mod_cast h0
      have h1Impl : (0 : ℚ) ≤ u.1 := by
        by_contra hneg
        push Not at hneg
        nlinarith [mul_neg_of_pos_of_neg hβ hneg]
      refine ⟨show (0 : ℚ) ≤ u.2 from h0Impl, ?_⟩
      have : ((u.2 : ℚ) : ℝ) ≤ (β : ℝ) * ((u.1 : ℚ) : ℝ) := by exact_mod_cast h1
      have h1r : (0 : ℝ) ≤ ((u.1 : ℚ) : ℝ) := by exact_mod_cast h1Impl
      calc ((u.2 : ℚ) : ℝ) ≤ (β : ℝ) * ((u.1 : ℚ) : ℝ) := this
        _ ≤ α * ((u.1 : ℚ) : ℝ) := mul_le_mul_of_nonneg_right hβα.le h1r
    exact hzw (hP.2.injOn (hmem z hz0Impl hQuot_14) (hmem w hw0 hValuationIdentity_13) (by rw [hvalImpl, hvalImpl, heq]))

end Arithmetic.Deduction.SectorPacking
