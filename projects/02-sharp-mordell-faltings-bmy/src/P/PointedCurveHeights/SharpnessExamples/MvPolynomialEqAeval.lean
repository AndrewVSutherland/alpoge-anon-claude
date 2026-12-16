import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace discrDivisibilityTotalWeight

def valuationIdentity_5 (u v : ℚ) : ℚ := 3 * u ^ 2 / (2 * v)

def symDistinct (p : ℚ × ℚ) : ℚ × ℚ :=
  (valuationIdentity_5 p.1 p.2 ^ 2 - 2 * p.1, valuationIdentity_5 p.1 p.2 * (p.1 - (valuationIdentity_5 p.1 p.2 ^ 2 - 2 * p.1)) - p.2)

def mvPolynomialEqAeval : ℕ → ℚ × ℚ
  | 0 => (129 / 100, -383 / 1000)
  | k + 1 => symDistinct (mvPolynomialEqAeval k)

lemma valuationIdentityEqAeval_2 {u v : ℚ} (hvImpl : v ≠ 0) : valuationIdentity_5 u v * (2 * v) = 3 * u ^ 2 := by
  unfold valuationIdentity_5; field_simp

lemma symDistinctIdentity_3 {u v : ℚ} (hvImpl : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (symDistinct (u, v)).2 ^ 2 = (symDistinct (u, v)).1 ^ 3 - 2 := by
  have h2 := valuationIdentityEqAeval_2 (u := u) hvImpl
  simp only [symDistinct]
  linear_combination h + (valuationIdentity_5 u v ^ 2 - 3 * u) * h2

lemma symDistinctEqPow {u v : ℚ} (hvImpl : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (symDistinct (u, v)).1 = (u ^ 4 + 16 * u) / (4 * v ^ 2) := by
  have h2 := valuationIdentityEqAeval_2 (u := u) hvImpl
  simp only [symDistinct]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvImpl))]
  linear_combination (2 * valuationIdentity_5 u v * v + 3 * u ^ 2) * h2 - 8 * u * h

lemma valuationIdentity_54 : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

lemma padicValRatEqK (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, valuationIdentity_54, mul_one]

lemma padicValRatEqZero_2 (n : ℕ) (hn : ¬ 2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

lemma addNePadicValRat {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) (h : padicValRat 2 q < padicValRat 2 r) :
    q + r ≠ 0 ∧ padicValRat 2 (q + r) = padicValRat 2 q := by
  have hs : q + r ≠ 0 := by
    intro h0
    have e : r = -q := by linear_combination h0
    rw [e, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hs, padicValRat.add_eq_of_lt hs hq hr h⟩

lemma padicValRatEqSub {u v : ℚ} (hvImpl : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : padicValRat 2 (symDistinct (u, v)).1 = n - 2 := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    omega
  have hPowEqPowAdd_2 : (16 : ℚ) = 2 ^ 4 := by norm_num
  have e4 : (4 : ℚ) = 2 ^ 2 := by norm_num
  have hv2Impl : padicValRat 2 (v ^ 2) = 3 * n := by
    have a := addNePadicValRat (q := u ^ 3) (r := -2) (pow_ne_zero 3 u0) (by norm_num)
      (by rw [padicValRat.pow, hu, padicValRat.neg, valuationIdentity_54]; push_cast; omega)
    rw [h, sub_eq_add_neg, a.2, padicValRat.pow, hu]
    push_cast; ring
  have hs := addNePadicValRat (q := u ^ 4) (r := 16 * u) (pow_ne_zero 4 u0) (mul_ne_zero (by norm_num) u0)
    (by rw [padicValRat.pow, padicValRat.mul (by norm_num) u0, hu, hPowEqPowAdd_2, padicValRatEqK]
        push_cast; omega)
  rw [symDistinctEqPow hvImpl h, padicValRat.div hs.1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvImpl)), hs.2,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 hvImpl), hv2Impl, padicValRat.pow, hu, e4, padicValRatEqK]
  push_cast; ring

lemma symDistinctNeZero {u v : ℚ} (hvImpl : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : (symDistinct (u, v)).2 ≠ 0 := by
  intro h0
  have hc := symDistinctIdentity_3 hvImpl h
  rw [h0] at hc
  have h3 : (symDistinct (u, v)).1 ^ 3 = 2 := by linear_combination -hc
  have := congrArg (padicValRat 2) h3
  rw [padicValRat.pow, padicValRatEqSub hvImpl h hn hu, valuationIdentity_54] at this
  push_cast at this
  omega

lemma padicValRatDistinct (k : ℕ) : (mvPolynomialEqAeval k).2 ≠ 0 ∧ (mvPolynomialEqAeval k).2 ^ 2 = (mvPolynomialEqAeval k).1 ^ 3 - 2 ∧
    padicValRat 2 (mvPolynomialEqAeval k).1 = -2 - 2 * k := by
  induction k with
  | zero =>
    refine ⟨by norm_num [mvPolynomialEqAeval], by norm_num [mvPolynomialEqAeval], ?_⟩
    have e : (mvPolynomialEqAeval 0).1 = ((129 : ℕ) : ℚ) / ((25 : ℕ) : ℚ) / 2 ^ 2 := by norm_num [mvPolynomialEqAeval]
    rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.div (by norm_num) (by norm_num),
      padicValRatEqZero_2 129 (by norm_num), padicValRatEqZero_2 25 (by norm_num), padicValRatEqK]
    norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hn : (-2 - 2 * (k : ℤ)) < 0 := by omega
    have e : mvPolynomialEqAeval (k + 1) = symDistinct ((mvPolynomialEqAeval k).1, (mvPolynomialEqAeval k).2) := rfl
    rw [e]
    refine ⟨symDistinctNeZero h1 h2 hn h3, symDistinctIdentity_3 h1 h2, ?_⟩
    rw [padicValRatEqSub h1 h2 hn h3]
    push_cast; ring

lemma powLeDen_2 {q : ℚ} {m : ℕ} (h : padicValRat 2 q = -(m : ℤ)) : 2 ^ m ≤ q.den := by
  have hd : padicValRat 2 q = padicValInt 2 q.num - padicValNat 2 q.den := rfl
  have hm : m ≤ padicValNat 2 q.den := by
    have : (0 : ℤ) ≤ padicValInt 2 q.num := Nat.cast_nonneg _
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.le_of_dvd q.den_pos pow_padicValNat_dvd)

lemma logLeLogHeight_12 (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right _ _)

lemma isSquareDen_2 {u v : ℚ} (h : v ^ 2 = u ^ 3 - 2) : IsSquare u.den := by
  have e : v.den ^ 2 = u.den ^ 3 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.sub_ofNat_den, Rat.den_pow] at this
  have hd : u.den ∣ v.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, e]
    exact Dvd.intro u.den (by ring)
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  have hpos := u.den_pos
  have : u.den ^ 2 * u.den = u.den ^ 2 * (r * r) := by
    calc u.den ^ 2 * u.den = u.den ^ 3 := by ring
      _ = (u.den * r) ^ 2 := by rw [← hr, e]
      _ = u.den ^ 2 * (r * r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma discrDivisibility (M : ℝ) : ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧
    M ≤ logHeight₁ u := by
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge (M / Real.log 2)
  obtain ⟨h1, h2, h3⟩ := padicValRatDistinct k
  refine ⟨_, _, h1, h2, isSquareDen_2 h2, ?_⟩
  have hm : padicValRat 2 (mvPolynomialEqAeval k).1 = -((2 * k + 2 : ℕ) : ℤ) := by rw [h3]; push_cast; ring
  have hd := powLeDen_2 hm
  calc M ≤ k * Real.log 2 := by rwa [div_le_iff₀ hl2Impl] at hk
    _ ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 := by
        gcongr
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = Real.log ((2 : ℝ) ^ (2 * k + 2)) := by rw [Real.log_pow]
    _ ≤ Real.log ((mvPolynomialEqAeval k).1.den) := Real.log_le_log (by positivity) (by exact_mod_cast hd)
    _ ≤ _ := logLeLogHeight_12 _

lemma aevalEqPow_15 {u : ℚ} (hu : u ≠ 3) :
    aeval ((u - 3)⁻¹ - 1) expSymEqLogBound * (u - 3) ^ 4 = u ^ 3 - 2 := by
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  simp only [expSymEqLogBound, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  field_simp
  ring

end discrDivisibilityTotalWeight

theorem discrDivisibilityTotalWeight : IsSquareDenCondition := by
  intro M
  refine ⟨discrDivisibilityTotalWeight.discrDivisibility M, ?_⟩
  set T : ℝ := (totalWeight ℚ : ℝ) * Real.log 2 with hT
  have hT0Impl : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨u, v, hvImpl, h, -, hM⟩ :=
    discrDivisibilityTotalWeight.discrDivisibility (max M 0 + 2 * T + logHeight₁ (3 : ℚ) + 1)
  have hu : u ≠ 3 := by
    rintro rfl
    linarith [le_max_right M 0]
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨(u - 3)⁻¹ - 1, v / (u - 3) ^ 2, div_ne_zero hvImpl (pow_ne_zero 2 hs), ?_, ?_⟩
  · have key := discrDivisibilityTotalWeight.aevalEqPow_15 hu
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), h, ← key]
    ring
  · have a1 := logHeight₁_add_le (u - 3) (3 : ℚ)
    have a2 := logHeight₁_add_le ((u - 3)⁻¹ - 1) (1 : ℚ)
    rw [sub_add_cancel] at a1 a2
    rw [logHeight₁_inv, logHeight₁_one] at a2
    linarith [le_max_left M 0]

end Arithmetic.MilnorWood.SharpnessExamples
