import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

noncomputable section
namespace Arithmetic.F

lemma normBoundInProof_173 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖mvPolynomialChart X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖mvPolynomialChart X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold mvPolynomialChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma normBoundInProof_123 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖mvPolynomialChart Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖mvPolynomialChart Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold mvPolynomialChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have hY0Impl : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma normLePow_53 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖mvPolynomialChart^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have expInProof_148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using normBoundInProof_173 X (by linarith)
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    set Y := mvPolynomialChart^[m + 1] X with hAlgebraMapEqAeval
    have hpowImpl : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hXPos : 0 < ‖X‖ := by linarith
    have hY0Impl : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hYLeS : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hstepImpl : mvPolynomialChart^[m + 1 + 1] X = mvPolynomialChart Y := by
      rw [Function.iterate_succ_apply']
    rw [hstepImpl]
    have := normBoundInProof_123 Y hYLeS
    calc ‖mvPolynomialChart Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem addCommIterateAddApply : ArithmeticCondition_161 := by
  intro d z i j hij hjd hbig
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := mvPolynomialChart^[i] z with hAlgebraMapEqEval
  have hb := normLePow_53 d X hbig m hm
  have expInProof_148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have hpowImpl : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have hXPos : 0 < ‖X‖ := by linarith
  have hY0Impl : 0 ≤ ‖mvPolynomialChart^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end Arithmetic.F
