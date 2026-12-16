import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated

namespace ArithmeticOrderOneCentersIsolated

theorem factorialLePow_19 {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem powBoundInProof_1437 {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (arithmeticOrderOneCentersIsolated_2 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ arithmeticOrderOneCentersIsolated_2 n := by
    have : 1 ≤ arithmeticOrderOneCentersIsolated_2 n := by
      unfold arithmeticOrderOneCentersIsolated_2
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end ArithmeticOrderOneCentersIsolated

open ArithmeticOrderOneCentersIsolated in
theorem hcoeffPowBound : ArithmeticOrderOneCentersIsolated := by
  intro hcoeffInProof_3 hcoeffInProof_8 hcoeffInProof_6 F _ v r n f j B hn hB hdegImpl hcoeff m mvPolynomialIffEval detNeZero_2 hm
  have hA : (1 : ℝ) ≤ (arithmeticOrderOneCentersIsolated_2 n : ℝ) * B ^ n := powBoundInProof_1437 hn hB
  refine ⟨?_, fun hna hQExpansionIdentity_2 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((arithmeticOrderOneCentersIsolated_2 n : ℝ) * B ^ n)) ^ (r * arithmeticOrderOneCentersIsolated r n) with hxdef
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have hNormLeX : ∀ i k, v ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2 i k) ≤ x :=
      fun i k => hcoeffInProof_3 F v r n f j _ hA hdegImpl hcoeff _ _
    have hdetImpl := Matrix.det_le hNormLeX
    rw [Fintype.card_fin] at hdetImpl
    refine hdetImpl.trans ((factorialLePow_19 hx hm).trans (le_of_eq ?_))
    simp only [hxdef, inlInr_51, inlInr_57]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * arithmeticOrderOneCentersIsolated r n) with hydef
    have hNatDegreeLeN_3 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ hNatDegreeLeN_3
    have hNormLeX : ∀ i k, v ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2 i k) ≤ y :=
      fun i k => hcoeffInProof_8 F v r n f j _ hna hNatDegreeLeN_3 hQExpansionIdentity_2 _ _
    refine (hcoeffInProof_6 F v m _ y hna hy hNormLeX).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [hydef, inlInr_57, ← pow_mul]
    ring_nf

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
