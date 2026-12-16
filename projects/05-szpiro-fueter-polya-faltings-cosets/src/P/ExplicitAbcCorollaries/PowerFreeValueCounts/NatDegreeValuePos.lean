module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities2

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

open Polynomial Arithmetic.PolynomialAbcCorollaries

namespace ArithmeticExplicitInequalities_8

theorem addIdentity_723 (r A : ℕ) : powerSavingExponent r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold powerSavingExponent
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem valuePos_220 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < powerSavingExponent r (A : ℝ) := by
  rw [addIdentity_723]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem addIdentityDivLeDivIffLe {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : powerSavingExponent r (A : ℝ) ≤ 1 / 2 := by
  rw [addIdentity_723]
  have h8Impl : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have hPowEqOnePow : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast h8Impl
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end ArithmeticExplicitInequalities_8

open ArithmeticExplicitInequalities_8 in
theorem natDegreeValuePos (hS : CastRingHomSeparableCondition_29) (h3 : CastRingHomSeparableCondition_41) (hW : IccCardCondition_2) : ArithmeticExplicitInequalities_8 := by
  intro f H A hsep hr hH hL X
  have hC := hW (EvalPrimeCondition f) (powerSavingExponent f.natDegree (A : ℝ)) (2 * H + 2) (arithmeticExplicitInequalities_18 f.natDegree H A)
    (valuePos_220 hr A) (addIdentityDivLeDivIffLe hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [addIdentity_723] at hC
  exact hC

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
