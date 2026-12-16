import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace inrDecode

def absoluteValueInProof_12 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue AlgebraicClosureCarrier ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (hvImpl x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem absoluteValueEqPow_2 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : AlgebraicClosureCarrier) : absoluteValueInProof_12 v hvImpl s hs x = v x ^ s := rfl

end inrDecode

theorem inrDecode : PolynomialAevalCondition := by
  intro F _ _ _ v l hA
  obtain ⟨hvImpl, t, ht, hvl⟩ := hA
  refine ⟨inrDecode.absoluteValueInProof_12 v hvImpl t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [inrDecode.absoluteValueEqPow_2, hvl a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [inrDecode.absoluteValueEqPow_2]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end Arithmetic.Parshin.PluricanonicalDegree
