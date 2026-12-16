module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticConditionCondition
import P.ExplicitAbcCorollaries.SquarefreeValueDensities.Corollaries

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

open Polynomial

namespace CastRingHomSeparableCondition_26

theorem oneLeBound {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem logBound_569 {c : ℤ} {H : ℕ} (expInProof_149 : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le expInProof_149 hcR)

end CastRingHomSeparableCondition_26

open CastRingHomSeparableCondition_26 in
theorem natDegreeDivLeOne : CastRingHomSeparableCondition_26 := by
  intro T hT f hsep hd H n hH a b hab hNeInProof
  set d := f.natDegree
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have expInProof_149 := oneLeBound rEqZero hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := Arithmetic.PolynomialAbcCorollaries.expLeAbcStatement (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => logBound_569 expInProof_149 (hH i)) hab hNeInProof
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
