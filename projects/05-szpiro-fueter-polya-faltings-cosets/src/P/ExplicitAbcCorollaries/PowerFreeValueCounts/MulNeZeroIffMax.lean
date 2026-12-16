module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace NatDegreeCorollariesCondition

theorem abcStatementBound_10 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement.naturalRadical m : ℝ) := by
  have h : 0 < AbcStatement.naturalRadical m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem maxBound_26 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem addNonpos_4 {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end NatDegreeCorollariesCondition

open NatDegreeCorollariesCondition in
theorem mulNeZeroIffMax : NatDegreeCorollariesCondition := by
  intro f hd n a b hNeInProof
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hNeInProof).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (maxBound_26 hb) (addNonpos_4 hd n)
    _ ≤ _ := abcStatementBound_10 _

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
