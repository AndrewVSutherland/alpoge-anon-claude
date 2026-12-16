module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CorollariesCondition_458

theorem maxBound_26 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem addBound_477 {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem oneLeAbcStatement (m : ℕ) : (1 : ℝ) ≤ (AbcStatement.naturalRadical m : ℝ) := by
  have h : 0 < AbcStatement.naturalRadical m := by
    unfold AbcStatement.naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem logLeRange_2 (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end CorollariesCondition_458

open CorollariesCondition_458 in
theorem natDegreeOnePos : ∀ (fibreInProof_2 : NatDegreeCastRingHomCondition_3), CorollariesCondition_458 := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ hNeInProof => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hNeInProof
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (maxBound_26 hb) (by linarith)).trans (oneLeAbcStatement _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, hLtOfLeOfLtIdentity, ht1Impl⟩ := addBound_477 hε
    obtain ⟨A, hA, hLogBound_36⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab hNeInProof => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hNeInProof
    have key := hR f.natDegree δ A hn2 ht1Impl hA hLogBound_36 f rfl hsep B (logLeRange_2 f) a b hab hNeInProof
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (maxBound_26 hb) (by linarith)) (Real.exp_pos _).le

end Arithmetic.PolynomialAbcCorollaries
