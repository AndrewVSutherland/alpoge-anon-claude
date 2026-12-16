import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n}

theorem RealDepData.LamLowDepData.valueNonneg_291 (hN : K.LamLowDepData) (I : K.C) : 0 ≤ K.existsMvPolynomialAeval I ∧ K.existsMvPolynomialAeval I ≤ K.x := by
  unfold RealDepData.existsMvPolynomialAeval
  split_ifs
  exacts [⟨le_rfl, hN.logDetEqMax.2.2.2.2.2⟩, ⟨hN.logDetEqMax.2.2.2.2.2, le_rfl⟩]

theorem RealDepData.LamLowDepData.logBoundLePow (hN : K.LamLowDepData) (t : ℝ) (I : K.C) : K.logBound t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I := by
  unfold RealDepData.logBound
  split_ifs
  · exact le_rfl
  · linarith [(hN.valueNonneg_291 I).2, hN.flat.2, hN.valuePos_3, div_pos hN.valuePos_3 (hN.powStrictBound_2 12)]

theorem RealDepData.LamLowDepData.zEqZero_2 (hN : K.LamLowDepData) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.logBound t I))) : z = 0 := by
  have hJImpl : 100 ≤ K.J := by
    have h := hN.powBoundInProof_20 hN.valuePos_3.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.logBound t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, RealDepData.logBound, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem rangeInclusionLtMul {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.LamLowDepData)
    (hR : RangeInclusionDepDepData K dep τ) {R : DepSubmoduleSubgroupEquivDepData K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValuationCondition R q m) {l : ι}
    (h : top K τ l ≠ rangeInclusion K τ l) : (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.logDetEqMax.1])) (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
