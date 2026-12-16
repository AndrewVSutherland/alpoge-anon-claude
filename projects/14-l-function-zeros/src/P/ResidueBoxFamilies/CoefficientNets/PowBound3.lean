module

public import P.ResidueBoxFamilies.CoefficientNets.FamMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem subEqAdd_6 {m k d : ℕ} (factorialInProof_2 : k + (d + 1) = m) :
    artinLSeries_30 m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * artinLSeries_30 m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - artinLSeries_30 m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * artinLSeries_30 m k := by
    unfold artinLSeries_30
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold artinLSeries_30
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem powBoundInProof_221 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧ 2 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧ 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  obtain ⟨coefficientNormInProof_3, -, -⟩ := hT
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) coefficientNormInProof_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hcoordEach_2
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  unfold ResidueFamilyEstimates.oneInProof
  refine ⟨Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num), ?_, Real.rpow_nonneg hT0Impl.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [hcoordEach_2])).2 (by linarith only [hcoordEach_2])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one hT0Impl.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hT0Impl.le

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory
