module
public import P.GaussianGeometryEstimates.Ultralimits.Dense
import P.GaussianGeometryEstimates.Ultralimits.HaveI

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valuationSubringInProof.inf u).SubringLamCondition R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < (valuationSubringInProof.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.filterGtLog).1
  have hMonoLeftIdentity := R.hJImpl.mono_left R.hU
  refine ⟨2 / (valuationSubringInProof.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.lamLeExp,
    hMonoLeftIdentity.eventually_ge_atTop 1] with i differentiableOnEqExp hlam hJImpl
  have hJ0Impl : (0 : ℝ) < R.J i := by linarith
  have factorialBound : (valuationSubringInProof.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ hJ0Impl).1 differentiableOnEqExp
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem lamGt_28 : Nonempty (S.d.UltrafilterLamPlaceClsData R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.lamInProof_34 R.U R.hU _ S.lam (S.tendstoGtLam_2.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem existsValuationSubringInf (u : ℕ → ℕ) : ∃ v : S.MetricSpaceBotGtMulActionRepData, (valuationSubringInProof.inf u).SubringLamCondition R → v.ModelCondition ∧ LogBoundInlConditionFilterRepData u v := by
  by_cases h : (valuationSubringInProof.inf u).SubringLamCondition R
  · obtain ⟨c, hc⟩ := filterLeLog_2 S h
    obtain ⟨P⟩ := S.d.lamInProof_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, isMaximalIffAlgebraMap, val⟩ := mvPolynomialEqAeval_6 P
    exact ⟨haveIInProof_3 P ι, fun _ => ⟨haveIInProof_5 hι isMaximalIffAlgebraMap val, haveIInProof_4 hι val⟩⟩
  · obtain ⟨P⟩ := lamGt_28 S
    exact ⟨haveIInProof_3 P (mvPolynomialEqAeval_6 P).choose, fun h' => absurd h' h⟩

end IndepCondition

end ArithmeticProofFramework.Ultralimits
