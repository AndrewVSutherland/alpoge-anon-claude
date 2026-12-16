module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasurableRealToNNRealCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

theorem measurableConditionArtinLSeries {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : ArtinLSeries.ProjectiveLineCones.AntitoneCondition n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ windowRange p) (l : Fin (r + 1)) : ZeroFreeHalfPlane.MeasurableCondition n (ArtinLSeries.ProjectiveLineCones.gam_2 c U l) := by
  have hg : ∀ μ, gam U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold gam
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (gam U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [ArtinLSeries.ProjectiveLineCones.gam_2, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [ArtinLSeries.ProjectiveLineCones.gam_2, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [ArtinLSeries.ProjectiveLineCones.gam_2, hc.2 l j hj]

theorem defaultIdentity (n : ℕ) : ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (fun _ _ => 0) = 0 := by
  simp [ZeroFreeHalfPlane.Cone.eNNRealLeMetric, ZeroFreeHalfPlane.aevalEqRange, weightMass]

end ArtinLSeries.ProjectiveLineCones.MeasurableRealToNNRealCoeToNNRealTheory
