module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.Field

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane.HalfLeSelfIcoTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem maxLeTsubLeSelfLe (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : measurableNNReal k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurableInProof_2 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (measurableNNReal k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem measurableInProof_6 (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) : IsBoundedWeight p (measurableNNReal k f) := by
  refine ⟨measurableInProof_2 k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (maxLeTsubLeSelfLe k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem measurableInProof_7 (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) : IsBoundedWeight p (f - measurableNNReal k f) :=
  hf.intermediateFieldGt (measurableInProof_2 k hf.1)

theorem powEqMul_37 (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - measurableNNReal k f μ) * (2 * (measurableNNReal k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (measurableNNReal k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (measurableNNReal k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - measurableNNReal k f μ = μ / k := by
    unfold measurableNNReal
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have rEqZero : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [rEqZero]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem measureEqIco_3 (g : ℝ → ℝ) :
    ∫ μ, g μ ∂logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : logMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem measureEqIco_2 (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * measurableNNReal k f μ ∂logMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (measurableNNReal k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - measurableNNReal k f) μ : ℝ) ^ 2 ∂logMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (measurableNNReal k f μ : ℝ) - f μ) := by
  have he := measurableInProof_6 k hf
  have hr := measurableInProof_7 k hf
  have h0 := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.measureEqZero (p := p)
  have i1Impl : Integrable (fun μ => (f μ : ℝ) * measurableNNReal k f μ) (logMeasure p) := OnePointMeasurableRealToNNRealTheory.integrableGtGaussianReal hf he h0
  have i2Impl : Integrable (fun μ => (measurableNNReal k f μ : ℝ) ^ 2) (logMeasure p) := by
    simpa [sq] using OnePointMeasurableRealToNNRealTheory.integrableGtGaussianReal he he h0
  have i3Impl : Integrable (fun μ => ((f - measurableNNReal k f) μ : ℝ) ^ 2) (logMeasure p) := by
    simpa [sq] using OnePointMeasurableRealToNNRealTheory.integrableGtGaussianReal hr hr h0
  rw [← integral_add i2Impl i3Impl, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have j1Impl : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * measurableNNReal k f a))) (logMeasure p) :=
    (i1Impl.const_mul _).const_mul _
  have j2Impl : Integrable (fun a => (k : ℝ) ^ 2 * ((measurableNNReal k f a : ℝ) ^ 2 + ((f - measurableNNReal k f) a : ℝ) ^ 2))
      (logMeasure p) := (i2Impl.add i3Impl).const_mul _
  rw [← integral_sub j1Impl j2Impl, measureEqIco_3, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - measurableNNReal k f) μ : ℝ) = f μ - measurableNNReal k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (maxLeTsubLeSelfLe k f μ)]
  simp only [hsub]
  have hidImpl := powEqMul_37 k f hμ0
  field_simp
  linear_combination hidImpl

end ZeroFreeHalfPlane.HalfLeSelfIcoTheory
