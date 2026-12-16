module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisPrimeEstimates.BumpProfiles.MaxMin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

theorem toNNRealEqMaxMin {p : ℕ} (hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (hLe_61 : η ≤ 1 / 5) (hl : 2 ≤ l) (hlpImpl : 2 * l ≤ p) {hZeroGe_3 : ℝ → ℝ≥0}
    (h6Impl : ∀ μ ∈ Set.Ico 1 (p : ℝ), hZeroGe_3 μ - ResidueGeometry.aevalIdentity_4 η l = ResidueGeometry.windowTent η l μ) (μ : ℝ) :
    aevalEqRange p hZeroGe_3 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * maxMin_2 η (μ / l)).toNNReal := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : aevalEqRange p hZeroGe_3 μ = hZeroGe_3 μ := by
      unfold aevalEqRange
      rw [hIooIdentity, Set.indicator_of_mem hμ]
    rw [hc]
    have h := h6Impl μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, ResidueGeometry.aevalIdentity_4] at hr
    rw [maxMinIdentity hη hAlgebraMapNeZero μ, Real.coe_toNNReal _ (mul_nonneg hAlgebraMapNeZero.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ hAlgebraMapNeZero.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (maxMinNonneg hη _))]
    have e : (hZeroGe_3 μ : ℝ) / l - (2 - η / 2) = ((hZeroGe_3 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((hZeroGe_3 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((hZeroGe_3 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right hAlgebraMapNeZero.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : aevalEqRange p hZeroGe_3 μ = 0 := by
      unfold aevalEqRange
      rw [hIooIdentity, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : maxMin_2 η (μ / l) = 0 := by
      apply maxMinEqZero
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ hAlgebraMapNeZero]
        nlinarith
      · right
        rw [le_div_iff₀ hAlgebraMapNeZero]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end ZeroFreeHalfPlane
