module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem IndicatorIdentitySubmoduleZModLink.matrixBound_40 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (hp : 3 ≤ p)
    (hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (naturalInProof_45 : IsBoundedWeight p (aevalEqRange p γ))
    {e : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) : D.weightedFiltration (aevalEqRange p γ) e = D.weightedFiltration γ e := by
  refine D.congr naturalInProof_45 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.measureIdentity_2 hp]
    unfold logMeasure
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.isFiniteMeasureEqReal.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold aevalEqRange
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [hIooIdentity, Set.indicator_of_mem hm]

end ZeroFreeHalfPlane
