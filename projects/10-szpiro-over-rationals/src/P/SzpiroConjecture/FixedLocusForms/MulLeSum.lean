module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open Real MeasureTheory UpperHalfPlane
open scoped MatrixGroups ENNReal

theorem measurableSetModularGroup_2 : MeasurableSet ModularGroup.fd :=
  ((isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)).inter
    (isClosed_le (continuous_abs.comp continuous_re) continuous_const)).measurableSet

theorem measurableSetBound_5 (Y : ℝ) (γ : SL(2, ℤ)) :
    MeasurableSet {τ : ℍ | Y ≤ (γ • τ).im} :=
  (isClosed_le continuous_const
    (continuous_im.comp (continuous_const_smul (γ : GL (Fin 2) ℝ)))).measurableSet

theorem mulLeSum_2 {ι : Type*} [Countable ι] (c : ℝ≥0∞) (F : ℍ → ℂ)
    (G : ι → ℍ → ℂ) (hG : ∀ i, Continuous (G i)) (A : Set ℍ) (B : ι → Set ℍ)
    (hA : MeasurableSet A) (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ τ ∈ A, c * ‖F τ‖ₑ ^ 2 ≤ ∑' i, (B i).indicator (fun τ' => ‖G i τ'‖ₑ ^ 2) τ) :
    c * ofComplexInProof_3 F A ≤ ∑' i, ofComplexInProof_3 (G i) (A ∩ B i) := by
  have hA' : MeasurableSet (((↑) : ℍ → ℂ) '' A) := measurableEmbedding_coe.measurableSet_image.mpr hA
  have hB' : ∀ i, MeasurableSet (((↑) : ℍ → ℂ) '' B i) := fun i =>
    measurableEmbedding_coe.measurableSet_image.mpr (hB i)
  have hmeas : ∀ i, AEMeasurable (fun z : ℂ => ‖G i (ofComplex z)‖ₑ ^ 2)
      (volume.restrict (((↑) : ℍ → ℂ) '' A)) := by
    intro i
    have hcont : ContinuousOn (fun z : ℂ => G i (ofComplex z)) (Set.range ((↑) : ℍ → ℂ)) :=
      (hG i).comp_continuousOn (ofComplex.continuousOn.mono (by simp [ofComplex]))
    exact ((hcont.aemeasurable measurableEmbedding_coe.measurableSet_range).mono_measure
      (Measure.restrict_mono (Set.image_subset_range _ _) le_rfl)).enorm.pow_const 2
  calc c * ofComplexInProof_3 F A ≤ ∫⁻ z in ((↑) : ℍ → ℂ) '' A, c * ‖F (ofComplex z)‖ₑ ^ 2 :=
        lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z in ((↑) : ℍ → ℂ) '' A, ∑' i, (((↑) : ℍ → ℂ) '' B i).indicator
        (fun z => ‖G i (ofComplex z)‖ₑ ^ 2) z := by
      refine setLIntegral_mono' hA' ?_
      rintro _ ⟨τ, hτ, rfl⟩
      simp only [ofComplex_apply]
      refine (h τ hτ).trans (le_of_eq (tsum_congr fun i => ?_))
      by_cases hBBound_12 : τ ∈ B i
      · rw [Set.indicator_of_mem hBBound_12, Set.indicator_of_mem (Set.mem_image_of_mem _ hBBound_12),
          ofComplex_apply]
      · rw [Set.indicator_of_notMem hBBound_12, Set.indicator_of_notMem]
        rwa [Function.Injective.mem_set_image UpperHalfPlane.coe_injective]
    _ = ∑' i, ∫⁻ z in ((↑) : ℍ → ℂ) '' A, (((↑) : ℍ → ℂ) '' B i).indicator
        (fun z => ‖G i (ofComplex z)‖ₑ ^ 2) z :=
      lintegral_tsum fun i => (hmeas i).indicator (hB' i)
    _ = ∑' i, ofComplexInProof_3 (G i) (A ∩ B i) := by
      refine tsum_congr fun i => ?_
      rw [lintegral_indicator (hB' i), Measure.restrict_restrict (hB' i), ofComplexInProof_3,
        Set.image_inter UpperHalfPlane.coe_injective, Set.inter_comm]

end Corollaries
