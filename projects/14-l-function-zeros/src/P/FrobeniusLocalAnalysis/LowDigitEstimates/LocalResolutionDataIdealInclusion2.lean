module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubring
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataIdealInclusion
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataIdealInclusion (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (f : MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.MvPolynomialReflMoveIntegerCases m r f →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k)⁻¹ (E.idealInclusion f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := localResolutionDataSubring_2 (L := L) k
  obtain ⟨c₂, hT⟩ := NeCommMeasurableSetBiUnionTheory.localResolutionDataIdealInclusion_2 hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 realInProof_34 hmn hr hch => ?_⟩
  exact hA E (LocalResolutionData.SubringLamCondition.mono (le_max_left _ _) hE) m r (E.idealInclusion f) h1 realInProof_34 hmn (NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E hch) hr
    (hT E (LocalResolutionData.SubringLamCondition.mono (le_max_right _ _) hE) m r f h1 realInProof_34 hmn hr hch)

end ArtinLSeries.LocalResolutionData

end
