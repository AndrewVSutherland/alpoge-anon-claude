module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finsuppIdentity (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (hX : E.LocalResolutionDataCondition X) :
    ∃ (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule
    (Θ := (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory

end
