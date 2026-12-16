module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
namespace ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem existsSubmodule {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : MixedSampleSpace → Γ) (hZImpl : IsUniformLocal Z) :
    ∃ W : MixedSampleSpace → Θ, IsUniformLocal (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => hZImpl.1) Θ
  refine ⟨W, indepIff.mpr ⟨hZImpl, hW, hZImpl.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory

end
