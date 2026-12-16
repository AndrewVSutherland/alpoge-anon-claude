module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.AddRightIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem infinitePlaceLeCard {q : ℕ} [NeZero q] (X : MixedSampleSpace → expIdentity w.D q) {Δ : Type} [Fintype Δ] (Z : MixedSampleSpace → Δ)
    (hXZ : IsUniformLocal (pairVariables X Z)) (infinitePlaceInProof : Δ → 𝓞 L) {MvPolynomialCardCondition_2 : ℕ} (hB : ∀ δ, univSup_2 (w.linearIndependentMemSubmodule 1) (infinitePlaceInProof δ) ≤ MvPolynomialCardCondition_2) :
    IsUniformLocal (pairVariables (w.submoduleSubfieldZMod 1 X (infinitePlaceInProof ∘ Z)) Z) ∧
      eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 X (infinitePlaceInProof ∘ Z)) o ≠ w.submoduleInProof_5 1 X o + infinitePlaceInProof (Z o)) ≤ Fintype.card w.D * MvPolynomialCardCondition_2 / q := by
  obtain ⟨hX, hZImpl, hIndepIdentity_81⟩ := indepIff.mp hXZ
  have hs := Indep.mvPolynomialDvdAeval hX hIndepIdentity_81 fun δ => Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) q (infinitePlaceInProof δ))
  refine ⟨indepIff.mpr ⟨hs.1, hZImpl, hs.2⟩, ?_⟩
  exact addLeCard_2 (w.linearIndependentMemSubmodule 1) hX (t := fun o => infinitePlaceInProof (Z o))
    (hIndepIdentity_81.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) fun _ _ h => congrArg infinitePlaceInProof h) fun o => hB (Z o)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.AddRightIndepTheory

end
