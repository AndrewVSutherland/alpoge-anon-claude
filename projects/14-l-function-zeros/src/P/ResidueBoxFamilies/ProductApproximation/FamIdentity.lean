module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem famIdentity {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, FamImpl w (Γ α))
    (Z : MixedSampleSpace → ∀ α, Γ α) (hZImpl : IsUniformLocal Z) :
    (FamImpl.productSubmodules F).Y Z = (FamImpl.productSubmodules fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun α o => Z o α)).mp hZImpl
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨matrixCondition_4 w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show boxSum Finset.univ (fun α => (F α).Y fun o => Z o α) =
    boxSum Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := spanIdentity_42 hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end ArtinLSeries.CutOutInWeightImpl.PermCondition
