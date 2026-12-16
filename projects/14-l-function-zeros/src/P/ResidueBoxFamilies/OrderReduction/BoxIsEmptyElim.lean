module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.IsEmptyElimIsEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem actInProof_11 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : FamImpl w (Box Q)) (y : FamImpl w (Box q)) : Le zMod_2 ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end ArtinLSeries.BoxShearEstimates.IsEmptyElimIsEmptyTheory
