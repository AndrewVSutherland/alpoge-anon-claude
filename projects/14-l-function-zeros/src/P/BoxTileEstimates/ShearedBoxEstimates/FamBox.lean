module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)

def famBox_4 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : FamImpl w (Box Q × Box N) :=
  FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod (famBox e J u))

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
