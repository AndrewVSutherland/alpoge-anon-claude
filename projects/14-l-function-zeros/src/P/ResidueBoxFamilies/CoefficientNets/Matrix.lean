module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.SqrtMulMulNegOfNegOfPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def matrixInProof_468 {G : Type} {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N N₁ : ℕ) (γ : G → CoeffEvalCondition 𝓔 N)
    (D : ArtinLSeriesCarrier_2 G κ m → ZMod N₁) : G → CoeffEvalCondition 𝓔 N :=
  fun g => zMod_15 (γ g) fun β : matrixInProof_2 κ m => D ((g, β.1), β.2)

end SqrtMulMulNegOfNegOfPosTheory

end ArtinLSeries.CoefficientNets
