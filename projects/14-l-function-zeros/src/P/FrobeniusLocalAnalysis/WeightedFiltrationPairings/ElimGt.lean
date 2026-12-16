module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem elimGt_17 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (j : Fin F.M) :
    IsUniformLocal fun ω => (supportEqAlgebraMap F j ω, fun k => F.elimInProof_4 k ω) := by
  exact IsUniformLocal.addGt F.valuationIdentity_2 fun xs : Fin F.M → expIdentity E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
