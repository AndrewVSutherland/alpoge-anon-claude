module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleMatrix_18 (w : QuantitativeImpl.PairMemDomUpperData L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : MixedSampleSpace → Γ} {T' : MixedSampleSpace → Δ}
    (hT : IsUniformLocal (pairVariables T T')) {x x' u u' : w.W.M.F} (hx : IsFixedByStabilizer T x) (hx' : IsFixedByStabilizer T x') (hu : IsFixedByStabilizer T' u)
    (hu' : IsFixedByStabilizer T' u') (hxNImpl : IsPolarToInvariants x) (matrixCondition_100 : IsPolarToInvariants x') (isUnitSubmoduleSubfield : IsPolarToInvariants u) (matrixCondition_95 : IsPolarToInvariants u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ conePairing (x ⊞₂ u) (x' ⊞₂ u') = conePairing x x' + conePairing u u' := by
  haveI := w.toExt.isDense
  have hI := IsDenseEqvTheory_2.indepInProof_6 hT
  have hxx' : IsPolarToInvariants (x ⊞₂ x') :=
    ((ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtLocTheory.submoduleMatrixMatrixCondition w.toSubmoduleMaskElimMaskData T).box x ⟨hx, hxNImpl⟩ x' ⟨hx', matrixCondition_100⟩).2
  obtain ⟨-, hip, prodMulDistribHprod⟩ := distIdentity_2 (W := w.W) hI hxNImpl matrixCondition_100 hxx' hx hx' hu hu'
  exact ⟨prodMulDistribHprod, hip⟩

end ArtinLSeries.IsGaloisProdCongrTheory

end
