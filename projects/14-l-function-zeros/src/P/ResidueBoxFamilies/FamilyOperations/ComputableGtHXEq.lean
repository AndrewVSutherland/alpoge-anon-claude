module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.BoxMatrixEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem computableGtHXEq (hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)) (minInProof_12 : NeZeroFamZModCellData w sc q' (fun m μ => a m μ - θ))
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    projFixedByStabilizer Z (hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ minInProof_12.Y X') = hMinGt.Y Z := by
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  have hx : IsFixedByStabilizer Z (hMinGt.Y Z) := hMinGt.fix Z hZImpl
  have hxNImpl : IsPolarToInvariants (hMinGt.Y Z) := matrixCondition_2 (hMinGt.mean Z hZImpl)
  have hy : IsFixedByStabilizer X' (θ • entropyFiltration w.A.toGaussianGeometry X') := (submoduleMatrixIsClosed X').1.smul θ _ (submoduleMatrix_3 hX'.1)
  have hz : IsFixedByStabilizer X' (minInProof_12.Y X') := minInProof_12.fix X' hX'
  have hNMembership : IsPolarToInvariants (θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ minInProof_12.Y X') :=
    matrixCondition_2 (by rw [boxMidIdentityEq]; exact valueEqZero_289 θ id minInProof_12.toFamImpl X' hX')
  rw [boxMatrixEq_2 hI hxNImpl hx hy hz, boxMidIdentityEq,
    projectionToBaseCongrMatrixEq hI.symm (fun _ _ e => e) hNMembership ((submoduleMatrixIsClosed X').1.box _ hy _ hz) hx]
  exact IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) hx

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
