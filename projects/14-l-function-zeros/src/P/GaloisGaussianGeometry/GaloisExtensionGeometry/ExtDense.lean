module
public import P.GaloisReductionEstimates.CoordinateRenamings.AppAct
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem denseInProof_6 (h : Ext L) : SubCondition_6 h.W := h.dense

def inlInProof_7 (h : Ext L) : ArtinLSeries.ExtSpecSubgroupEquivToExtData h where
  φ := coneInProof_23 (denseInProof_6 h)
  spec := coneIdentity_27 (denseInProof_6 h)

end ArtinLSeries.PlaceApproximation
