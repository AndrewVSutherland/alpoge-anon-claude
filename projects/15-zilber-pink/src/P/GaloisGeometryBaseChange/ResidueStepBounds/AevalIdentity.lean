module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.RedResTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def aevalIdentity_3 (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.onePoint S + ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.logCard p * conePairing (L2Filtration.ofLatticeElement ((h.res p).red S)) (u p)

end ZeroFreeHalfPlane.Field.RedResTheory
