module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisGeometryBaseChange.ResidueStepBounds.ResSub

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem valueEqZero_194 {x : h.W.M.F} (hx : IsPolarToInvariants x) : x.firstMoment = 0 := by
  have hc : IsRenamingInvariant ((0 : h.W.M.F).shift 1) := fun g => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.natAbsIdentity_3, ← GaussianGeometry.arithmeticActionLeftMulMatrix, valueEqZero_4]
  have e := L2Filtration.matrixIdentity_26 x 0 1
  have e0 := (h.matrixConditionIffPolynomialIff _).1 hx _ hc
  rw [matrixEqZero] at e
  linarith

theorem matrixIdentity_278 {x : h.W.M.F} (hx : x.firstMoment = 0) (y : h.W.M.F) : conePairing x.shiftByNegFirstMoment y.shiftByNegFirstMoment = conePairing x y := by
  have hm := ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 h
  rw [ZeroFreeHalfPlane.Field.RedResTheory.DivInvEqMulSubNegEqAddTheory.matrixIdentity_509 hm, ZeroFreeHalfPlane.Field.RedResTheory.DivInvEqMulSubNegEqAddTheory.matrixIdentity_498 hm, hx, zero_mul, sub_zero]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory

end
