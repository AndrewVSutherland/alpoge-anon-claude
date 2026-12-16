import P.MilnorWoodMethod.GenericSimpleBranching.ElimRec
import P.MilnorWoodMethod.GenericSimpleBranching.AlgebraMapXSubCNeZero2
import P.MilnorWoodMethod.GenericSimpleBranching.SepPoints
import P.MilnorWoodMethod.GenericSimpleBranching.HaInl
import P.MilnorWoodMethod.GenericSimpleBranching.ResultantMvPolynomial
import P.MilnorWoodMethod.GenericSimpleBranching.HmonoShift
import P.MilnorWoodMethod.GenericSimpleBranching.HgIsPoint
import P.MilnorWoodMethod.GenericSimpleBranching.ContinuousAtPiMeromorphicAt
import P.MilnorWoodMethod.GenericSimpleBranching.FiniteDimensionalExistsIs2
import P.MilnorWoodMethod.GenericSimpleBranching.AbsurdRange
import P.MilnorWoodMethod.GenericSimpleBranching.SingleIdentityHgood
import P.MilnorWoodMethod.GenericSimpleBranching.MatrixCondition

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory

theorem filterInProof_2 : BirationalData where
  centralInProof_4 := resultantMvPolynomial
  finrankEqA := algebraMapXSubCNeZero
  centralInProof_3 := haInl
  centralInProof_2 := absurdRange
  mvPolynomialInProof_17 := finiteDimensionalExistsIs
  centralInProof := hmonoShift
  centralInProof_5 := sepPoints
  transport := matrixCondition_19
  central := elimRec_2
  arithmeticCondition_28 := hCHg
  arithmeticCondition_30 := hgIsPoint
  filterTop := singleIdentityHgood

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
