import P.MilnorWoodMethod.HolomorphicFormNorms.EquivArrowCongr
import P.MilnorWoodMethod.HolomorphicFormNorms.HdiffHcont
import P.MilnorWoodMethod.HolomorphicFormNorms.SliceToMeasurableEquiv
import P.MilnorWoodMethod.HolomorphicFormNorms.MatrixDet
import P.MilnorWoodMethod.HolomorphicFormNorms.ArithmeticInProof215Sig
import P.MilnorWoodMethod.HolomorphicFormNorms.HcontHopenModel
import P.MilnorWoodMethod.HolomorphicFormNorms.VandermondeEnum
import P.MilnorWoodMethod.FiberDiscriminants.HdEqOrNe
import P.MilnorWoodMethod.HolomorphicFormNorms.SmulMul
import P.MilnorWoodMethod.HolomorphicFormNorms.ComapIffValuation
import P.MilnorWoodMethod.HolomorphicFormNorms.HahnSeriesCircle
import P.MilnorWoodMethod.HolomorphicFormNorms.HahnSeriesCoeffEqZeroOfLtOrder
import P.MilnorWoodMethod.HolomorphicFormNorms.HrDimKer
import P.MilnorWoodMethod.HolomorphicFormNorms.HahnSeriesHC
import P.MilnorWoodMethod.HolomorphicFormNorms.IsPullbackSpec
import P.MilnorWoodMethod.HolomorphicFormNorms.IsOpenIsOpenContinuousOnProjBijOn
import P.MilnorWoodMethod.BranchedCoverFunctions.SpaceMvPolynomial
import P.MilnorWoodMethod.HolomorphicFormNorms.DualInr
import P.MilnorWoodMethod.HolomorphicFormNorms.UnfoldBGt
import P.MilnorWoodMethod.HolomorphicFormNorms.Subalgebra
import P.MilnorWoodMethod.HolomorphicFormNorms.Points
import P.MilnorWoodMethod.HolomorphicFormNorms.HahnSeriesCoeffSingleMul

namespace Arithmetic.MilnorWood.FormsL2Norm

theorem filterInProof_2 : BirationalData where
  birationalInProof_3 := rangeIdentity_50
  arithmeticCondition_50 := aevalIndicatorIdentity
  dualInProof_7 := arithmeticInProof_215
  rankLePow := finrankAlgebraicClosure
  tensorInProof_7 := hdEqOrNe
  evalIdentity_25 := hrDimKer
  birationalInProof_5 := hVHG
  tensorInProof_3 := hahnSeries_3
  tensorInProof := hdiscGenus_2
  factorialInProof_73 := hdiffHcont
  tensorInProof_5 := sliceInProof_9
  tensorInProof_6 := bijOnInProof_5
  tensor := algebraicClosureAlgebraMapMap
  tensorInProof_8 := hBHh
  tensorInProof_2 := hbasisFderivIdentity
  positive := indCoeffIdentityMap
  basisInProof := hfinCompIsEmpty
  tensorInProof_4 := spaceMvPolynomial_2
  algebraMapIdentity_61 := submoduleSubalgebra_3
  integralIdentityCoeffIdentity := hcontHopenModel
  tensorInProof_10 := dualInr
  tensorInProof_12 := unfoldBGt

end Arithmetic.MilnorWood.FormsL2Norm
