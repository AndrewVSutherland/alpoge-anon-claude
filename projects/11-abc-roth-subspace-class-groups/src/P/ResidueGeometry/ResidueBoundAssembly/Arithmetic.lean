import P.ResidueGeometry.ResidueApproximation.NameIsRat
import P.ResidueGeometry.ResidueApproximation.CoeffConditionCondition
import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.ResidueApproximation.HbaseOrder
import P.ResidueGeometry.DenseGeometryEstimates.OrderPowBound
import P.ResidueGeometry.DenseGeometryEstimates.DependsOn
import P.ResidueGeometry.DenseGeometryEstimates.SubmoduleLam
import P.ResidueGeometry.DenseGeometryEstimates.ZModAbel
import P.ResidueGeometry.DenseGeometryEstimates.Split
import P.ResidueGeometry.DenseGeometryEstimates.HGStep
import P.ResidueGeometry.DenseGeometryEstimates.HyZMod2
import P.ResidueGeometry.DenseGeometryEstimates.HyZMod
import P.ResidueGeometry.DenseGeometryEstimates.TEqSupport
import P.ResidueGeometry.DenseGeometryEstimates.HxShiftZMod
import P.ResidueGeometry.DenseGeometryEstimates.PreHx
import P.ResidueGeometry.DenseGeometryEstimates.CasesZero
import P.ResidueGeometry.DenseGeometryEstimates.HEInd
import P.ResidueGeometry.DenseGeometryEstimates.SubmoduleZMod
import P.ResidueGeometry.DenseGeometryEstimates.SuccPre
import P.ResidueGeometry.DenseGeometryEstimates.ZModLoc2
import P.ResidueGeometry.DenseGeometryEstimates.LocHat
import P.ResidueGeometry.DenseGeometryEstimates.ZModLoc
import P.ResidueGeometry.DenseGeometryEstimates.ZModLoc3
import P.ResidueGeometry.DenseGeometryEstimates.LocLoc
import P.ResidueGeometry.DenseGeometryEstimates.ValuationIdentitySize
import P.ResidueGeometry.DenseGeometryEstimates.NamesSubmoduleSize
import P.ResidueGeometry.DenseGeometryEstimates.SpanIdentityNotMemErase
import P.ResidueGeometry.DenseGeometryEstimates.HcInjective
import P.ResidueGeometry.DenseGeometryEstimates.HGStep2
import P.ResidueGeometry.DenseGeometryEstimates.ImLmEqReLm
import P.ResidueGeometry.DenseGeometryEstimates.TopIdentity
import P.ResidueGeometry.DenseGeometryEstimates.BoxBox
import P.ResidueGeometry.DenseGeometryEstimates.InsertNameValuePos
import P.ResidueGeometry.ResidueApproximation.DropFinProdFinEquiv
import P.ResidueGeometry.ResidueApproximation.ArithmeticLeRfl2
import P.ResidueGeometry.ResidueApproximation.ArithmeticLeRfl
import P.ResidueGeometry.ResidueApproximation.ArithmeticLeRfl3
import P.ResidueGeometry.ResidueApproximation.AccAdm
import P.ResidueGeometry.ResidueApproximation.PowZeroOneMul
import P.ResidueGeometry.ScaleRegimes.LamBound
import P.ResidueGeometry.ResidueApproximation.AdmRound
import P.ResidueGeometry.ResidueBoundAssembly.DistSqNonneg
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundUnfold
import P.ResidueGeometry.ResidueBoundAssembly.HtposFactorialBound
import P.ResidueGeometry.ResidueBoundAssembly.AlgebraicClosureZMod
import P.ResidueGeometry.ResidueBoundAssembly.EvalIdentity
import P.ResidueGeometry.ResidueBoundAssembly.SubmoduleHj
import P.ResidueGeometry.ResidueBoundAssembly.UnfoldCons
import P.ResidueGeometry.ResidueBoundAssembly.SubmoduleEvalIff
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundLtOfLtOfLe
import P.ResidueGeometry.ResidueBoundAssembly.ArithmeticLeRfl2
import P.ResidueGeometry.ResidueBoundAssembly.ArithmeticLeRfl
import P.ResidueGeometry.ResidueBoundAssembly.HaveILeRfl
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundRed
import P.ResidueGeometry.ResidueBoundAssembly.LogBoundPlaceForm
import P.ResidueGeometry.ResidueBoundAssembly.FibreWide
import P.ResidueGeometry.ResidueBoundAssembly.NumSucc
import P.ResidueGeometry.ResidueBoundAssembly.LeastSymDistinct
import P.ResidueGeometry.ResidueBoundAssembly.SizesResPrimes

namespace Arithmetic.E.WidthExponentTheory

open Arithmetic.E.DenseGeometryEstimates

theorem arithmeticInProof_60 : MaxLogCondition := by
  have nameInProof_2 : PrimeNeZeroCondition_6 := spanIdentityNotMemErase
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have ihxInProof : SubringSubmoduleCondition := hbaseOrder
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have preInProof_5 : PrimeNeZeroCondition_8 := preHx hxShiftZMod
  have meanInProof_5 : PrimeNeZeroCondition_9 := boxBox (hunifAckMembership nameInProof_2 hcInjective hGStep) topIdentity_10
  have stepsInProof : SubringArithmeticCondition_5 := arithmeticLeRfl neZeroSupportMonomial ihxInProof rpowNonneg_2 meanInProof_5
  have hRootInProof_6 : SubringArithmeticCondition_6 := arithmeticLeRfl_2 ihxInProof rpowNonneg_2 namesSubmoduleSize stepsInProof
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 ihxInProof rpowNonneg_2 uXYInProof (locHat uXYInProof)
  have leOfDvd_2 : SubringArithmeticCondition := powZeroOneMul ihxInProof rpowNonneg_2 hRootInProof_6 (insertNameValuePos nameInProof_2) zModLoc nameInProof
    zModLoc_3 zModLoc_2 submoduleZMod_54
  have schemeCondition_5 : PrimeNeZeroCondition_10 :=
    succPre toNNRealToNNRealCoe preInProof_5 (casesZero_2 hxShiftZMod preInProof_5) hEInd
  have hSubmoduleLamIdentity : SubringArithmeticCondition_3 := lamBound_25 ihxInProof rpowNonneg_2 (accAdm ihxInProof rpowNonneg_2 uXYInProof submoduleLam) nameInProof
    hyZMod hyZMod_2 hGStep_2 schemeCondition_5 zModAbel (valuationIdentitySize uXYInProof) zModLoc zModLoc_2 locLoc_2
  have argumentInProof_2 : SubringArithmeticCondition_2 := admRound ihxInProof rpowNonneg_2 tEqSupport
  exact @topSizes ihxInProof leOfDvd_2 hSubmoduleLamIdentity argumentInProof_2 distInProof_4 logBoundUnfold algebraicClosureZMod_3 evalIdentity_9 submoduleHj logBoundLtOfLtOfLe arithmeticLeRfl_5
    arithmeticLeRfl_4 haveILeRfl htposFactorialBound unfoldCons submoduleEvalIff logBoundRed logBoundPlaceForm fibreWide numSucc
    leastSymDistinct sizesResPrimes

end Arithmetic.E.WidthExponentTheory
