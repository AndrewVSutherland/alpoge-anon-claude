import P.ResidueGeometry.DenseGeometryEstimates.DependsOnHbaseOrder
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

open Arithmetic.E.DenseGeometryEstimates Arithmetic.Variants.AbsoluteValueCastCondition

theorem dependsOnHbaseOrder : SubringArithmeticCondition_9 := by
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
  exact @sizesLeast ihxInProof leOfDvd_2 hSubmoduleLamIdentity argumentInProof_2 distInProof_4 logBoundUnfold algebraicClosureZMod_3 evalIdentity_9 submoduleHj logBoundLtOfLtOfLe arithmeticLeRfl_5
    arithmeticLeRfl_4 haveILeRfl htposFactorialBound unfoldCons submoduleEvalIff logBoundRed logBoundPlaceForm fibreWide numSucc
    leastSymDistinct

theorem arithmeticInProof_60 : MaxLogCondition := @sizesResPrimes @dependsOnHbaseOrder

end Arithmetic.E.WidthExponentTheory
