import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.ResidueGeometry.PrimeErrorTerms.Arithmetic
import P.GaussianGeometryEstimates.PrimeResidueTransfer.UnfoldFam
import P.GaussianGeometryEstimates.PrimeResidueTransfer.Transfer
import P.GaussianGeometryEstimates.PrimeResidueTransfer.MeasureRealNonnegBinEntropy
import P.GaussianGeometryEstimates.PrimeResidueTransfer.EqSelfIffTrueSqrtEqZero
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlCondition4
import P.GaussianGeometryEstimates.PrimeResidueTransfer.HComp
import P.GaussianGeometryEstimates.PrimeResidueTransfer.Hcard
import P.GaussianGeometryEstimates.PrimeResidueTransfer.DistTriangle
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlCondition3
import P.GaussianGeometryEstimates.PrimeResidueTransfer.HBCard
import P.GaussianGeometryEstimates.PrimeResidueTransfer.CardUnionLeHw
import P.GaussianGeometryEstimates.PrimeResidueTransfer.DsimpDist
import P.GaussianGeometryEstimates.PrimeResidueTransfer.CastAbs
import P.GaussianGeometryEstimates.PrimeResidueTransfer.MRes
import P.GaussianGeometryEstimates.PrimeResidueTransfer.MHy
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlCondition5
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlCondition2
import P.GaussianGeometryEstimates.PrimeResidueTransfer.TolRpowNonneg

namespace Arithmetic.E.InlCondition

theorem arithmeticFilter_2 : HeightTransferSubmoduleCondition :=
  transferHeightTransfer_2 arithmeticElimInr arithmeticInProof_83
    filterInProof.FamImpl.unfoldFam_2
    filterInProof.FamImpl.unfoldFam_3
    filterInProof.FamImpl.unfoldFam
    filterInProof.HeightTransferImpl.transferInProof_3
    filterInProof.SubmodulePrimesCondition_2.hEHu
    filterInProof.EqSelfIffTrueSqrtEqZeroTheory.gramKeyUnfold
    filterInProof.EqSelfIffTrueSqrtEqZeroTheory.keyUnfold_2
    filterInProof.ArithmeticInlConditionCondition_3.arithmeticInlCondition_5
    filterInProof.SubmoduleSizesCondition_2.hCompInProof_2
    filterInProof.SubmoduleSizesCondition.hcardInProof_2
    filterInProof.DistLeMulMassTheory.liftResDistTriangle_2
    filterInProof.DistLeMulMassTheory.liftResDistTriangle
    filterInProof.SubmoduleSubgroupEquivCondition_6.submoduleEIdentity
    filterInProof.SubmoduleSubgroupEquivCondition_6.arithmeticInlCondition_6
    filterInProof.DistLeMulMassTheory.distTriangle_2
    filterInProof.DistLeMulMassTheory.distTriangle_4
    filterInProof.DistLeMulMassTheory.distTriangle_3
    filterInProof.SubmodulePrimesCondition_3.hBCard_2
    filterInProof.SubmoduleCondition_34.arithmeticInlCondition_9
    filterInProof.SubmoduleCondition_34.mHy_4
    filterInProof.HCompMeanTheory.lamMean
    filterInProof.HCompMeanTheory.hCompHE
    filterInProof.UnitSpecIsUnitOfDvdUnitTheory.castAbs
    filterInProof.UnitSpecIsUnitOfDvdUnitTheory.castAbs_2
    filterInProof.SubmoduleFamCondition_2.hyDist
    filterInProof.HCompMeanTheory.dsimpResIdentity
    filterInProof.SubmoduleFamCondition_2.mHy_3
    filterInProof.SubmoduleFamCondition_2.mAddGt
    filterInProof.HCompMeanTheory.dsimpDist
    filterInProof.SubmodulePrimesCondition_4.arithmeticInlCondition_4
    filterInProof.SubmoduleMCondition.mHy_2
    filterInProof.SubmoduleCondition.arithmeticInlCondition_8
    filterInProof.SubmoduleCondition.arithmeticInlCondition_7

theorem arithmeticArithmeticFilter : ArithmeticInlConditionCondition_2 :=
  arithmeticInlCondition arithmeticElimInr arithmeticInProof_83 arithmeticFilter_2 filterInProof.PowBoundAddBoundLamSqLeData.hclosureHcard filterInProof.PowBoundAddBoundLamSqLeData.arithmeticInlCondition_3

end Arithmetic.E.InlCondition
