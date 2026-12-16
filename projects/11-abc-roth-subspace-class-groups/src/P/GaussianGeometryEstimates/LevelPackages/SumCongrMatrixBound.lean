import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.StepCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.SumCongr
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LogLogNatCastNonneg2
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HULogBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.StepIdentityDeg
import P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleHN

namespace ExplicitBounds.PrimesStepTheory

theorem sumCongrMatrixBound : StepConditionEvalIdentityLipschitz :=
  ⟨stepCondition_23, degLogAct, hnPolynomialLog, logLogNatCastNonneg_3, finSummableHSClosed,
    stepIdentityDeg, hULogBound, sumCongrInProof_2, matrixBound_148, submoduleHN_4⟩

end ExplicitBounds.PrimesStepTheory
