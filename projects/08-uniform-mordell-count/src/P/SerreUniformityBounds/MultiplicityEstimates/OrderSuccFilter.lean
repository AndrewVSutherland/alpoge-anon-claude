module
public import P.SerreUniformityBounds.MultiplicityEstimates.TermLattice
public import P.SerreUniformityBounds.MultiplicityEstimates.SubmoduleSubring
public import P.SerreUniformityBounds.MultiplicityEstimates.ToFunEquiv
public import P.SerreUniformityBounds.MultiplicityEstimates.Count
public import P.SerreUniformityBounds.MultiplicityEstimates.ProductLeftAlgHomOfId
public import P.SerreUniformityBounds.MultiplicityEstimates.LinearIndependentPairIff
public import P.SerreUniformityBounds.MultiplicityEstimates.NeZeroOut
public import P.SerreUniformityBounds.MultiplicityEstimates.Subring
public import P.SerreUniformityBounds.MultiplicityEstimates.ToFunExpBound
public import P.SerreUniformityBounds.MultiplicityEstimates.LeOrGtCard
public import P.SerreUniformityBounds.MultiplicityEstimates.ShiftOneLeOrderIffConstCoeffEqZero
public import P.SerreUniformityBounds.MultiplicityEstimates.DerivIdeal
public import P.SerreUniformityBounds.MultiplicityEstimates.OrdCount

@[expose] public section

namespace Corollaries.EllipticTranscendence

theorem orderSuccFilter : PrimeIsAlgClosedCondition_2 :=
  unfoldFunProp_2
    { order := succFilter
      addSubgroupPoint := orIffNotImpLeftResidueField
      count := ordRank
      matrixNeZero := injectiveIffMapEqZeroSubtype
      periodPair_25 := antidiagonalInProof
      theta := linearIndependentPairIff
      zeros := leOrGtCard
      bGt := subalgebraBoundEvalGt
      translation := logBoundFiniteDimensional
      natDegreeNatDegreePos := symSubmodule
      sumLeSubmoduleSubfield := ordCount
      idealDistinct_3 := oddIffOut
      line := pushNotInProof_22
      distinct := neZeroOut }

end Corollaries.EllipticTranscendence
