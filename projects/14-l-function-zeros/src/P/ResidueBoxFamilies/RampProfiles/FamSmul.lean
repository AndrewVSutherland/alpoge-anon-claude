module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famSmul_4 {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : FamImpl w Γ) :
    CondSuccCondition (FamImpl.smul c (FamilyOperations.add (FamImpl.filterLocal a) (FamImpl.smul b z))) (FamilyOperations.add (FamImpl.filterLocal a') (FamImpl.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [FamImpl.smul, FamilyOperations.add, FamImpl.famInProof_4, FamImpl.filterLocal]
  rw [RadialMetricAction.boxIdentity, smul_smul, smul_smul, dist_self]

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
