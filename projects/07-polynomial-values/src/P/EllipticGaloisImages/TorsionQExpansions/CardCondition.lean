module
public import P.EllipticGaloisImages.TorsionQExpansions.Surjective
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormDiscriminant
public import P.EllipticGaloisImages.TorsionQExpansions.PowNeZeroMulNeZero
public import P.EllipticGaloisImages.TateParameters.ModularFormModularFormClass
public import P.EllipticGaloisImages.FrickeFunctions.UpperHalfPlane

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem surjectiveInProof_17 : CorollariesCondition ∧ AnalyticOrderAtOfComplexCondition ∧ ModularGroupLogCondition ∧ PeriodPairCondition :=
  ⟨surjectiveInProof, modularFormDiscriminant_5, piPosPiLeFour, powNeZeroMulNeZero⟩

theorem cardCondition_14 :
    CorollariesCondition ∧ AnalyticOrderAtOfComplexCondition ∧ ModularGroupLogCondition ∧ PeriodPairCondition ∧ CorollariesCondition_7 ∧ CardCondition_13 :=
  ⟨surjectiveInProof, modularFormDiscriminant_5, piPosPiLeFour, powNeZeroMulNeZero, modularFormModularFormClass,
    upperHalfPlane_4⟩

end Corollaries
