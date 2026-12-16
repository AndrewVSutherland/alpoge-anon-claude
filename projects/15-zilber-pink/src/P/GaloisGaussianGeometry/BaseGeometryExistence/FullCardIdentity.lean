module

public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound
public import P.GaloisGaussianGeometry.BaseGeometryExistence.FoundationsLemmas
public import P.ResidueGeometry.PrimeErrorTerms.LeAddRightGood
public import P.GaloisGaussianGeometry.BaseGeometryExistence.CoeLtCoeLtMinIff
public import P.AbcPolynomialMethod.WittGroupRepresentations.CoeffEqSupport
public import P.AbcPolynomialMethod.GeneralPosition.MulPosIffOfPosLeft
public import P.ResidueGeometry.PrimeErrorTerms.BLeFinrank

@[expose] public section

namespace ArithmeticProofFramework

theorem fullInProof_6 (h : HasBinaryGaussianModel) : RationalAbcWithUnspecifiedConstant := PrimePowerModules.fullInProof_2 PrimePowerModules.vanishingIdealIff PrimePowerModules.sumMemMap (PrimePowerModules.bLeFinrank h)

theorem fullCardIdentity : RationalAbcWithUnspecifiedConstant :=
  let ⟨c⟩ := DyadicCycleBound.dyadicCycleLowerBound.nonempty_liouvilleFlatCertificate
  fullInProof_6 (FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat c)

end ArithmeticProofFramework
