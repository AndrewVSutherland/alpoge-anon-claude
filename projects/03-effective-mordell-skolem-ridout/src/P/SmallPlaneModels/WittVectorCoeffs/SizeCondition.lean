module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeCondition
public import P.SmallPlaneModels.AdmissibleFamilies.HasPlaneModelMono2
public import P.SmallPlaneModels.WittVectorCoeffs.StarRingEndEqPadicAlgCl

@[expose] public section

namespace Arithmetic.CurveReduction

theorem evalIdentityLogCondition : LogConditionLeafData :=
  ⟨RootParFinrankBoundJacData.evalIdentityLevelCondition, RootParFinrankBoundJacData.evalIdentity_224, RootParFinrankBoundJacData.leRflCard, RootParFinrankBoundJacData.cardAddLe, RootParFinrankBoundJacData.logCondition_16, RootParFinrankBoundJacData.arithmeticInProof_183,
    RootParFinrankBoundJacData.arithmeticCondition_142⟩

theorem sizeCondition_4 (h : IdealMvPolynomialCondition_17) : ArithmeticCondition_180 :=
  existsSizeHC (sizeCondition_2 h evalIdentityLogCondition)

end Arithmetic.CurveReduction
