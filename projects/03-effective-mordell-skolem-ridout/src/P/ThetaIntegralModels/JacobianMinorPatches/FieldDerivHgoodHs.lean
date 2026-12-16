module
public import P.ThetaIntegralModels.JacobianMinorPatches.RedDenMinor
public import P.ThetaIntegralModels.JacobianMinorPatches.Matrix
public import P.ThetaIntegralModels.JacobianMinorPatches.MatrixDenCoord
public import P.ThetaIntegralModels.JacobianMinorPatches.DerivationCompAlgebraMap
public import P.ThetaIntegralModels.JacobianMinorPatches.LetIAlgebra
public import P.ThetaIntegralModels.JacobianMinorPatches.PosMatrix
public import P.ThetaIntegralModels.JacobianMinorPatches.ExistsRatFuncFractionRing

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open PDerivationLifts MinorPatches IsNoetherianRingCharZeroCondition

public theorem fieldDerivHgoodHs : IsNoetherianRingCharZeroCondition :=
  redDenMinor algebraMapMapNeZeroIff derivDerivationHmonoInjective
    (hsHfield fieldDeriv algebraMapToAlgebra_5 injectiveSubtype_2)
    (hgoodHs fieldDeriv)
    (existsEqAddOneOfNeZeroNe fieldDeriv) injectiveAlgebraMap_4
    (twistTensorProduct scaleMapMatrix algebraMapToAlgebra_5)
    (hgoodMinpolyIdentity scaleMapMatrix) (injectiveDen algebraMapMapNeZeroIff)
    (hspanIdeal (injectiveDen algebraMapMapNeZeroIff))
    (hgoodHchart fieldDeriv)
    (hformHgood fieldDeriv_2 toAlgebraAlgebraMap_2)
    (coordOrigin scaleCoord iSupSubmodule injectiveSubtype_2) scaleMapMatrix
    (letIAlgebra matrixDenCoord derivationCompAlgebraMap_2) letIAlgebra_2 posMatrix

end Arithmetic.AbelianHeights.ThetaNullHeight
