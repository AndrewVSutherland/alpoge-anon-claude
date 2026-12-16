module
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModEqPow
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PrimeOut

@[expose] public section

namespace Corollaries

theorem primeOut_5 (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (hx'UInProof : FInProof_2) :
    NumberFieldWeierstrassCurveCondition_37 :=
  primeOut_3 (zModEqPow_2 stdAddCharInProof_12 hx'UInProof)

end Corollaries
