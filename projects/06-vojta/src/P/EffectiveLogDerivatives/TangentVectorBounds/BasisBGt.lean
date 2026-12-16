module
public import P.EffectiveLogDerivatives.TangentVectorBounds.HvSubEqZero
public import P.EffectiveLogDerivatives.TangentVectorBounds.DetMapDet
public import P.EffectiveLogDerivatives.TangentVectorBounds.BGtInl
public import P.EffectiveLogDerivatives.TangentVectorBounds.BGtHspec
public import P.EffectiveLogDerivatives.TangentVectorBounds.ElimMatrix
public import P.EffectiveLogDerivatives.TangentVectorBounds.HvTangent
public import P.EffectiveLogDerivatives.TangentVectorBounds.Restrict
public import P.EffectiveLogDerivatives.TangentVectorBounds.PowLeSum
public import P.EffectiveLogDerivatives.TangentVectorBounds.HcardHg

@[expose] public section

namespace Arithmetic.V.EffectiveForm.Field
open Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases

theorem basisBGt : EffectiveFormLiftCondition_4 :=
  hcardHg hvSubEqZero detInProof_3 bGtInl bGtHspec hcardInl_2 hvTangent htHzero
    powLeSum_2

end Arithmetic.V.EffectiveForm.Field
