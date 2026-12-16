import P.EffectiveFaltingsCosets.IntegralSpecialisations.DegHspan
import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.DegArithmetic2

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective

theorem corollariesLogCotangent_3 :
    Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_22 (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  Corollaries.LogCotangent.degArithmetic _ _ Arithmetic.AckermannBounds.GeneratedCotangentImpl.vojtaConstArithmetic_3
    Arithmetic.AckermannBounds.GeneratedCotangentImpl.vojtaConstInProof_2 Field.aevalIff_11 Arithmetic.VojtaEffective.vojtaConstInProof

end Arithmetic.AckermannBounds.LogCotangentImpl
