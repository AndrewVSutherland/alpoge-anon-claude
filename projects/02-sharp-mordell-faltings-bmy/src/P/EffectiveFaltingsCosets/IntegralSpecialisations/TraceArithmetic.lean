import P.EffectiveFaltingsCosets.IntegralSpecialisations.CorollariesLogCotangent
import P.EffectiveVojtaInequality.VojtaBoundAssembly.JumpVojtaConst
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MvPolynomial
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.HsizeHcard2
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Size
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CharZeroCharZeroOfInjectiveAlgebra
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Trace
import P.EffectiveFaltingsCosets.IntegralSpecialisations.CoordBlowupChartRing
import P.EffectiveFaltingsCosets.IntegralSpecialisations.HaveIIsAlgClosed2
import P.EffectiveFaltingsCosets.IntegralSpecialisations.HdenseHaveI

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem arithmeticEffectiveForm_50 :
    NumberFieldMvPolynomialCondition_39 (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  hsizeHcard_3 hconstHaveI _ _ corollariesLogCotangent_3

theorem effectiveFaltingsIffRoot : subgroupOfInProof := ofFinitePoly _ _ arithmeticEffectiveForm_50

theorem traceArithmetic : GroupCondition :=
  hdenseHaveI
    (haveIIsAlgClosed_4 (haveICharZero charZeroCharZeroOfInjectiveAlgebra) traceInProof (integralCondition_5 Arithmetic.VojtaEffective.taylorExpansion)) hconstHaveI

end Arithmetic.AckermannBounds.LogCotangentImpl
