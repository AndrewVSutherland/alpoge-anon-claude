import P.EffectiveFaltingsCosets.IntegralSpecialisations.TraceArithmetic
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.HsizeHcard
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.PushNegHy
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain
import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamHaveI
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.DerivationGtPoint
import P.EffectiveFaltingsCosets.FiniteRankCosets.EvalEqZero
import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamHaveI2
import P.EffectiveFaltingsCosets.IntegralSpecialisations.MvPolynomial
import P.EffectiveFaltingsCosets.IntegralSpecialisations.PointRange
import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaConstArithmetic
import P.EffectiveFaltingsCosets.IntegralSpecialisations.Frames2
import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamHstat
import P.EffectiveFaltingsCosets.IntegralSpecialisations.HaveIIsAlgClosed
import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralPushCondition

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

def arithmeticEffectiveForm_37 (g : ℕ) : ℕ := 3 * Arithmetic.V.EffectiveForm.jump^[4] vojtaConst (corollariesLogCotangent g)

def arithmeticEffectiveForm_45 (g d : ℕ) : ℕ :=
  atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) (corollariesLogCotangent g) d +
    Arithmetic.V.EffectiveForm.jump^[4] vojtaConst (corollariesLogCotangent g) * corollariesLogCotangent g * d

theorem hsizeHcard_5 : NumberFieldMvPolynomialCondition_110 arithmeticEffectiveForm_37 arithmeticEffectiveForm_45 :=
  hsizeHcard_4 hconstHaveI _ _ corollariesLogCotangent_3

theorem powGt_101 : NumberFieldMvPolynomialCondition_93 (fun g => arithmeticEffectiveForm_37 (corollariesLogCotangent g) * corollariesLogCotangent g ^ 4)
    fun g d => arithmeticEffectiveForm_45 (corollariesLogCotangent g) d + arithmeticEffectiveForm_37 (corollariesLogCotangent g) * corollariesLogCotangent g ^ 5 * d :=
  pushNegHy _ _ hsizeHcard_5

theorem traceMvPolynomial_2 : CharZeroMvPolynomialCondition_39 :=
  lamHaveI_3 traceInProof mvPolynomialInProof_306 (lamHaveI_2 haveIIsDomain) derivationGtPoint

theorem lamHstatSuccTranscendental : NumberFieldMvPolynomialCondition_97 := lamHstat_2 (succTranscendental vojtaConstArithmetic)

theorem abelianSetting_3 : GroundNumberFieldCondition_8 :=
  pointAddSubgroup _ (haveIIsAlgClosed_3 (haveICharZero charZeroCharZeroOfInjectiveAlgebra) traceMvPolynomial_2 valuationDistinctUniv mvPolynomialInProof_306
    pointRange lamHstatSuccTranscendental) hconstHaveI

end Arithmetic.AckermannBounds.LogCotangentImpl
