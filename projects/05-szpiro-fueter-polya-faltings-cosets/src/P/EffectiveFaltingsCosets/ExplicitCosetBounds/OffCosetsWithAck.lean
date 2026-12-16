import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CutPresentationHgoodMono
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.BirationalData

namespace AbelianSetting

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl

theorem offCosetsWith_ack : OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  presentationLaw additivePointAddEquiv (hgoodMono originRedHringSecond derivationRelativeInequalityAt equivFinCard) _ _ (Arithmetic.RetractionTorsionTheory.jumpGtAck 4 17)
    (lawEquivFin _ _ (valuationConditionEffectiveForm 1 4) (hcardCoeffHeight _ _ (vojtaConstArithmetic_2 1))) arithmeticEffectiveForm_24

end AbelianSetting

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem cosetListWith_ack : CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  gHJ_2 _ _ _ (valuationConditionEffectiveForm 4 5) (Arithmetic.RetractionTorsionTheory.jumpGtAck 5 18) (hGGIndepHspanHsize 4) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4))
    (leTransLeSelfPow pointZeroMem _ _ (valuationConditionEffectiveForm 1 4).1 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)))
    (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (valuationConditionPowBound hcHomogeneous hgenMvPolynomial _ _ (valuationConditionEffectiveForm 2 4) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2)))
    (arithmeticEffectiveForm_5 4 (by norm_num)) (univFilter_26 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)) (lamHstat _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))

end Arithmetic.AckermannBounds.LogCotangentImpl
