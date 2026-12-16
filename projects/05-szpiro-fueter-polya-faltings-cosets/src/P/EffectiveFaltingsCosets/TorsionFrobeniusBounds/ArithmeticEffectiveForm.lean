import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ComputableArithmetic
import P.EffectiveFaltingsCosets.FiniteRankCosets.SchemesLemmas
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AlgebraicClosureLetI
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MatrixDerivationCondition
import P.EffectiveFaltingsCosets.FiniteRankCosets.HsizeLaw
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HbasisG
import P.EffectiveFaltingsCosets.FiniteRankCosets.RepTrans
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PowAddPowLePowLeft
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardCharZero
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ValuationConditionHaveI
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.TorsionPointsHbasis
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.TorsionPoints
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HlengthValuationCondition
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CardFactorialNeZero
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GEnd
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition4
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition3
import P.EffectiveFaltingsCosets.FiniteRankCosets.ValuationCondition
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.OfAlgebraicIsAlgClosure

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem finiteDimensionalIffFg (j : ℕ) (h : 0 < j) : SizeCalculus.FamAlgebraicIndependentCondition (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  have bGt := Arithmetic.AckermannBounds.GeneratedCotangentImpl.vojtaConstInProof_2 vojtaConst fun _ => le_rfl
  SizeCalculus.hspanHsize _ _ (vojtaConstArithmetic_2 j h) bGt.1 bGt.2.2.2.1

theorem arithmeticEffectiveForm_32 : CharZeroIsAlgClosedCondition_39 (Arithmetic.V.EffectiveForm.jump^[3] vojtaConst) :=
  hcardCharZero _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) (finiteDimensionalIffFg 2 (by norm_num)) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2))

theorem arithmeticEffectiveForm_54 : CharZeroIsAlgClosedCondition_77 (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst) :=
  hlengthValuationCondition addSubgroupOfSub lawInProof_3 absurdSubNeZero _ _ (valuationConditionEffectiveForm 6 7) (hGGIndepHspanHsize 6)
    (hsizeLaw haveIOfFinite_2 pointHomogeneous pointZeroMem addSubgroupOfSub _ _ (valuationConditionEffectiveForm 1 6)
      (lawMax haveIOfFinite_2 _ _ (vojtaConstArithmetic_2 1)))
    (gHJ_4 _ _ _ (valuationConditionEffectiveForm 4 5) (valuationConditionEffectiveForm 5 6) (hGGIndepHspanHsize 4) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4))
      (gCondition_3 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)) (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32))
    (charZeroCharZeroOfInjectiveAlgebra_14 _ _ (valuationConditionEffectiveForm 1 6) (hGGIndepHspanHsize 1)) (powAddPowLePowLeft _ _ (valuationConditionEffectiveForm 1 6)) (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 6) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32)
    (torsionPoints_26 _ _ (valuationConditionEffectiveForm 3 6) (hGGIndepHspanHsize 3) (hcardHclos _ _ (valuationConditionEffectiveForm 1 3))
      (valuationConditionIsAlgebraic _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2))) arithmeticEffectiveForm_32)

theorem arithmeticEffectiveForm_29 : CharZeroIsAlgClosedCondition_56 (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst) :=
  gHJ hgenMvPolynomial lamHaveI _ _ _ (valuationConditionEffectiveForm 4 5) (valuationConditionEffectiveForm 5 7) (hGGIndepHspanHsize 4)
    (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4)) (algebraicClosureLetI _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1) (finiteDimensionalIffFg 1 (by norm_num)))
    (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32) (gCondition_3 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (cardFactorialNeZero _ _ (valuationConditionEffectiveForm 1 4))

theorem arithmeticEffectiveForm_25 : NumberFieldMvPolynomialCondition_45 (Arithmetic.V.EffectiveForm.jump^[10] vojtaConst) :=
  gHJ_3 _ _ _ (valuationConditionEffectiveForm 8 9) (valuationConditionEffectiveForm 9 10) (hGGIndepHspanHsize 8) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 8 9) (hGGIndepHspanHsize 8))
    (leTransLeSelfPow pointZeroMem _ _ (valuationConditionEffectiveForm 1 8).1 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 8) (hGGIndepHspanHsize 1)))
    (gCondition_3 _ _ (valuationConditionEffectiveForm 1 8) (hGGIndepHspanHsize 1))
    (torsionPointsHbasis pointZeroMem _ _ (valuationConditionEffectiveForm 3 8) (hGGIndepHspanHsize 3)
      (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 3) (hGGIndepHspanHsize 1))
      (valuationConditionPowBound hcHomogeneous hgenMvPolynomial _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2))) arithmeticEffectiveForm_32)
    (valuationCondition_28 _ _ (valuationConditionEffectiveForm 7 8) arithmeticEffectiveForm_54 arithmeticEffectiveForm_29)
    (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 8) (hGGIndepHspanHsize 1)) (arithmeticEffectiveForm_5 8 (by norm_num))
    (lamHstat _ _ (valuationConditionEffectiveForm 1 8) (hGGIndepHspanHsize 1)) (gCondition_2 _ _ (valuationConditionEffectiveForm 1 8))

end Arithmetic.AckermannBounds.LogCotangentImpl
