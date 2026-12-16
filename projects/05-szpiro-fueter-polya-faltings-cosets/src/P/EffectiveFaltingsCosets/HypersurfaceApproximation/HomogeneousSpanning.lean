import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ComputableArithmetic
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.HomogeneousSpanning2
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.Specialise
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AlgebraicClosureLetI
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.RangeNatDegree
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.HpreimageSubSubmoduleCompletion
import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationConditionIndependent
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GCondition
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GCondition2
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.HderivLiftHcard
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GConditionCondition
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.HderivLiftValuationCondition
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GCondition5
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GCondition3
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.GCondition4
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.HpreimageSubSumIdentity
import P.EffectiveFaltingsCosets.HypersurfaceApproximation.Forms

namespace Arithmetic.AckermannBounds.LogCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent

theorem arithmeticEffectiveForm_58 : MvPolynomialCardCondition_14 (Arithmetic.V.EffectiveForm.jump^[2] vojtaConst) :=
  have bGt := Arithmetic.AckermannBounds.GeneratedCotangentImpl.vojtaConstInProof_2 vojtaConst fun _ => le_rfl
  algebraicClosureLetI _ _ (valuationConditionEffectiveForm 1 2) (hGGIndepHspanHsize 1) (SizeCalculus.hspanHsize _ _ (vojtaConstArithmetic_2 1) bGt.1 bGt.2.2.2.1)

theorem arithmeticEffectiveForm_59 (j : ℕ) (h : 4 < j) : CharZeroMvPolynomialCondition_20 (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  hderivLiftHcard _ _ (valuationConditionEffectiveForm 4 j h) (hGGIndepHspanHsize 4) (modelConditionPowBound _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (valuationConditionIndependent _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (gCondition_6 _ _ _ (valuationConditionEffectiveForm 2 3) (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 2) arithmeticEffectiveForm_58 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2)))

theorem arithmeticEffectiveForm_39 (j : ℕ) (h : 4 < j) : CharZeroMvPolynomialCondition_48 (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  hderivLiftHcard_2 _ _ (valuationConditionEffectiveForm 4 j h) (hGGIndepHspanHsize 4) (modelConditionPowBound _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (valuationConditionIndependent _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (gCondition_9 _ _ _ (valuationConditionEffectiveForm 2 3) (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 2) arithmeticEffectiveForm_58 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2)))

theorem arithmeticEffectiveForm_30 : NumberFieldMvPolynomialCondition_48 (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst)) ∧
    NumberFieldMvPolynomialCondition_55 (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst)) :=
  gCondition_4 _ _ (valuationConditionEffectiveForm 6 7) (hGGIndepHspanHsize 6) (twoLePowLePowRight _ _ (valuationConditionEffectiveForm 1 6) (hGGIndepHspanHsize 1))
    (hpreimageSubSubmoduleCompletion homogeneousSpanning _ _ (valuationConditionEffectiveForm 1 6).1 (hGGIndepHspanHsize 1) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 6) (hGGIndepHspanHsize 1)))
    (arithmeticEffectiveForm_59 6 (by norm_num)) (arithmeticEffectiveForm_39 6 (by norm_num))
    (hderivLiftValuationCondition _ _ (valuationConditionEffectiveForm 5 6) (hGGIndepHspanHsize 5) (valuationConditionIndependent _ _ (valuationConditionEffectiveForm 1 5) (hGGIndepHspanHsize 1))
      (arithmeticEffectiveForm_39 5 (by norm_num)))
    (hsizeHcard_3 hconstHaveI _ _ (degArithmetic vojtaConst _
      ⟨valuationConditionVojtaConst, fun b => valuationConditionVojtaConst.jumpLeRoot 4 2 b⟩
      Arithmetic.AckermannBounds.GeneratedCotangentImpl.vojtaConstInProof_2 Field.aevalIff_11 Arithmetic.VojtaEffective.vojtaConstInProof))

theorem arithmeticEffectiveForm_26 :
    NumberFieldFinrankCondition_103 (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[7] vojtaConst)) :=
  gCondition_7 (gCondition_5 pointZeroMem homogeneousSpanning) _ _ _ (valuationConditionEffectiveForm 5 6) (valuationConditionEffectiveForm 6 7) (hGGIndepHspanHsize 5)
    (hcardValuationCondition _ _ (valuationConditionEffectiveForm 5 6) (hGGIndepHspanHsize 5))
    (leTransLeSelfPow pointZeroMem _ _ (valuationConditionEffectiveForm 1 5).1 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 5) (hGGIndepHspanHsize 1)))
    (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 5) (hGGIndepHspanHsize 1)) (arithmeticEffectiveForm_5 5 (by norm_num))
    (lamHstat _ _ (valuationConditionEffectiveForm 1 5) (hGGIndepHspanHsize 1)) (twoLePowLePowRight _ _ (valuationConditionEffectiveForm 1 5) (hGGIndepHspanHsize 1))
    (arithmeticEffectiveForm_59 5 (by norm_num))

theorem homogeneousSpanning_2 : NumberFieldMvPolynomialCondition_89 := hpreimageSubSumIdentity homogeneousSpanning

end Arithmetic.AckermannBounds.LogCotangentImpl
