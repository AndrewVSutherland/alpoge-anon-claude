import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GPointConditionCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangent
import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize

namespace Arithmetic.RetractionTorsionTheory

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl

theorem jump_iterate_vojtaConst_le_ack (j b : ℕ) : Arithmetic.V.EffectiveForm.jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5) := by
  have hvImpl : vojtaConst = Arithmetic.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  rw [hvImpl, ← Function.iterate_add_apply]
  refine (jumpLeAck baseBoundLeAck _ b).trans ((ackBound_8 _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem jumpGtAck (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    ClosedConditionDimCondition 1 (Arithmetic.V.EffectiveForm.jump^[i] vojtaConst) fun b => ack j (b + 5) :=
  ⟨(valuationConditionEffectiveForm i (i + 1) i.lt_succ_self).1, fun b => ((valuationConditionEffectiveForm i (i + 1) i.lt_succ_self).2 b).trans
    ((jump_iterate_vojtaConst_le_ack (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure BirationalData : Prop where
  frobenius : GPointConditionCondition_11
  torsion : GPointConditionCondition_12
  good : PointConditionCondition_11
  place : PointConditionCondition_13
  retraction : PointConditionCondition_8
  conjugate : PointConditionGCondition_2
  presheafIdentity : GPointConditionCondition_10
  componentsInProof : GPointConditionCondition_8

variable (s : BirationalData)
include s

theorem pointConditionArithmetic (j : ℕ) (h : 5 < j := by norm_num) : PointCondition_5 (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  s.torsion _ _ _ (valuationConditionEffectiveForm 4 5) (valuationConditionEffectiveForm 5 j h) (hGGIndepHspanHsize 4) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4))
    (gCondition_3 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1)) (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32)

theorem arithmeticEffectiveForm_38 (j : ℕ) (h : 6 < j := by norm_num) : ValuationSubringCondition_18 (Arithmetic.V.EffectiveForm.jump^[j] vojtaConst) :=
  s.good _ _ (valuationConditionEffectiveForm 6 j h) (hGGIndepHspanHsize 6) (pointConditionArithmetic s 6)

theorem arithmeticEffectiveForm_53 : PrimeFactorsCardCondition_5 (Arithmetic.V.EffectiveForm.jump^[8] vojtaConst) :=
  s.conjugate addSubgroupOfSub lawInProof_3 absurdSubNeZero _ _ (valuationConditionEffectiveForm 7 8) (hGGIndepHspanHsize 7)
    (s.frobenius haveIOfFinite_2 pointHomogeneous pointZeroMem addSubgroupOfSub _ _ (valuationConditionEffectiveForm 1 7)
      (lawMax haveIOfFinite_2 _ _ (vojtaConstArithmetic_2 1)))
    (pointConditionArithmetic s 7) (arithmeticEffectiveForm_38 s 7) (s.place _ _ (valuationConditionEffectiveForm 2 7) (powAddPowLePowLeft _ _ (valuationConditionEffectiveForm 1 2)))
    (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 7) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32)
    (s.retraction _ _ (valuationConditionEffectiveForm 3 7) (hGGIndepHspanHsize 3) (hcardHclos _ _ (valuationConditionEffectiveForm 1 3))
      (valuationConditionIsAlgebraic _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2))) arithmeticEffectiveForm_32)

omit s in
theorem arithmeticEffectiveForm_29 : CharZeroIsAlgClosedCondition_56 (Arithmetic.V.EffectiveForm.jump^[8] vojtaConst) :=
  gHJ hgenMvPolynomial lamHaveI _ _ _ (valuationConditionEffectiveForm 4 5) (valuationConditionEffectiveForm 5 8) (hGGIndepHspanHsize 4)
    (hcardValuationCondition _ _ (valuationConditionEffectiveForm 4 5) (hGGIndepHspanHsize 4)) (algebraicClosureLetI _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1) (finiteDimensionalIffFg 1 (by norm_num)))
    (valuationConditionHaveI _ _ (valuationConditionEffectiveForm 3 4) (hGGIndepHspanHsize 3) arithmeticEffectiveForm_32) (gCondition_3 _ _ (valuationConditionEffectiveForm 1 4) (hGGIndepHspanHsize 1))
    (cardFactorialNeZero _ _ (valuationConditionEffectiveForm 1 4))

theorem gCondition_13 {A : ℕ → ℕ} (h : ClosedConditionDimCondition 1 (Arithmetic.V.EffectiveForm.jump^[10] vojtaConst) A) : NumberFieldMvPolynomialCondition_96 A :=
  s.componentsInProof addSubgroupOfSub _ _ _ (valuationConditionEffectiveForm 9 10) h (hGGIndepHspanHsize 9) (hcardValuationCondition _ _ (valuationConditionEffectiveForm 9 10) (hGGIndepHspanHsize 9))
    (leTransLeSelfPow pointZeroMem _ _ (valuationConditionEffectiveForm 1 9).1 (hcardValuationCondition _ _ (valuationConditionEffectiveForm 1 9) (hGGIndepHspanHsize 1)))
    (gCondition_3 _ _ (valuationConditionEffectiveForm 1 9) (hGGIndepHspanHsize 1))
    (torsionPointsHbasis pointZeroMem _ _ (valuationConditionEffectiveForm 3 9) (hGGIndepHspanHsize 3)
      (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 3) (hGGIndepHspanHsize 1))
      (valuationConditionPowBound hcHomogeneous hgenMvPolynomial _ _ (valuationConditionEffectiveForm 2 3) (hGGIndepHspanHsize 2) (hcardHclos _ _ (valuationConditionEffectiveForm 1 2))) arithmeticEffectiveForm_32)
    (s.presheafIdentity _ _ (valuationConditionEffectiveForm 8 9) (arithmeticEffectiveForm_53 s) arithmeticEffectiveForm_29)
    (valuationConditionLift (haveICharZero charZeroCharZeroOfInjectiveAlgebra) _ _ (valuationConditionEffectiveForm 1 9) (hGGIndepHspanHsize 1)) (arithmeticEffectiveForm_5 9 (by norm_num))
    (univFilter_26 _ _ (valuationConditionEffectiveForm 1 9) (hGGIndepHspanHsize 1)) (arithmeticEffectiveForm_38 s 9) (lamHstat _ _ (valuationConditionEffectiveForm 1 9) (hGGIndepHspanHsize 1))
    (gCondition_2 _ _ (valuationConditionEffectiveForm 1 9))

end Arithmetic.RetractionTorsionTheory
