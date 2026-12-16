module

public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinitePlaceUniv
public import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle
public import P.EffectiveVojtaInequality.UltrafilterFrames.NeIffCastNeZero
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
public import P.EffectiveVojtaInequality.UltrafilterFrames.IntermediateField

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.EffectiveCaseTorsionCondition
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.EffectiveForm.Field

theorem liftHeight (bGt : ValuationConditionJumpCondition) (framesInProof_9 : LiftCardConditionCondition_2) (framesInProof_10 : LiftCardConditionCondition_3)
    (liftCondition_220 : LiftCondition_33) (sumBoundUniv : LiftCondition_52) (frames : LiftCondition_13)
    (powGt_10 : LiftCondition_26) (maximalIdealEqLog : LiftCondition_34) (mvPolynomialInProof_49 : LiftCondition_46)
    (tensorInProof : LiftCondition_23) (comapBound : SystemLeadCondition_6) (algebraicIndependentIdentity : LiftCondition_27) (algebraMapIff : LiftCondition_22)
    (liftCondition_236 : LiftCondition_94) (hXEqZero : LiftCondition_44) (langInProof_6 : LiftCondition_48)
    (hypersurfaceImpl : LiftCondition_28) (vojtaConstArithmetic : LiftDualConditionCondition_2) (cover : LiftDualConditionCondition_3)
    (expansionInProof_3 : LiftDualConditionCondition) (impArithmeticGt : DualConditionCondition) : ModelConditionCondition_4 := by
  intro G G' hJImpl logHeightInProof_12 hNV
  obtain ⟨good, hG'⟩ := hJImpl
  have hL := bGt G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have hJumpIdentity_19 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((hJumpIdentity_19 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, SizeCalculus.ModelCondition G^[99 ^ i] := fun i => logHeightInProof_12 _ (above i)
  have normedFieldEqNorm : ∀ i, MvPolynomialCardCondition_25 G^[99 ^ i] := fun i => hNV _ (above i)
  have hq2Impl := framesInProof_9 _ _ (lift 1 2 (by norm_num))
  have ht2Impl := framesInProof_10 _ _ (lift 1 2 (by norm_num))
  have hf3Impl := frames CharZeroCondition.finitePlaceUniv _ _ (lift 2 3 (by norm_num)) hq2Impl ht2Impl (normedFieldEqNorm 2)
  have hq3 := framesInProof_9 _ _ (lift 1 3 (by norm_num))
  have hPowGtIdentity := powGt_10 _ _ (lift 3 4 (by norm_num)) hq3 hf3Impl
  have hPowEqLeTrans_12 := tensorInProof valuationInProof.hzeroSingle _ _ (lift 4 5 (by norm_num)) hPowGtIdentity
    (maximalIdealEqLog _ _ (lift 1 4 (by norm_num))) (mvPolynomialInProof_49 _ _ (lift 1 4 (by norm_num)))
  have hGcdEqLeOfDvd := algebraicIndependentIdentity comapBound _ _ (lift 5 6 (by norm_num)) hPowEqLeTrans_12
  have hLiftIdentity_7 := langInProof_6 _ _ (lift 5 6 (by norm_num)) (hXEqZero _ _ (lift 4 5 (by norm_num)) (sz 4))
  have hr3Impl := sumBoundUniv _ _ (lift 2 3 (by norm_num)) (sz 2) hq2Impl
  have hLiftIdentity_12 := vojtaConstArithmetic _ _ (lift 3 4 (by norm_num)) (sz 3) hr3Impl hf3Impl
  have hValuationPolynomial := expansionInProof_3 PairForm.neIffCastNeZero PairForm.finrankIdentityFinitePlace _ _ (top 4 (by norm_num)) (sz 4)
    (liftCondition_220 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) hLiftIdentity_12
  exact ⟨frames CharZeroCondition.finitePlaceUniv _ _ (top 2 (by norm_num)) hq2Impl ht2Impl (normedFieldEqNorm 2), algebraicIndependentIdentity comapBound _ _ (top 5 (by norm_num)) hPowEqLeTrans_12,
    algebraMapIff _ _ (top 4 (by norm_num)) hPowGtIdentity, liftCondition_236 _ _ (top 5 (by norm_num)) (algebraMapIff _ _ (lift 4 5 (by norm_num)) hPowGtIdentity),
    hypersurfaceImpl _ _ (top 6 (by norm_num)) hLiftIdentity_7 hGcdEqLeOfDvd, impArithmeticGt DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin G' hValuationPolynomial⟩

end Arithmetic.Variants.LogDerivativeLemmas.EffectiveCaseTorsionCondition
