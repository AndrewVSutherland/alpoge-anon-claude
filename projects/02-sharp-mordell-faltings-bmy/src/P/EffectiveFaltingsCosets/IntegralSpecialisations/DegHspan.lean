import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.DegHspan2
import P.EffectiveVojtaInequality.VojtaBoundAssembly.JumpVojtaConst

namespace Arithmetic.AckermannBounds.GeneratedCotangentImpl

open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.GeneratedCotangent

private theorem arithmeticIdentity_20 (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    Arithmetic.V.EffectiveForm.jump^[m] (Arithmetic.V.EffectiveForm.jump^[n] H) b = Arithmetic.V.EffectiveForm.jump^[m + n] H b :=
  congrFun (Function.iterate_add_apply Arithmetic.V.EffectiveForm.jump m n H).symm b

private theorem effectiveFormValuationCondition : ValuationCondition (baseBound E.constantZero blockSize) :=
  (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1

private theorem arithmeticEffectiveForm_55 {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, Arithmetic.V.EffectiveForm.jump^[3 + n] (baseBound E.constantZero blockSize) b ≤ G' b) :
    SizeCalculus.ModelCondition G' :=
  liftConditionHmonoHG (Arithmetic.V.EffectiveForm.jump^[n] (baseBound E.constantZero blockSize)) G' ⟨effectiveFormValuationCondition.valuationConditionEffectiveForm n, fun b => (arithmeticIdentity_20 3 n _ b).trans_le (h b)⟩

theorem vojtaConstInProof_2 : ChainLiftValidData vojtaConst SizeCalculus.ModelCondition :=
  fun G' h => arithmeticEffectiveForm_55 (n := 4) G' h

private theorem liftArithmetic_2 (G' : ℕ → ℕ) (h : ∀ b, vojtaConst b ≤ G' b) :
    Lift (Arithmetic.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) G' :=
  ClosedConditionDimCondition.lift (i := 0) ⟨effectiveFormValuationCondition.valuationConditionEffectiveForm 6, fun b => (arithmeticIdentity_20 (0 + 1) 6 _ b).trans_le (h b)⟩

theorem vojtaConstInProof_6 : ChainLiftValidData vojtaConst Field.FamGenCondition :=
  fun G' h => Field.liftCondition_2 _ G' (liftArithmetic_2 G' h) (arithmeticEffectiveForm_55 (n := 3) _ fun b => le_of_eq rfl)

theorem vojtaConstInProof_5 : ChainLiftValidData vojtaConst Field.FamAlgOfSizeCondition :=
  fun G' h => Field.liftCondition_5 _ G' (liftArithmetic_2 G' h) (arithmeticEffectiveForm_55 (n := 3) _ fun b => le_of_eq rfl)

theorem vojtaConstArithmetic_3 : ClosedConditionDimCondition 4 vojtaConst (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) :=
  ⟨valuationConditionVojtaConst, fun _ => le_rfl⟩

theorem arithmeticEffectiveForm_36 :
    NumberFieldMvPolynomialCondition_79 (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  arithmeticEffectiveForm_27 vojtaConstArithmetic_3 vojtaConstInProof_2 Field.ringHomKer
    Field.aevalIff_11 (Field.hzeroDerivation DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin)
    vojtaConstInProof_6 vojtaConstInProof_5 Arithmetic.VojtaEffective.vojtaConstInProof

theorem corollariesLogCotangent_3 : NumberFieldMvPolynomialCondition_22 (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  arithmeticEffectiveForm_22 (G' := Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) vojtaConstArithmetic_3 vojtaConstInProof_2
    Field.aevalIff_11 Arithmetic.VojtaEffective.vojtaConstInProof

theorem computableArithmetic_4 :
    Computable (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst) ∧ Computable₂ (atSum (Arithmetic.V.EffectiveForm.jump^[4] vojtaConst)) :=
  ⟨computableArithmetic_2 computableConst Arithmetic.VojtaEffective.computableVojtaConst.1 4,
    computableArithmetic_3 (computableArithmetic_2 computableConst Arithmetic.VojtaEffective.computableVojtaConst.1 4)⟩

theorem degHspan_3 : NumberFieldMvPolynomialCondition_64 :=
  degHspan_2 _ _ arithmeticEffectiveForm_36

theorem degHspan_5 : NumberFieldMvPolynomialCondition_69 :=
  degHspan _ corollariesLogCotangent_3

end Arithmetic.AckermannBounds.GeneratedCotangentImpl
