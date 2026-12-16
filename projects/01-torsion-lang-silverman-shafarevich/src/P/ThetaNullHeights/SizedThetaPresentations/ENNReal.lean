module

public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.HGGIndepHspanHsize
public import P.ThetaNullHeights.SizedThetaPresentations.ComputableConst
public import P.ThetaNullHeights.SizedThetaPresentations.RangeSingleLeSum
public import P.ThetaNullHeights.SiegelMatrices.Restrict
public import P.ThetaNullHeights.SizedThetaPresentations.HGGHpres
public import P.EffectiveFunctionFields.DivisorialForms.SizedLevel
public import P.EffectiveFunctionFields.DivisorialForms.SubfieldSubfield
public import P.EffectiveFunctionFields.DivisorialForms.HgoodValuationCondition
public import P.EffectiveFunctionFields.DivisorialForms.HgoodLevel
public import P.ThetaNullHeights.SizedThetaPresentations.RootSharpMordellConjecture
public import P.ThetaNullHeights.SizedThetaPresentations.ExplicitInequalities
public import P.ThetaNullHeights.SizedThetaPresentations.RootSharpMordellConjecture2
public import P.ThetaNullHeights.GradedReductionModels.HgoodHrank2
public import P.ThetaIntegralModels.SiegelModularForms.LevelSlope
public import P.ThetaIntegralModels.SiegelModularForms.Computable
public import P.ThetaIntegralModels.SiegelModularForms.FEqZero2
public import P.ThetaIntegralModels.KrullDimension.PrimrecNatMul
public import P.ThetaNullHeights.SizedThetaPresentations.ToCompComputable

@[expose] public section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

theorem dualGt : SpecialLinearGroupData.LevelSlopeCondition (fun g => 4 * dualInProof_12 g) arithmeticAbelianHeights_13 := by
  intro g
  have hpos : 0 < dualInProof_12 g := by unfold dualInProof_12 factorialInProof_51; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : dualInProof_12 g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact fEqZero_11 (valuePosFactorial hM h4 hle) d F hF h

def dualInProof_17 (g : ℕ) : ℕ := dualInProof_53 g * (4 * dualInProof_12 g * (4 * dualInProof_12 (g + 1)))

def eNNReal_5 (g M : ℕ) : ℕ := jumpRange (SpecialLinearGroupData.rangeSlope arithmeticAbelianHeights_13) (g + M)

theorem eNNRealGt (size : ∀ G G', ClosedConditionDimCondition 3 G G' → SizeCalculus.ModelCondition G') (hn : SizeCalculus.LiftSpanCondition_2) :
    ConeCondition_14 dualInProof_17 eNNReal_5 eNNReal_5 (fun g M _ => 2 * eNNReal_5 g M) ∧
      Computable (jumpRange (SpecialLinearGroupData.rangeSlope arithmeticAbelianHeights_13)) :=
  (rangeSingleLeSum (hGGIndepHspanHsize size hn Arithmetic.MatrixConditionSubmonoidSingleData.computableConst) Arithmetic.MatrixConditionSubmonoidSingleData.computableConst subfieldSubfield hgoodValuationCondition hgoodMono rootSharpMordellConjecture_2
    hgoodLevel explicitInequalities_7 rootSharpMordellConjecture_5 hgoodHrank restrictImpl_2 hGGHpres dualInProof_53 _ _ unfoldDvdLe
    (SpecialLinearGroupData.levelSlope dualGt)).imp_right
      fun h => h SpecialLinearGroupData.computableInProof_36

theorem computableInProof_41 : Computable dualInProof_17 :=
  Primrec.nat_mul.to_comp.comp computableInProof_39 (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computableDual)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computableDual.comp Computable.succ)))

theorem sizeComputable (size : ∀ G G', ClosedConditionDimCondition 3 G G' → SizeCalculus.ModelCondition G') (hn : SizeCalculus.LiftSpanCondition_2) :
    ComputableConeConditionCondition := by
  obtain ⟨h, hc⟩ := eNNRealGt size hn
  have hb : Computable₂ eNNReal_5 := hc.comp Primrec.nat_add.to_comp
  exact ⟨dualInProof_17, eNNReal_5, eNNReal_5, fun g M _ => 2 * eNNReal_5 g M, computableInProof_41,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem fourPosAlgGt : ConeCondition_4 dualInProof_53 := fun g hg =>
  ⟨by unfold dualInProof_53; omega, fun M hM hdvd =>
    (dualInProof_72 g hg M hM
      ((by unfold dualInProof_53; omega : dualInProof_12 g ≤ dualInProof_53 g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
