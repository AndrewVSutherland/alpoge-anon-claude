import Statements.TorsionConjecture
import P.EffectiveAbelianVarieties.UniformTorsionBounds.TorsionConjecture

namespace TorsionConjectureProof

open Module

theorem definitions_agree :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.TorsionPoints.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.TorsionPoints.IsCM ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.TorsionPoints.CMFieldProperties :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def rootArithmetic_4 {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def bombieriLangConjectureArithmetic {F : Type} [Field F] (A : _root_.AbelianSetting.AbelianVariety F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, bombieriLangConjectureArithmetic (rootArithmetic_4 A) = A) ∧
      ∀ A : _root_.AbelianSetting.AbelianVariety F, rootArithmetic_4 (bombieriLangConjectureArithmetic A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.AbelianSetting.Ground) [NumberField K] (A : _root_.AbelianSetting.AbelianVariety K),
  finrank ℚ K ≤ d → A.dimension ≤ g → _root_.TorsionPoints.TorsionCM (_root_.TorsionPoints.bound g d) A

theorem torsionConjectureIffClause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (bombieriLangConjectureArithmetic A), fun h g d K _ A => h g d K (rootArithmetic_4 A)⟩

theorem clauseInProof (h : _root_.TorsionPoints.UniformGaloisIsogenyBounds) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @TorsionPoints.cmFieldProperties)) :=
  and_congr torsionConjectureIffClause Iff.rfl

theorem theoremProved : TorsionConjecture.Statement :=
  iff.2 ⟨clauseInProof TorsionPoints.uniformGaloisIsogenyBounds, TorsionPoints.cmFieldProperties⟩

end TorsionConjectureProof
