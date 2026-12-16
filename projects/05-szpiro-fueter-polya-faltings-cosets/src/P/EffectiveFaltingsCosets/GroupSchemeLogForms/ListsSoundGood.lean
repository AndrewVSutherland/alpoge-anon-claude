import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition
import P.ExplicitAbelianVarieties.SearchProcedure.AbelianVariety2
import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst

namespace AbelianSetting

open NumberField

theorem listsSoundGood : GroundNumberFieldCondition_10 := by
  intro K _ A
  obtain ⟨uniformMordellCountSharpEqRoot, lists⟩ := soundGood
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, dimKer⟩ := uniformMordellCountSharpEqRoot.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (dimKer A).2.2.1.toFinset
  have good : A.AlgebraicNumbersFixedClassesPadic A.dimension δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, coneInProof_13⟩ :=
    (((lists _ _).1 Arithmetic.VojtaEffective.vojtaConstInProof_4).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := coneInProof_13
  exact ⟨_, ⟨c⟩⟩

end AbelianSetting
