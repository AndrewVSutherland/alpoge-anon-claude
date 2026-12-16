import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.AndCongrRightGood
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicCondition2
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.FieldExistsComputable

namespace AbelianVarietyEnumeration

open NumberField IntermediateField GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties

theorem abelianVarietyGrpProper_2 {L b} (h : AlgebraicNumbersNumberFieldCondition_2 L b) : NumberFieldFinrankCondition_197 L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : XIdentityGetCondition x A ↔ ExplicitAbelianVarieties.XIdentityGetCondition x A.grpProper_3 :=
    and_congr_right' (and_congr_right' abelianVarietyIff_3)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨abelianVariety A, abelianVarietyIff.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (abelianVarietyIff.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem fieldExistsComputable : PrimcodableAlgebraicCondition := ⟨ExplicitAbelianVarieties.fieldExistsComputable.1, fun c =>
  (ExplicitAbelianVarieties.fieldExistsComputable.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, abelianVarietyGrpProper_2 h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => abelianVarietyGrpProper_2 (h.2 b)⟩⟩

end AbelianVarietyEnumeration
