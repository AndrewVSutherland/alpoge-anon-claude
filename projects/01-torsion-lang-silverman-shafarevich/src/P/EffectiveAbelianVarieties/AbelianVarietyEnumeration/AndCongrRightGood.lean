import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicCondition3
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.AbelianVariety
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.ValidSearch

namespace AbelianVarietyEnumeration

open NumberField IntermediateField GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties

theorem abelianVarietyIff {K : Ground} [NumberField K] {A : AbelianVariety K} {b : ℕ} {δ : 𝓞 K} :
    A.AlgebraicNumbersFixedClassesPadic b δ ↔ ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A.grpProper_3 :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => abelianVarietyIff_2.1 (h ((normIffAsIdeal E δ).1 u)), fun h u =>
    (AllData.isMaximalIdeal w).elim fun E => abelianVarietyIff_2.2 (h ⟨E.p, E.e, E.above⟩ ((normIffAsIdeal _ δ).2 u))⟩)

theorem abelianVarietyGrpProper_4 {L b} (h : AlgebraicNumbersNumberFieldCondition_3 L b) : NumberFieldFinrankCondition_238 L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : XIdentityGetCondition x A ↔ ExplicitAbelianVarieties.XIdentityGetCondition x A.grpProper_3 :=
    and_congr_right' (and_congr_right' abelianVarietyIff_3)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Algebraic) = 2 * ((δ : ℚ⟮α⟯) : Algebraic) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨abelianVariety A, abelianVarietyIff.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (abelianVarietyIff.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem impInProof_10 : PrimcodableAlgebraicCondition_2 := fun c => (ExplicitAbelianVarieties.impInProof_10 c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, abelianVarietyGrpProper_4 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => abelianVarietyGrpProper_4 (h.2 b)⟩

end AbelianVarietyEnumeration
