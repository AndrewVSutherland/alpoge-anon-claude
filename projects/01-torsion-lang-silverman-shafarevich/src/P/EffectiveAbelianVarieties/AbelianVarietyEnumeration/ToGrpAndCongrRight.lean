import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.TotalDegreeEqZero
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.FieldExistsComputable2

namespace AbelianVarietyEnumeration

open CategoryTheory NumberField IntermediateField GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties

theorem isomorphicInProof_3 {K : Ground} {A B : AbelianVariety K} (f : A.toGrp ≅ B.toGrp) :
    IsomorphicImpl A.grpProper_3 B.grpProper_3 :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem abelianVarietyAndCongrRight {L b} (h : AlgebraicNumbersNumberFieldCondition L b) : NumberFieldFinrankCondition_98 L b := by
  refine ⟨abelianVarietyGrpProper_2 h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : XIdentityGetCondition x A ↔ ExplicitAbelianVarieties.XIdentityGetCondition x A.grpProper_3 :=
    and_congr_right' (and_congr_right' abelianVarietyIff_3)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (isomorphicInProof_3 f)⟩

theorem impInProof_18 (h : ExplicitAbelianVarieties.PrimcodableAlgebraicCondition_3) : PrimcodableAlgebraicCondition_3 := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, abelianVarietyAndCongrRight h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => abelianVarietyAndCongrRight (h.2 b)⟩

end AbelianVarietyEnumeration
