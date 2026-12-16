import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety3
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.GroundBasisCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.NumberFieldBasisCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldExistsComputable

namespace AbelianVarietyEncoding

open CategoryTheory MonObj NumberField Module GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties ExplicitAbelianVarieties.AbelianVarietyEnumeration

theorem valuationComputable [Primcodable Algebraic] (add : Computable₂ fun a b : Algebraic => a + b)
    (mul : Computable₂ fun a b : Algebraic => a * b) : (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ∃ L, Computable L ∧ NumberFieldFinrankCondition_98 L b) ∧
      (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ L, Computable L ∧ ∀ b, NumberFieldFinrankCondition_98 L b) :=
  (fieldExistsComputable_2 ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right abelianVarietyAndCongrRight)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => abelianVarietyAndCongrRight (l b)

variable {K : Ground} {A B : AbelianVariety K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsFormImpl n}

theorem isomorphicInProof_3 (f : A.toGrp ≅ B.toGrp) : IsomorphicImpl A.grpProper_3 B.grpProper_3 :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem XIdentityGetCondition.subInProof_8 (h : XIdentityGetCondition (encodableEncode β) x A) : ExplicitAbelianVarieties.XIdentityGetCondition (x.subInProof_8 β) A.grpProper_3 := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (abelianVarietyIff_3.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem tableOfBasisGt (h : NumberFieldBasisCondition_2) {e C} (algebraicIndependentIdentity : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) :
    GroundBasisCondition_2 fun T δ b => explicitConstantsForm_3 T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic)) = encodableEncode β := funext fun v => by
    rw [encodableEncode, Basis.equivFun_symm_apply]
  have e₂ : encodableEncode β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C algebraicIndependentIdentity K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := abelianVarietyIff_4 (fun x hx => (sound x hx).imp fun _ => And.imp_right .impImpRight)
    fun A k => (complete A k).imp fun _ => And.imp_right .impImpRight
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .impImpRight (k.subInProof_8.originPoints (isomorphicInProof_3 f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.subInProof_8 k.2.subInProof_8 (isomorphicInProof_3 (.refl _))⟩⟩

end AbelianVarietyEncoding
