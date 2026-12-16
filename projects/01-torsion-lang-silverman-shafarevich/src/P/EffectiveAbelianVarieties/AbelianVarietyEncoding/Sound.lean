import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableOfBasisGt
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Sound2
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.PartMemSomeGt
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.AbelianVariety
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableInt3
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.NumberFieldBasisCondition2
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GoodModel

namespace AbelianSetting

open CategoryTheory NumberField Module ExplicitAbelianVarieties ExplicitAbelianVarieties.AbelianVarietyEnumeration
open AbelianVarietyEncoding (factorialRange_3)

def CMFieldPropertiesRangeSumCondition : Prop := AbelianVarietyFactsAndExamples ∧ ∀ e C, (IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → CharZeroIntermediateFieldCondition_2 (rangeSum e C) ∧
  TorsionImpl (torsionBoundImpl e C) ∧ CountImpl (factorialRange_3 e C) ∧ GroundBasisCondition (fun T => explicitConstantsForm_4 T e C) Exists ∧
    GroundBasisCondition (fun T δ => explicitConstantsForm_3 T δ e C) ExistsUnique) ∧ (GroundBasisCondition (fun T => explicitConstantsForm_4 T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (rangeSum e C) ∧ Computable₂ (torsionBoundImpl e C) ∧ Computable₂ (factorialRange_3 e C))

variable {K : Ground} {A : AbelianVariety K} {b m : ℕ}

abbrev AbelianVariety.abelianVariety_4 {F : Type} [Field F] (A : AbelianVariety F) : AbelianVarietyEncoding.AbelianVariety F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev finitePresentationInProof (A : AbelianVarietyEncoding.AbelianVariety K) : AbelianVariety K := ⟨A.toGrp, A.proper, A.integral⟩

theorem abelianVarietyIff_3 {o : Fin m → _} {Z} : A.SmulBoxSpanDisjointUnionRightData o Z ↔ A.abelianVariety_4.SmulBoxSpanDisjointUnionRightData o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem abelianVarietyIff_2 {w} : A.MvPolynomialSubtypeCondition w ↔ A.abelianVariety_4.MvPolynomialSubtypeCondition w :=
  (AbelianVarietyEncoding.abelianVarietyIff_2.trans (goodModel K A.abelianVariety_4.grpProper_3 w)).symm

theorem abelianVarietyIff {δ} : A.AlgebraicNumbersFixedClassesPadic b δ ↔ A.abelianVariety_4.AlgebraicNumbersFixedClassesPadic b δ :=
  and_congr_right' (forall₂_congr fun _ _ => abelianVarietyIff_2)

theorem abelianVarietyFactsAndExamples : AbelianVarietyFactsAndExamples := by
  obtain ⟨h₁, h₂⟩ := AbelianVarietyEncoding.abelianVarietyFactsAndExamples
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => AbelianVarietyEncoding.topologicalKrullDimEqN A.abelianVariety_4,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.abelianVariety_4
    exact ⟨AbelianVarietyEncoding.topologicalKrullDimIdentity A.abelianVariety_4, fun _ => abelianVarietyIff_2, a.subset fun w => mt abelianVarietyIff_2.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.abelianVariety_4).1 m o Z (abelianVarietyIff_3.1 h) (abelianVarietyIff_3.1 k), fun ⟨f⟩ =>
        abelianVarietyIff_3.2 (AbelianVarietyEncoding.grpForget (A := B.abelianVariety_4) (B := A.abelianVariety_4) f.symm (abelianVarietyIff_3.1 h))⟩,
      fun b δ f k => abelianVarietyIff.2 ((c B.abelianVariety_4).2 b δ f (abelianVarietyIff.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, finitePresentationInProof A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, finitePresentationInProof A, d, w, mt abelianVarietyIff_2.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, finitePresentationInProof A, h⟩

theorem sound (e C) : GroundBasisCondition (fun T => explicitConstantsForm_4 T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic)) = encodableEncode β := funext fun v => by
    rw [encodableEncode, Basis.equivFun_symm_apply]
  have e₂ : encodableEncode β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := tableInt_3 e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨finitePresentationInProof (AbelianVarietyEncoding.abelianVariety A), abelianVarietyIff.2
    (AbelianVarietyEncoding.abelianVarietyIff.2 k.1), abelianVarietyIff_3.2 (AbelianVarietyEncoding.XIdentityGetCondition.impImpRight k.2)⟩, fun _ _ => trivial⟩

theorem soundGood : CMFieldPropertiesRangeSumCondition := by
  refine ⟨abelianVarietyFactsAndExamples, fun e C => ⟨fun h => ?_, sound e C, (AbelianVarietyEncoding.soundGood.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (AbelianVarietyEncoding.soundGood.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.abelianVariety_4 S σ Λ k fun w hw => abelianVarietyIff_2.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.abelianVariety_4, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map finitePresentationInProof, (l.length_map _).trans_le hl, fun A good =>
      (k A.abelianVariety_4 (abelianVarietyIff.1 good)).elim fun B k => ⟨finitePresentationInProof B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := AbelianVarietyEncoding.partMemSomeGt h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.abelianVariety_4).1 (abelianVarietyIff.1 good)).imp fun _ => And.imp_right abelianVarietyIff_3.2⟩
  · obtain ⟨p, q⟩ := AbelianVarietyEncoding.tableOfBasisGt tableInt_2 h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨finitePresentationInProof A, abelianVarietyIff.2 ((p x hx).2 A k).1, abelianVarietyIff_3.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' abelianVarietyIff_3).2 (q A.abelianVariety_4 (abelianVarietyIff.1 good))⟩

end AbelianSetting
