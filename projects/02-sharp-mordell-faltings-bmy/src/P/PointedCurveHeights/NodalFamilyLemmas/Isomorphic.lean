import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace DerivationValuationCondition

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem isUnitIffAlgebraMap (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ IsUnitAt x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨hNeInProof, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ hNeInProof]

noncomputable def isomorphicImpl_2 (x : X) : X.presheaf.stalk x ≃+* localRing x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem isomorphicEqAlgebraMap (x : X) (a : X.presheaf.stalk x) :
    (isomorphicImpl_2 x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem isLocalHomInProof {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem algebraMapEqPresheaf (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem presheafIdentity_3 {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : comapAlgebraMap q₁ ∈ U) (h₂ : comapAlgebraMap q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem algebraMapIff_40 {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : comapAlgebraMap q = x)
    (hψ : ∀ (U : X.Opens) (hU : comapAlgebraMap q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    Value q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [Value, this]

theorem rangeEqIdeal : DerivationValuationCondition := by
  intro X _ L _ p
  have hvalImpl : ∀ f z, Value p f z ↔ ∃ a : X.presheaf.stalk (comapAlgebraMap p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := isomorphicImpl_2 (comapAlgebraMap p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [hvalImpl]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : localRing (comapAlgebraMap p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← isomorphicEqAlgebraMap, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← isomorphicEqAlgebraMap, RingEquiv.apply_symm_apply]
      rw [hf, ← isUnitIffAlgebraMap, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [hvalImpl]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, algebraMapEqPresheaf U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, algebraMapEqPresheaf U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := isLocalHomInProof σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := isLocalHomInProof σ
    have hptImpl : comapAlgebraMap (spec σ ≫ p) = comapAlgebraMap p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨hptImpl, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (comapAlgebraMap p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [algebraMapIff_40 (spec σ ≫ p) (comapAlgebraMap p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) hptImpl
      (fun U hU => (presheafIdentity_3 _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [hvalImpl]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end DerivationValuationCondition


theorem stalkClosedPointToInProof : FilterConditionCondition_2 := by
  exact fun _ _ => DerivationValuationCondition.rangeEqIdeal

end Arithmetic.SmoothCurve.NodalFamilyLemmas
