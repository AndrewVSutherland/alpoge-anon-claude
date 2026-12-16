import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



section
open CategoryTheory AlgebraicGeometry

theorem specEqScheme_4 (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem algebraMapEqPresheaf_4 (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem algebraMapField_4 {F : Type} [Field F] (C : SmoothCurve F) (x : C.Point) (a : F) :
    Value x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.valuationLtOne_4 trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (algebraMapEqPresheaf_4 C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (specEqScheme_4 (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.valuationLtOne_4 trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem specIdentity_32 {F : Type} [Field F] (C : SmoothCurve F) :
    specFunctionField C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, specFunctionField,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem algebraMapField_2 : ArithmeticSmoothCurveCondition_18 := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ localRing z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨specIdentity_32 C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, hRingHomEqBy⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (comapAlgebraMap x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (algebraMapField_4 C x a)
    exact e
  have hvan : ∀ g, VanishesAt x.valuationLtOne_4 g ↔ ∃ h : g ∈ localRing (comapAlgebraMap x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ localRing (comapAlgebraMap x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun hNeInProof => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((hRingHomEqBy ⟨_, hg⟩).1 hNeInProof) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((hRingHomEqBy ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, hvan]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : localRing (comapAlgebraMap x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ localRing (comapAlgebraMap x.1) := by simpa using add_mem h (hc a (comapAlgebraMap x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : localRing (comapAlgebraMap x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end Arithmetic.SmoothCurve.NodalFamilyLemmas
