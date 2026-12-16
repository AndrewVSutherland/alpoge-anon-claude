module
public import P.FaltingsHeightBounds.NeronModels.IsLocalRingClosedPoint

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry

private lemma toOverEqSpec {L : Type} [Field L] (A : AbelianVariety L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuativeCriterionExistence : IsProperValuationSubringCondition := by
  intro L R _ _ _ _ _ _ _ _ A 𝒩 hP O hO
  have hV : ValuativeCriterion.Existence 𝒩.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) 𝒩.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : R →+* O := ((algebraMap L A.functionField).comp (algebraMap R L)).codRestrict O hO
  let Q : ValuativeCommSq 𝒩.hom :=
    { R := O, K := A.functionField, i₁ := A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic,
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, toOverEqSpec]
        simp only [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨l⟩ := (hV Q).exists_lift
  obtain ⟨z, hz⟩ := IsNeronSubalgebraCondition.isLocalRingClosedPoint L R A 𝒩 O O.subtype l.l l.fac_left
  exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end Arithmetic.AbelianHeights.Neron
