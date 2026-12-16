module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.IsNeronSubalgebraCondition
open CategoryTheory AlgebraicGeometry

private lemma toOverEqSpec {L : Type} [Field L] (A : AbelianVariety L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuativeCriterionExistence_2 : AbelianVarietyValuationSubring := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.functionField).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.functionField, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [toOverEqSpec, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end Arithmetic.AbelianHeights.Neron.IsNeronSubalgebraCondition
