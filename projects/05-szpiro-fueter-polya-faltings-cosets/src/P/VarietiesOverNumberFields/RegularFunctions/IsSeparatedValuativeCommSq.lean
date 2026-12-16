module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Variety

namespace ValuationSubringDominatesCondition

variable {k : Type} [Field k] {V : Variety k}

private lemma isSeparatedInProof (V : Variety k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def presheafStalk_5 (O : ValuationSubring V.K) (x : V.X)
    (h : DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma isLocalHomPresheafStalk (O : ValuationSubring V.K) (x : V.X)
    (h : DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (presheafStalk_5 O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (presheafStalk_5 O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def specCommRingCat_4 (O : ValuationSubring V.K) (x : V.X)
    (h : DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (presheafStalk_5 O x h)) ≫ V.X.fromSpecStalk x

private lemma closedPointEqX (O : ValuationSubring V.K) (x : V.X)
    (h : DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    specCommRingCat_4 O x h (closedPoint (CommRingCat.of O)) = x := by
  have := isLocalHomPresheafStalk O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (presheafStalk_5 O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma specEqFromSpecStalk_2 (O : ValuationSubring V.K) (x : V.X)
    (h : DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ specCommRingCat_4 O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [specCommRingCat_4, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end ValuationSubringDominatesCondition

open ValuationSubringDominatesCondition in
theorem isSeparatedValuativeCommSq : ValuationSubringDominatesCondition := by
  intro k _ V O x y hx hy
  have := isSeparatedInProof V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := specCommRingCat_4 O x hx, fac_left := specEqFromSpecStalk_2 O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := specCommRingCat_4 O y hy, fac_left := specEqFromSpecStalk_2 O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : specCommRingCat_4 O x hx = specCommRingCat_4 O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← closedPointEqX O x hx, ← closedPointEqX O y hy, hl]

end Arithmetic.CompleteVarieties
