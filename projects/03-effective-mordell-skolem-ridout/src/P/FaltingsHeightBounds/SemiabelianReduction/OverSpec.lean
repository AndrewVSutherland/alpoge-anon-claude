import P.FaltingsHeightBounds.SemiabelianReduction.DualCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace liftToOver

open Limits

variable {K : Type} [Field K]

theorem toOverEqSpec_2 (A : AbelianVariety K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.functionField) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem genericPointIdentity_5 {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem genericPointIdentity_4 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply genericPointIdentity_5
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def toOverFunctionField {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem specEqToOver_2 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (toOverFunctionField p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [toOverFunctionField, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem commRingCatIdentity_2 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.functionField) ≫ toOverFunctionField p h =
      CommRingCat.ofHom (algebraMap K C.functionField) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← toOverEqSpec_2, ← toOverEqSpec_2, ← Category.assoc,
    specEqToOver_2, Category.assoc, Over.w p]

def functionFieldInProof_15 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.functionField →ₐ[K] C.functionField where
  toRingHom := (toOverFunctionField p h).hom
  commutes' r := congrArg (fun f => f.hom r) (commRingCatIdentity_2 p h)

theorem specEqToOver {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField) (hS : ∀ x, (toOverFunctionField p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.functionField)) ≫
      Spec.map (CommRingCat.ofHom ((toOverFunctionField p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← specEqToOver_2 p h]
  rfl

def overSpec_18 {A C : AbelianVariety K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField) (hS : ∀ x, (toOverFunctionField p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((toOverFunctionField p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, toOverEqSpec_2, ← Spec.map_comp]
      congr 1
      ext r
      exact (functionFieldInProof_15 p h).commutes r)

end liftToOver

theorem liftToOver : FilterConditionCondition_6 := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := liftToOver.genericPointIdentity_4 p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := liftToOver.genericPointIdentity_4 q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨liftToOver.functionFieldInProof_15 p hA, liftToOver.functionFieldInProof_15 q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (liftToOver.functionFieldInProof_15 p hA) ∪
    Set.range (liftToOver.functionFieldInProof_15 q hB))
  have hSA : ∀ x, (liftToOver.toOverFunctionField p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (liftToOver.toOverFunctionField q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := liftToOver.overSpec_18 p hA S hSA
  let b := liftToOver.overSpec_18 q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (liftToOver.toOverEqSpec_2 C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.functionField))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.functionField))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact liftToOver.specEqToOver p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact liftToOver.specEqToOver q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.functionField)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end Arithmetic.AbelianHeights.Semiabelian
