import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F}

noncomputable abbrev schemeInProof_12 (A : IrredInlCondition K) : Scheme.{0} :=
  pullback A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof))

instance : IsIntegral (schemeInProof_12 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def additiveOfMul_2 (x : overSpec_4 a ⟶ A.X) : AdditiveOverSpecCarrier_2 A a := Additive.ofMul x

theorem ringHomEqAlgebraMap_2 (K : intermediateFieldAlgebraicClosure_2) :
    (RingHom.id algebraicClosureInProof).comp (algebraMap K algebraicClosureInProof) = algebraMap K algebraicClosureInProof := rfl

noncomputable def pointFractionRing (e : algebraicClosureInProof →+* Ω) (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (P : AdditiveOverSpecCarrier_2 A a) :
    Spec (.of Ω) ⟶ schemeInProof_12 A :=
  pullback.lift P.specInProof_2 (specInProof_4 e) (by
    rw [specIdentity_8, specIdentity_4, ha])

@[reassoc] theorem pullbackEqSpec (e : algebraicClosureInProof →+* Ω) (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (P : AdditiveOverSpecCarrier_2 A a) :
    pointFractionRing e ha P ≫ pullback.fst _ _ = P.specInProof_2 := pullback.lift_fst _ _ _

@[reassoc] theorem pullbackEqSpec_2 (e : algebraicClosureInProof →+* Ω) (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (P : AdditiveOverSpecCarrier_2 A a) :
    pointFractionRing e ha P ≫ pullback.snd _ _ = specInProof_4 e := pullback.lift_snd _ _ _

theorem specIdentity_12 (R : Type) [CommRing R] : specInProof_4 (RingHom.id R) = 𝟙 _ := by
  simp [specInProof_4]

variable {φ φ' : AlgebraMapCarrier A →+ AlgebraMapCarrier B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraicClosureInProof))

noncomputable def overSpecOver {e : algebraicClosureInProof →+* Ω} (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specInProof_4 e) :
    overSpec_4 a ⟶ Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specInProof_4 a
    rw [reassoc_of% hs, specIdentity_4, ha])

end Add

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F}

theorem fEqG_32 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of algebraicClosureInProof))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of algebraicClosureInProof) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def overHomMk_2 (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = specInProof_4 a) : AdditiveOverSpecCarrier_2 A a :=
  additiveOfMul_2 (Over.homMk m h)

theorem fEqG_14 {f g : schemeInProof_12 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : AlgebraMapCarrier A,
      pointFractionRing (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K) P ≫ f = pointFractionRing
      (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K) P ≫ g) : f = g := by
  refine fEqG_32 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = pointFractionRing (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K)
    (overHomMk_2 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [pullbackEqSpec]; rfl) (by rw [pullbackEqSpec_2, specIdentity_12, hs])
  rw [e]
  exact H _

variable {φ φ' : AlgebraMapCarrier A →+ AlgebraMapCarrier B}

noncomputable def schemeInProof_13 (h : PullbackSpecCondition φ) : schemeInProof_12 A ⟶ B.X.left := h.choose

@[reassoc] theorem schemeEqPullback (h : PullbackSpecCondition φ) :
    schemeInProof_13 h ≫ B.X.hom = pullback.snd _ _ ≫ specInProof_4 (algebraMap F algebraicClosureInProof) :=
      h.choose_spec.1

theorem ringHomEqSpec (h : PullbackSpecCondition φ) (P : AlgebraMapCarrier A) :
    pointFractionRing (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K) P ≫ schemeInProof_13 h =
    (φ P).specInProof_2 :=
  (h.choose_spec.2 P _ (pullbackEqSpec _ _ _) (by rw [pullbackEqSpec_2, specIdentity_12])).symm

noncomputable def schemeCategory (h : PullbackSpecCondition φ) (e : algebraicClosureInProof →+* Ω)
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) (P : AdditiveOverSpecCarrier_2 A a) : AdditiveOverSpecCarrier_2 B b :=
  overHomMk_2 (pointFractionRing e ha P ≫ schemeInProof_13 h) (by
    rw [Category.assoc, schemeEqPullback, pullbackEqSpec_2_assoc, specIdentity_4,
      hb])

theorem schemeCategoryIdentity_2 (h : PullbackSpecCondition φ) (P : AlgebraMapCarrier A) :
    schemeCategory h (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K)
    (ringHomEqAlgebraMap_2 F) P = φ P :=
  AdditiveOverSpecCarrier_2.ext (ringHomEqSpec h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraicClosureInProof))

noncomputable def overSpec_19 (h : PullbackSpecCondition φ)
    (x : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X) :
    Over.mk (t ≫ specInProof_4 (algebraMap F algebraicClosureInProof)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ schemeInProof_13 h) ((Category.assoc _ _ _).trans (by
    rw [schemeEqPullback, pullback.lift_snd_assoc]; rfl))

theorem overSpecEqSchemeCategory (h : PullbackSpecCondition φ) {e : algebraicClosureInProof →+* Ω}
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specInProof_4 e)
    (x : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X) :
    overSpecOver t hb s hs ≫ overSpec_19 t h x =
      (schemeCategory h e ha hb (additiveOfMul_2 (overSpecOver t ha s hs ≫ x))).overSpec_3 := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ schemeInProof_13 h = pointFractionRing _ _ _ ≫ schemeInProof_13 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullbackEqSpec]; rfl
  · rw [Category.assoc, pullback.lift_snd, pullbackEqSpec_2, hs]

theorem overSpecIdentity_6 [LocallyOfFiniteType t] [IsReduced T] (h : PullbackSpecCondition φ)
    (x y : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X) :
    overSpec_19 t h (x * y) = overSpec_19 t h x * overSpec_19 t h y := by
  apply Over.OverMorphism.ext
  refine fEqG_32 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specInProof_4 (RingHom.id algebraicClosureInProof) := by rw [hs, specIdentity_12]
  have k : overSpecOver t (ringHomEqAlgebraMap_2 F) s hs' ≫ overSpec_19 t h (x * y) =
      overSpecOver t (ringHomEqAlgebraMap_2 F) s hs' ≫
        (overSpec_19 t h x * overSpec_19 t h y) := by
    rw [MonObj.comp_mul, overSpecEqSchemeCategory t h (ringHomEqAlgebraMap_2 K),
      overSpecEqSchemeCategory t h (ringHomEqAlgebraMap_2 K),
      overSpecEqSchemeCategory t h (ringHomEqAlgebraMap_2 K), schemeCategoryIdentity_2,
        schemeCategoryIdentity_2, schemeCategoryIdentity_2, MonObj.comp_mul]
    exact congrArg AdditiveOverSpecCarrier_2.overSpec_3 (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem schemeCategoryIdentity (h : PullbackSpecCondition φ) (e : algebraicClosureInProof →+* Ω)
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) (P Q : AdditiveOverSpecCarrier_2 A a) :
    schemeCategory h e ha hb (P + Q) = schemeCategory h e ha hb P + schemeCategory h e ha hb Q := by
  let u : schemeInProof_12 A ⟶ Spec (.of algebraicClosureInProof) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of algebraicClosureInProof) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (schemeInProof_12 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (pointFractionRing e ha P) (pointFractionRing e ha Q)
    ((pullbackEqSpec_2 _ _ _).trans (pullbackEqSpec_2 _ _ _).symm)
  have hs : s ≫ t = specInProof_4 e := (pullback.lift_fst_assoc _ _ _ _).trans (pullbackEqSpec_2 _ _ _)
  have hx : overSpecOver t ha s hs ≫ x = P.overSpec_3 :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullbackEqSpec _ _ _))
  have hy : overSpecOver t ha s hs ≫ y = Q.overSpec_3 :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (pullbackEqSpec _ _ _))
  have k := congrArg (overSpecOver t hb s hs ≫ ·) (overSpecIdentity_6 t h x y)
  simp only [MonObj.comp_mul, overSpecEqSchemeCategory t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def haveIIsDomain (h : PullbackSpecCondition φ) (e : algebraicClosureInProof →+* Ω)
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) : AdditiveOverSpecCarrier_2 A a →+ AdditiveOverSpecCarrier_2 B b :=
  AddMonoidHom.mk' (schemeCategory h e ha hb) (schemeCategoryIdentity h e ha hb)

theorem hbEqHa (h : PullbackSpecCondition φ) {e : algebraicClosureInProof →+* Ω}
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : algebraicClosureInProof →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K algebraicClosureInProof) = a') (hbImpl : e'.comp (algebraMap F algebraicClosureInProof) = b')
      (P : AdditiveOverSpecCarrier_2 A a) :
    AdditiveOverSpecCarrier_2.toFunAdditive B ψ hb' (haveIIsDomain h e ha hb P) = haveIIsDomain h e' ha'' hbImpl
      (AdditiveOverSpecCarrier_2.toFunAdditive A ψ ha' P) := by
  apply AdditiveOverSpecCarrier_2.ext
  change specInProof_4 ψ ≫ pointFractionRing _ _ _ ≫ schemeInProof_13 h = pointFractionRing _ _ _ ≫ schemeInProof_13 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullbackEqSpec, pullbackEqSpec]; rfl
  · rw [Category.assoc, pullbackEqSpec_2, pullbackEqSpec_2, specIdentity_4, he]

theorem explicitBoundsAbelianVarietyEq (h : PullbackSpecCondition φ) {e : algebraicClosureInProof →+* Ω}
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a)
    (hb : e.comp (algebraMap F algebraicClosureInProof) = b) (P : AlgebraMapCarrier A) :
    haveIIsDomain h e ha hb (AdditiveOverSpecCarrier_2.toFunAdditive A e ha P) = AdditiveOverSpecCarrier_2.toFunAdditive B e hb (φ P) := by
  rw [← schemeCategoryIdentity_2 h P]
  exact (hbEqHa h (ringHomEqAlgebraMap_2 K) (ringHomEqAlgebraMap_2 F) e ha hb
    rfl ha hb P).symm

noncomputable def schemeInProof_18 (A : IrredInlCondition K) (g : algebraicClosureInProof_2 K) :
    schemeInProof_12 A ⟶ schemeInProof_12 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specInProof_4
    (g.1 : algebraicClosureInProof →+* algebraicClosureInProof)) (by
    rw [Category.assoc, specIdentity_4, algebraMapIdentity_251, pullback.condition])

theorem schemeEqHa (g : algebraicClosureInProof_2 K) {e e' : algebraicClosureInProof →+* Ω}
    (he : e.comp (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) = e')
    (ha : e.comp (algebraMap K algebraicClosureInProof) = a) (ha' : e'.comp (algebraMap K algebraicClosureInProof) = a)
      (P : AdditiveOverSpecCarrier_2 A a) :
    pointFractionRing e ha P ≫ schemeInProof_18 A g = pointFractionRing e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [schemeInProof_18, Category.assoc, pullback.lift_fst, pullbackEqSpec, pullbackEqSpec]
  · rw [schemeInProof_18, Category.assoc, pullback.lift_snd, pullbackEqSpec_2_assoc, pullbackEqSpec_2,
      specIdentity_4, he]

theorem ringHomEqSpec_2 (h : PullbackSpecCondition φ) {g : algebraicClosureInProof_2 K} {g' : algebraicClosureInProof_2 F}
    (hg : g.1 = g'.1) (P : AlgebraMapCarrier A) :
    pointFractionRing (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K)
      (g • P) ≫ schemeInProof_18 A g ≫ schemeInProof_13 h = (g' • φ P).specInProof_2 := by
  rw [← Category.assoc, schemeEqHa g (e' :=
    g.1) rfl (ringHomEqAlgebraMap_2 K) (algebraMapIdentity_251 g)]
  exact congrArg AdditiveOverSpecCarrier_2.specInProof_2 ((explicitBoundsAbelianVarietyEq h (algebraMapIdentity_251 g)
    (hg ▸ algebraMapIdentity_251 g') P).trans (by
    apply AdditiveOverSpecCarrier_2.ext
    change specInProof_4 _ ≫ _ = specInProof_4 _ ≫ _
    rw [hg]))

theorem schemeEqPullback_2 (h : PullbackSpecCondition φ) {g : algebraicClosureInProof_2 K}
    {g' : algebraicClosureInProof_2 F} (hg : g.1 = g'.1) :
    (schemeInProof_18 A g ≫ schemeInProof_13 h) ≫ B.X.hom = pullback.snd _ _ ≫ specInProof_4
      (algebraMap F algebraicClosureInProof) := by
  rw [Category.assoc, schemeEqPullback, schemeInProof_18, pullback.lift_snd_assoc,
    Category.assoc, specIdentity_4, hg,
    algebraMapIdentity_251]

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : intermediateFieldAlgebraicClosure_2}

theorem isReducedTensorProduct_3 (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L algebraicClosureInProof) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specInProof_4 (algebraMap K algebraicClosureInProof)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReducedTensorProduct_3 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L algebraicClosureInProof).hom

instance : Flat (specInProof_4 (algebraMap K algebraicClosureInProof)) := inferInstance

instance : Surjective (specInProof_4 (algebraMap K algebraicClosureInProof)) := inferInstance

theorem algebraicClosureIdentity_9 {Ω : Type} [Field Ω] {e e' : algebraicClosureInProof →+* Ω}
    (h : e.comp (algebraMap K algebraicClosureInProof) = e'.comp (algebraMap K algebraicClosureInProof)) :
    ∃ g : algebraicClosureInProof_2 K, e.comp (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) = e' := by
  let _ : Algebra algebraicClosureInProof Ω := e.toAlgebra
  let φ : algebraicClosureInProof →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' algebraicClosureInProof).toRingEquiv, fun z hz =>
    (φ.restrictNormal' algebraicClosureInProof).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes algebraicClosureInProof x⟩

variable {A B : IrredInlCondition K} {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B}

theorem schemeIdentity_14 (h : AlgSmulAlgebraicClosurePullbackData φ) (g : algebraicClosureInProof_2 K) :
    schemeInProof_18 A g ≫ schemeInProof_13 h.alg = schemeInProof_13 h.alg :=
  fEqG_14 ((schemeEqPullback_2 h.alg rfl).trans
    (schemeEqPullback h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, ringHomEqSpec_2 h.alg rfl,
      ringHomEqSpec, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem schemeIdentity_17 (h : AlgSmulAlgebraicClosurePullbackData φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ schemeInProof_12 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ schemeInProof_13 h.alg = b ≫ schemeInProof_13 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specInProof_4 e₁ = _ at h₁
  change specInProof_4 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := algebraicClosureIdentity_9 (K := K) (e := e₁) (e' := e₂) (by
    have : specInProof_4 (e₁.comp (algebraMap K algebraicClosureInProof)) = specInProof_4
      (e₂.comp (algebraMap K algebraicClosureInProof)) := by
      rw [← specIdentity_4, ← specIdentity_4, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ schemeInProof_18 A g := pullback.hom_ext
    (by rw [schemeInProof_18, Category.assoc, pullback.lift_fst, e])
    (by rw [schemeInProof_18, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      specIdentity_4])
  rw [this, Category.assoc, schemeIdentity_14 h]

theorem uEqV_10 {u v : A.X ⟶ B.X} (h : ∀ P : AlgebraMapCarrier A,
    P.overSpec_3 ≫ u = P.overSpec_3 ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof)))]
  refine fEqG_14 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [pullbackEqSpec_assoc, pullbackEqSpec_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem overSpecIdentity_5 (h : AlgSmulAlgebraicClosurePullbackData φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).overSpec_3 = P.overSpec_3 ≫ f := by
  let p := pullback.fst A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof))
  have : IsLocallyNoetherian (schemeInProof_12 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (specInProof_4 (algebraMap K algebraicClosureInProof)))
  have k : pullback.fst p p ≫ schemeInProof_13 h.alg = pullback.snd p p ≫ schemeInProof_13 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact schemeIdentity_17 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, schemeEqPullback, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (schemeInProof_13 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = schemeInProof_13 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, schemeEqPullback, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).specInProof_2 = P.specInProof_2 ≫ f
  rw [← ringHomEqSpec h.alg, ← hf, pullbackEqSpec_assoc]

end

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : intermediateFieldAlgebraicClosure_2} {A B : IrredInlCondition K}

theorem specIdentity_42 (g : algebraicClosureInProof_2 K) :
    specInProof_4 (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ specInProof_4
      (algebraMap K algebraicClosureInProof) = specInProof_4 (algebraMap K algebraicClosureInProof) := by
  rw [specIdentity_4, algebraMapIdentity_251]

noncomputable def pullbackSpec (A : IrredInlCondition K) (g : algebraicClosureInProof_2 K) :
    pullback A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ pullback A.X.hom
      (specInProof_4 (algebraMap K algebraicClosureInProof)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specInProof_4
    (g.1 : algebraicClosureInProof →+* algebraicClosureInProof)) (by
    rw [Category.assoc, specIdentity_42, pullback.condition])

noncomputable def specAlgebraicClosure (P : AlgebraMapCarrier A) :
    Spec (.of algebraicClosureInProof) ⟶ pullback A.X.hom (specInProof_4 (algebraMap K algebraicClosureInProof)) :=
  pullback.lift P.specInProof_2 (𝟙 _) ((specIdentity_8 P).trans (Category.id_comp _).symm)

theorem pullbackSpecEqSpec (g : algebraicClosureInProof_2 K) (P : AlgebraMapCarrier A) :
    specAlgebraicClosure (g • P) ≫ pullbackSpec A g = specInProof_4 (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫
      specAlgebraicClosure P := by
  apply pullback.hom_ext
  · simp only [pullbackSpec, specAlgebraicClosure, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [pullbackSpec, specAlgebraicClosure, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem distribSMulToAddMonoidHom_2 {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (h : PullbackSpecCondition φ)
    (g : algebraicClosureInProof_2 K) :
    PullbackSpecCondition ((DistribSMul.toAddMonoidHom (AlgebraMapCarrier B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (AlgebraMapCarrier A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨pullbackSpec A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, pullbackSpec, pullback.lift_snd_assoc, Category.assoc,
      specIdentity_42]
  · obtain rfl : s = specAlgebraicClosure (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, specAlgebraicClosure, pullback.lift_fst]) (by
        rw [h₂, specAlgebraicClosure, pullback.lift_snd])
    rw [← Category.assoc, pullbackSpecEqSpec, Category.assoc,
      ← h _ (specAlgebraicClosure (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end ExplicitBounds.AbelianVarietyImpl

end
