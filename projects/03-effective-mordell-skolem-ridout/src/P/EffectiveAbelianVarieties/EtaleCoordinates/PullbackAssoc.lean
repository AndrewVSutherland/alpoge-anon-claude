import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.ComplexUniformization.ElimBound
import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap

namespace AllData.R1Impl

open AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F}

theorem fEqG_24 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of AlgebraicNumbers) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def overHomMk (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMapImpl a) : Pt A a :=
  additiveOfMul (Over.homMk m h)

theorem mvPolynomialIdentity_66 {f g : grpOver A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, freeAlgebraLePow (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) P ≫ f = freeAlgebraLePow (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) P ≫ g) : f = g := by
  refine fEqG_24 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = freeAlgebraLePow (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) (overHomMk (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [pullbackEqXIdentity]; rfl) (by rw [pullbackEqSpecMap, specMapIdentity_5, hs])
  rw [e]
  exact H _

variable {φ φ' : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}

noncomputable def xIdentity_2 (h : CommuteSubmoduleCompletionData φ) : grpOver A ⟶ B.X.left := h.choose

@[reassoc] theorem xIdentityEqPullback (h : CommuteSubmoduleCompletionData φ) :
    xIdentity_2 h ≫ B.X.hom = pullback.snd _ _ ≫ specMapImpl (algebraMap F AlgebraicNumbers) := h.choose_spec.1

theorem ringHomEqXIdentity (h : CommuteSubmoduleCompletionData φ) (P : MatrixMvPolynomialMatrixZeroLocus A) : freeAlgebraLePow (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) P ≫ xIdentity_2 h = (φ P).xIdentity_2 :=
  (h.choose_spec.2 P _ (pullbackEqXIdentity _ _ _) (by rw [pullbackEqSpecMap, specMapIdentity_5])).symm

noncomputable def xIdentityCategory (h : CommuteSubmoduleCompletionData φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P : Pt A a) : Pt B b :=
  overHomMk (freeAlgebraLePow e ha P ≫ xIdentity_2 h) (by
    rw [Category.assoc, xIdentityEqPullback, pullbackEqSpecMap_assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, hb])

theorem ringHomIdentity_7 (h : CommuteSubmoduleCompletionData φ) (P : MatrixMvPolynomialMatrixZeroLocus A) : xIdentityCategory h (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) (ringHomEqAlgebraMap F) P = φ P :=
  Pt.ext (ringHomEqXIdentity h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers))

noncomputable def val (h : CommuteSubmoduleCompletionData φ) (x : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    Over.mk (t ≫ specMapImpl (algebraMap F AlgebraicNumbers)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ xIdentity_2 h) ((Category.assoc _ _ _).trans (by
    rw [xIdentityEqPullback, pullback.lift_snd_assoc]; rfl))

theorem elimBoundIdentity_22 (h : CommuteSubmoduleCompletionData φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMapImpl e)
    (x : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    elimBound_3 t hb s hs ≫ val t h x =
      (xIdentityCategory h e ha hb (additiveOfMul (elimBound_3 t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ xIdentity_2 h = freeAlgebraLePow _ _ _ ≫ xIdentity_2 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullbackEqXIdentity]; rfl
  · rw [Category.assoc, pullback.lift_snd, pullbackEqSpecMap, hs]

theorem algebraMapInProof_2 [LocallyOfFiniteType t] [IsReduced T] (h : CommuteSubmoduleCompletionData φ)
    (x y : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine fEqG_24 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMapImpl (RingHom.id AlgebraicNumbers) := by rw [hs, specMapIdentity_5]
  have k : elimBound_3 t (ringHomEqAlgebraMap F) s hs' ≫ val t h (x * y) =
      elimBound_3 t (ringHomEqAlgebraMap F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, elimBoundIdentity_22 t h (ringHomEqAlgebraMap K), elimBoundIdentity_22 t h (ringHomEqAlgebraMap K),
      elimBoundIdentity_22 t h (ringHomEqAlgebraMap K), ringHomIdentity_7, ringHomIdentity_7, ringHomIdentity_7, MonObj.comp_mul]
    exact congrArg Pt.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem addIdentity_950 (h : CommuteSubmoduleCompletionData φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P Q : Pt A a) :
    xIdentityCategory h e ha hb (P + Q) = xIdentityCategory h e ha hb P + xIdentityCategory h e ha hb Q := by
  let u : grpOver A ⟶ Spec (.of AlgebraicNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgebraicNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (grpOver A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (freeAlgebraLePow e ha P) (freeAlgebraLePow e ha Q)
    ((pullbackEqSpecMap _ _ _).trans (pullbackEqSpecMap _ _ _).symm)
  have hs : s ≫ t = specMapImpl e := (pullback.lift_fst_assoc _ _ _ _).trans (pullbackEqSpecMap _ _ _)
  have hx : elimBound_3 t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullbackEqXIdentity _ _ _))
  have hy : elimBound_3 t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (pullbackEqXIdentity _ _ _))
  have k := congrArg (elimBound_3 t hb s hs ≫ ·) (algebraMapInProof_2 t h x y)
  simp only [MonObj.comp_mul, elimBoundIdentity_22 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : CommuteSubmoduleCompletionData φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) : Pt A a →+ Pt B b :=
  AddMonoidHom.mk' (xIdentityCategory h e ha hb) (addIdentity_950 h e ha hb)

theorem hbEqHa_2 (h : CommuteSubmoduleCompletionData φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : AlgebraicNumbers →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K AlgebraicNumbers) = a') (hbImpl : e'.comp (algebraMap F AlgebraicNumbers) = b') (P : Pt A a) :
    Pt.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' hbImpl (Pt.map A ψ ha' P) := by
  apply Pt.ext
  change specMapImpl ψ ≫ freeAlgebraLePow _ _ _ ≫ xIdentity_2 h = freeAlgebraLePow _ _ _ ≫ xIdentity_2 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullbackEqXIdentity, pullbackEqXIdentity]; rfl
  · rw [Category.assoc, pullbackEqSpecMap, pullbackEqSpecMap, MvPolynomialAlgebraicNumbers.specMapIdentity_2, he]

theorem evalIdentityIdentity_2 (h : CommuteSubmoduleCompletionData φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P : MatrixMvPolynomialMatrixZeroLocus A) :
    ext h e ha hb (Pt.map A e ha P) = Pt.map B e hb (φ P) := by
  rw [← ringHomIdentity_7 h P]
  exact (hbEqHa_2 h (ringHomEqAlgebraMap K) (ringHomEqAlgebraMap F) e ha hb rfl ha hb P).symm

noncomputable def mapDomainEqDegree (A : OverSpecGrpGaloisData K) (g : DualCondition K) : grpOver A ⟶ grpOver A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMapImpl (g.1 : AlgebraicNumbers →+* AlgebraicNumbers)) (by
    rw [Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, algebraicNumbersEqAlgebraMap, pullback.condition])

theorem haIdentity (g : DualCondition K) {e e' : AlgebraicNumbers →+* Ω} (he : e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) = e')
    (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (ha' : e'.comp (algebraMap K AlgebraicNumbers) = a) (P : Pt A a) :
    freeAlgebraLePow e ha P ≫ mapDomainEqDegree A g = freeAlgebraLePow e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [mapDomainEqDegree, Category.assoc, pullback.lift_fst, pullbackEqXIdentity, pullbackEqXIdentity]
  · rw [mapDomainEqDegree, Category.assoc, pullback.lift_snd, pullbackEqSpecMap_assoc, pullbackEqSpecMap, MvPolynomialAlgebraicNumbers.specMapIdentity_2, he]

theorem ringHomEqXIdentity_2 (h : CommuteSubmoduleCompletionData φ) {g : DualCondition K} {g' : DualCondition F} (hg : g.1 = g'.1) (P : MatrixMvPolynomialMatrixZeroLocus A) :
    freeAlgebraLePow (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) (g • P) ≫ mapDomainEqDegree A g ≫ xIdentity_2 h = (g' • φ P).xIdentity_2 := by
  rw [← Category.assoc, haIdentity g (e' := g.1) rfl (ringHomEqAlgebraMap K) (algebraicNumbersEqAlgebraMap g)]
  exact congrArg Pt.xIdentity_2 ((evalIdentityIdentity_2 h (algebraicNumbersEqAlgebraMap g) (hg ▸ algebraicNumbersEqAlgebraMap g') P).trans (by
    apply Pt.ext
    change specMapImpl _ ≫ _ = specMapImpl _ ≫ _
    rw [hg]))

theorem xIdentityEqPullback_2 (h : CommuteSubmoduleCompletionData φ) {g : DualCondition K} {g' : DualCondition F} (hg : g.1 = g'.1) :
    (mapDomainEqDegree A g ≫ xIdentity_2 h) ≫ B.X.hom = pullback.snd _ _ ≫ specMapImpl (algebraMap F AlgebraicNumbers) := by
  rw [Category.assoc, xIdentityEqPullback, mapDomainEqDegree, pullback.lift_snd_assoc, Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, hg,
    algebraicNumbersEqAlgebraMap]

end AllData.R1Impl
