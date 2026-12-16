import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace AbelianVarietySmoothModelCondition

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev schemeAt (𝒩 : SmoothModel A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev ringHomBound (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def mvPolynomialIdentity_12 (X : Over (Spec (.of R))) : Over.mk ((ringHomBound k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : SmoothModel A R)

def mvPolynomialEqAeval {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ schemeAt 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.generic) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma hom_ext_of_comp_eq {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.generic = v.left ≫ 𝒩.generic) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma pEqQ_24 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : mvPolynomialEqAeval 𝒩 P = mvPolynomialEqAeval 𝒩 Q) : P = Q :=
  hom_ext_of_comp_eq 𝒩 (congrArg CommaMorphism.left h)

def subInProof_11 {X : Over (Spec (.of R))} (h : X ⟶ schemeAt 𝒩) : ringHomBound k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma specIdentityEqPullback {X : Over (Spec (.of R))} (h : X ⟶ schemeAt 𝒩) :
    (subInProof_11 𝒩 h).left ≫ 𝒩.generic = pullback.fst _ _ ≫ h.left := by
  simp [subInProof_11]

lemma toOverEq {X : Over (Spec (.of R))} (h : X ⟶ schemeAt 𝒩) : mvPolynomialEqAeval 𝒩 (subInProof_11 𝒩 h) = mvPolynomialIdentity_12 X ≫ h := by
  ext; simp [mvPolynomialEqAeval, mvPolynomialIdentity_12]

variable {𝒩}

lemma toPIdentity (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ schemeAt 𝒩}
    (h : mvPolynomialIdentity_12 (k := k) X ≫ f = mvPolynomialIdentity_12 X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (subInProof_11 𝒩 f).left (Over.w (subInProof_11 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (specIdentityEqPullback 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (specIdentityEqPullback 𝒩 f).symm⟩]

lemma fEqG_33 (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ schemeAt 𝒩}
    (h : subInProof_11 𝒩 f = subInProof_11 𝒩 g) : f = g :=
  toPIdentity hN (by rw [← toOverEq, ← toOverEq, h])

lemma uIdentity_41 (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : ringHomBound k X ⟶ A.toOver) : ∃ f : X ⟶ schemeAt 𝒩, subInProof_11 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, hom_ext_of_comp_eq 𝒩 (by rw [specIdentityEqPullback]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}

instance instSmooth {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance instSmoothOver {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance instSmoothSchemeAt (𝒩 : SmoothModel A R) : Smooth (schemeAt 𝒩).hom := 𝒩.smooth

variable {𝒩 : SmoothModel A R}

lemma mulEqOver (hB : SchemeSpecCondition) [law : GrpObj (schemeAt 𝒩)] (hL : MeasureMassUnivIntegrableData 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    mvPolynomialEqAeval 𝒩 (P * Q) = mvPolynomialEqAeval 𝒩 P * mvPolynomialEqAeval 𝒩 Q ∧ mvPolynomialEqAeval 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = mvPolynomialEqAeval 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma schemeAtMulDef (hB : SchemeSpecCondition) [law : GrpObj (schemeAt 𝒩)] (hL : MeasureMassUnivIntegrableData 𝒩 law) :
    mvPolynomialIdentity_12 (k := k) (schemeAt 𝒩 ⊗ schemeAt 𝒩) ≫ μ = mvPolynomialEqAeval 𝒩 (subInProof_11 𝒩 (fst _ _) * subInProof_11 𝒩 (snd _ _)) := by
  rw [(mulEqOver hB hL _ _).1, toOverEq, toOverEq, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma measureExtOfIciEq (hN : 𝒩.IsNeronInProof) (hB : SchemeSpecCondition) (l₁ l₂ : GrpObj (schemeAt 𝒩))
    (h₁ : MeasureMassUnivIntegrableData 𝒩 l₁) (h₂ : MeasureMassUnivIntegrableData 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply toPIdentity (k := k) hN
  rw [schemeAtMulDef (law := l₁) hB h₁, schemeAtMulDef (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}
  {𝒩 : SmoothModel A R}

def comapIffValuation_2 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : ringHomBound k X ⟶ ringHomBound k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma homExtOfCompEqOverEq {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ schemeAt 𝒩) :
    subInProof_11 𝒩 (h ≫ f) = comapIffValuation_2 h ≫ subInProof_11 𝒩 f :=
  hom_ext_of_comp_eq 𝒩 (by
    simp only [comapIffValuation_2, Over.comp_left, Over.homMk_left, Category.assoc, specIdentityEqPullback]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.IsNeronInProof) (X : Over (Spec (.of R))) [Smooth X.hom] (u : ringHomBound k X ⟶ A.toOver) :
    X ⟶ schemeAt 𝒩 :=
  (uIdentity_41 hN u).choose

lemma extEqU (hN : 𝒩.IsNeronInProof) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : ringHomBound k X ⟶ A.toOver) : subInProof_11 𝒩 (ext' hN X u) = u :=
  (uIdentity_41 hN u).choose_spec

def schemeAt_3 (hN : 𝒩.IsNeronInProof) : 𝟙_ _ ⟶ schemeAt 𝒩 := ext' hN _ 1

def schemeAt_4 (hN : 𝒩.IsNeronInProof) : schemeAt 𝒩 ⊗ schemeAt 𝒩 ⟶ schemeAt 𝒩 :=
  ext' hN _ (subInProof_11 𝒩 (fst _ _) * subInProof_11 𝒩 (snd _ _))

def schemeAt_2 (hN : 𝒩.IsNeronInProof) : schemeAt 𝒩 ⟶ schemeAt 𝒩 := ext' hN _ (subInProof_11 𝒩 (𝟙 _))⁻¹

lemma schemeAtEqOne (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    subInProof_11 𝒩 (h ≫ schemeAt_3 hN) = 1 := by
  rw [homExtOfCompEqOverEq, schemeAt_3, extEqU, MonObj.comp_one]

lemma schemeAtEqMul (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} (h : X ⟶ schemeAt 𝒩 ⊗ schemeAt 𝒩) :
    subInProof_11 𝒩 (h ≫ schemeAt_4 hN) = subInProof_11 𝒩 (h ≫ fst _ _) * subInProof_11 𝒩 (h ≫ snd _ _) := by
  rw [homExtOfCompEqOverEq, schemeAt_4, extEqU, MonObj.comp_mul, ← homExtOfCompEqOverEq, ← homExtOfCompEqOverEq]

lemma schemeAtIdentity_2 (hN : 𝒩.IsNeronInProof) {X : Over (Spec (.of R))} (h : X ⟶ schemeAt 𝒩) :
    subInProof_11 𝒩 (h ≫ schemeAt_2 hN) = (subInProof_11 𝒩 h)⁻¹ := by
  rw [homExtOfCompEqOverEq, schemeAt_2, extEqU, GrpObj.comp_inv, ← homExtOfCompEqOverEq, Category.comp_id]

abbrev castGtNeSec (hN : 𝒩.IsNeronInProof) : GrpObj (schemeAt 𝒩) where
  one := schemeAt_3 hN
  mul := schemeAt_4 hN
  inv := schemeAt_2 hN
  one_mul := fEqG_33 hN (by
    rw [schemeAtEqMul, whiskerRight_fst, whiskerRight_snd, schemeAtEqOne, _root_.one_mul, leftUnitor_hom])
  mul_one := fEqG_33 hN (by
    rw [schemeAtEqMul, whiskerLeft_fst, whiskerLeft_snd, schemeAtEqOne, _root_.mul_one, rightUnitor_hom])
  mul_assoc := fEqG_33 hN (by
    rw [schemeAtEqMul, whiskerRight_fst, whiskerRight_snd, schemeAtEqMul, ← Category.assoc, schemeAtEqMul,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      schemeAtEqMul, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := fEqG_33 hN (by
    rw [schemeAtEqMul, lift_fst, lift_snd, schemeAtEqOne, ← Category.id_comp (schemeAt_2 hN), schemeAtIdentity_2,
      inv_mul_cancel])
  right_inv := fEqG_33 hN (by
    rw [schemeAtEqMul, lift_fst, lift_snd, schemeAtEqOne, ← Category.id_comp (schemeAt_2 hN), schemeAtIdentity_2,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}
  {𝒩 : SmoothModel A R}

def renameEqCoeff {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ ringHomBound k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma overCompLeftEq {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ schemeAt 𝒩) : mvPolynomialEqAeval 𝒩 (renameEqCoeff L ≫ subInProof_11 𝒩 f) = L ≫ f := by
  ext
  simp only [mvPolynomialEqAeval, renameEqCoeff, Over.comp_left, Over.homMk_left, Category.assoc, specIdentityEqPullback]
  rw [pullback.lift_fst_assoc]

lemma letIInProof_67 (hN : 𝒩.IsNeronInProof) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := castGtNeSec hN; mvPolynomialEqAeval 𝒩 (P * Q) = mvPolynomialEqAeval 𝒩 P * mvPolynomialEqAeval 𝒩 Q := by
  let := castGtNeSec hN
  have hP : renameEqCoeff (lift (mvPolynomialEqAeval 𝒩 P) (mvPolynomialEqAeval 𝒩 Q)) ≫ subInProof_11 𝒩 (fst _ _) = P :=
    pEqQ_24 𝒩 (by rw [overCompLeftEq, lift_fst])
  have hQ : renameEqCoeff (lift (mvPolynomialEqAeval 𝒩 P) (mvPolynomialEqAeval 𝒩 Q)) ≫ subInProof_11 𝒩 (snd _ _) = Q :=
    pEqQ_24 𝒩 (by rw [overCompLeftEq, lift_snd])
  have e : mvPolynomialEqAeval 𝒩 P * mvPolynomialEqAeval 𝒩 Q = mvPolynomialEqAeval 𝒩 (renameEqCoeff (lift (mvPolynomialEqAeval 𝒩 P) (mvPolynomialEqAeval 𝒩 Q)) ≫ subInProof_11 𝒩 (schemeAt_4 hN)) :=
    (overCompLeftEq _ (schemeAt_4 hN)).symm
  rw [e, schemeAt_4, extEqU, MonObj.comp_mul, hP, hQ]

lemma letIInProof_56 (hN : 𝒩.IsNeronInProof) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := castGtNeSec hN; mvPolynomialEqAeval 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := castGtNeSec hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ schemeAt 𝒩) = mvPolynomialEqAeval 𝒩 (renameEqCoeff (toUnit _) ≫ subInProof_11 𝒩 (schemeAt_3 hN)) :=
    (overCompLeftEq _ (schemeAt_3 hN)).symm
  rw [e, schemeAt_3, extEqU, MonObj.comp_one]

variable (𝒩) in
def toOverBaseChange [GrpObj (schemeAt 𝒩)] : A.toOver ⟶ (baseChangeImpl (algebraMap R k) (Grp.mk (schemeAt 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma keyOver_2 (hB : SchemeSpecCondition) (hN : 𝒩.IsNeronInProof) : MeasureMassUnivIntegrableData 𝒩 (castGtNeSec hN) := by
  let := castGtNeSec hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (baseChangeImpl (algebraMap R k) (Grp.mk (schemeAt 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ schemeAt 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ toOverBaseChange 𝒩) = mvPolynomialEqAeval 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (schemeAt 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [toOverBaseChange, mvPolynomialEqAeval, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have oneIdentity_111 : η ≫ toOverBaseChange 𝒩 = η[(baseChangeImpl (algebraMap R k) (Grp.mk (schemeAt 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (letIInProof_56 hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have mulIdentity_383 : μ ≫ toOverBaseChange 𝒩 =
      (toOverBaseChange 𝒩 ⊗ₘ toOverBaseChange 𝒩) ≫ μ[(baseChangeImpl (algebraMap R k) (Grp.mk (schemeAt 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact letIInProof_67 hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := baseChangeImpl (algebraMap R k) (Grp.mk (schemeAt 𝒩)))
    (toOverBaseChange 𝒩) oneIdentity_111 mulIdentity_383, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end AbelianVarietySmoothModelCondition

theorem keyOver : ArithmeticAbelianHeightsCondition_151 := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨AbelianVarietySmoothModelCondition.castGtNeSec hN, AbelianVarietySmoothModelCondition.keyOver_2 hB hN,
    fun l hl => AbelianVarietySmoothModelCondition.measureExtOfIciEq hN hB l _ hl (AbelianVarietySmoothModelCondition.keyOver_2 hB hN)⟩

end Arithmetic.AbelianHeights.Semiabelian
