module

public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open AbelianVariety (sectionValue specOver)

variable {Y : Scheme.{0}}

private def polynomialMvPolynomial_11 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma sectionValueIdentity_7 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : sectionValue p V s = polynomialMvPolynomial_11 p V h s := by
  simp only [AbelianVariety.sectionValue, h, ↓reduceDIte, polynomialMvPolynomial_11, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma sectionValueIdentity (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    sectionValue p V' (Y.presheaf.map (homOfLE hle).op s) = sectionValue p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [sectionValueIdentity_7 p V' h, sectionValueIdentity_7 p V h', polynomialMvPolynomial_11, polynomialMvPolynomial_11,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma sectionValueIdentity_19 {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    sectionValue p (f ⁻¹ᵁ V) (f.app V s) = sectionValue (p ≫ f) V s := by
  rw [sectionValueIdentity_7 p (f ⁻¹ᵁ V) h, sectionValueIdentity_7 (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma sectionValueEqScheme {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    sectionValue (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [sectionValueIdentity_7 _ _ h, polynomialMvPolynomial_11]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma basicOpenIffSectionValue_3 (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ sectionValue p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, sectionValueIdentity_7 p V h, polynomialMvPolynomial_11, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma specEqP (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (polynomialMvPolynomial_11 p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [polynomialMvPolynomial_11, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def commRingCatToOver (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def PrimeSubfieldCondition_3 (A : AbelianVariety F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance instCommRingInProof (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (PrimeSubfieldCondition_3 A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance instAlgebraInProof_2 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (PrimeSubfieldCondition_3 A hW) :=
  (commRingCatToOver A hW).hom.toAlgebra

private def chartImpl (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (PrimeSubfieldCondition_3 A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma chartEqSpec (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    chartImpl A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (PrimeSubfieldCondition_3 A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def polynomialMvPolynomial_19 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    PrimeSubfieldCondition_3 A hW →+* ℂ :=
  polynomialMvPolynomial_11 p.left W h

private lemma specIdentity_33 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (polynomialMvPolynomial_19 A hW p h)) ≫ chartImpl A hW = p.left :=
  specEqP p.left hW h

private lemma algebraMapEqEmb (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (polynomialMvPolynomial_19 A hW p h).comp (algebraMap F (PrimeSubfieldCondition_3 A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((polynomialMvPolynomial_19 A hW p h).comp (algebraMap F (PrimeSubfieldCondition_3 A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← chartEqSpec, ← Category.assoc,
      specIdentity_33, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev overSpec_17 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))))

private lemma specIdentity_40 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      PrimeSubfieldCondition_3 A hW →+* PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)) ≫ chartImpl A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))) := by
  rw [Category.assoc, chartEqSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma specIdentity_39 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      PrimeSubfieldCondition_3 A hW →ₐ[F] PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW).toRingHom) ≫ chartImpl A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))) := by
  rw [Category.assoc, chartEqSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def overSpecToOver (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    overSpec_17 A hW ⟶ A.toOver :=
  Over.homMk _ (specIdentity_40 A hW)

private def overSpecToOver_2 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    overSpec_17 A hW ⟶ A.toOver :=
  Over.homMk _ (specIdentity_39 A hW)

private def overSpecToOver_3 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    overSpec_17 A hW ⟶ A.toOver :=
  lift (overSpecToOver_2 A hW) (overSpecToOver A hW ≫ ι) ≫ μ

private def letIInProof_31 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    PrimeSubfieldCondition_3 A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { polynomialMvPolynomial_19 A hW p h with
    commutes' := fun c => RingHom.congr_fun (algebraMapEqEmb A hW p h) c }

private def letIEmb (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (letIInProof_31 A hW p hp) (letIInProof_31 A hW q hq)).toRingHom

private lemma letIEmbEqMul (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : PrimeSubfieldCondition_3 A hW) :
    letIEmb A hW p hp q hq (a ⊗ₜ c) = polynomialMvPolynomial_19 A hW p hp a * polynomialMvPolynomial_19 A hW q hq c :=
  rfl

private lemma letIEmbEqEmb (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (letIEmb A hW p hp q hq).comp (algebraMap F (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (letIInProof_31 A hW p hp) (letIInProof_31 A hW q hq)).commutes x

private lemma specIdentity_51 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (letIEmb A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, letIEmbEqEmb]

private def specOverEmb (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : specOver emb ⟶ overSpec_17 A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (letIEmb A hW p hp q hq))) (specIdentity_51 A hW p hp q hq)

private lemma pIdentity_79 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    specOverEmb A hW p hp q hq ≫ overSpecToOver A hW = p := by
  have e : (letIEmb A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      polynomialMvPolynomial_19 A hW p hp := by
    ext a
    simp [letIEmb, letIInProof_31]
  ext1
  change Spec.map (CommRingCat.ofHom (letIEmb A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ chartImpl A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, specIdentity_33]

private lemma qIdentity_30 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    specOverEmb A hW p hp q hq ≫ overSpecToOver_2 A hW = q := by
  have e : (letIEmb A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      PrimeSubfieldCondition_3 A hW →ₐ[F] PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW).toRingHom = polynomialMvPolynomial_19 A hW q hq := by
    ext c
    simp [letIEmb, letIInProof_31]
  ext1
  change Spec.map (CommRingCat.ofHom (letIEmb A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      PrimeSubfieldCondition_3 A hW →ₐ[F] PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW).toRingHom) ≫ chartImpl A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, specIdentity_33]

private lemma additiveIdentity_2 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.points emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    specOverEmb A hW _ hp _ hq ≫ overSpecToOver_3 A hW = Additive.toMul (Q - P) := by
  rw [overSpecToOver_3, ← Category.assoc, comp_lift, qIdentity_30, ← Category.assoc,
    pIdentity_79]
  rfl

private lemma hasDerivAtGtSectionValue (A : AbelianVariety F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.points emb) (aevalEqAlgebraMap : ℂ → A.points emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (hPolynomialMembership : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap x)).left ⁻¹ᵁ W)
    (hflatImpl : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue (Additive.toMul (aevalEqAlgebraMap x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => sectionValue (Additive.toMul (aevalEqAlgebraMap x - P)).left U s) 0 0 := by
  classical
  let Φ : PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap x)).left ⁻¹ᵁ W then
      letIEmb A hW (Additive.toMul P) hP (Additive.toMul (aevalEqAlgebraMap x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => polynomialMvPolynomial_19 A hW (Additive.toMul P) hP a *
          sectionValue (Additive.toMul (aevalEqAlgebraMap x)).left W c := by
        filter_upwards [hPolynomialMembership] with x hx
        simp only [Φ, hx, ↓reduceDIte, letIEmbEqMul]
        congr 1
        exact (sectionValueIdentity_7 _ W hx c).symm
      simpa using
        ((hflatImpl c).const_mul (polynomialMvPolynomial_19 A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [hPolynomialMembership] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have hq0Impl : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap 0)).left ⁻¹ᵁ W := hPolynomialMembership.self_of_nhds
  have hd0Impl := additiveIdentity_2 A hW P (aevalEqAlgebraMap 0) hP hq0Impl
  have hz0Impl : (specOverEmb A hW _ hP _ hq0Impl).left.base (default : Spec (.of ℂ)) ∈
      (overSpecToOver_3 A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← hd0Impl] at this
    exact this
  obtain ⟨r, hIsIntegralEqPolynomial, hr0⟩ := (isAffineOpen_top (Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))))
    |>.exists_basicOpen_le (V := (overSpecToOver_3 A hW).left ⁻¹ᵁ U) ⟨_, hz0Impl⟩ trivial
  have hvalImpl : ∀ x (hq : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)), ⊤)),
      sectionValue (specOverEmb A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change sectionValue (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [sectionValueEqScheme]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap x)).left ⁻¹ᵁ W),
      (⊤ ≤ (specOverEmb A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (basicOpenIffSectionValue_3 (V := ⊤) (specOverEmb A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [hvalImpl x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 hq0Impl).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have hNeInProof : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE hIsIntegralEqPolynomial).op ((overSpecToOver_3 A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => sectionValue (Additive.toMul (aevalEqAlgebraMap x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [hPolynomialMembership, hNeInProof] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := additiveIdentity_2 A hW P (aevalEqAlgebraMap x) hP hq
    have halg : ∀ y, sectionValue (specOverEmb A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)), ⊤)
          Γ(Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW)),
            (Spec (.of (PrimeSubfieldCondition_3 A hW ⊗[F] PrimeSubfieldCondition_3 A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← hvalImpl x hq y]
      exact sectionValueIdentity _ (Scheme.basicOpen_le _ r) hm y
    have hs : sectionValue (specOverEmb A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE hIsIntegralEqPolynomial).op ((overSpecToOver_3 A hW).left.app U s)) =
        sectionValue (Additive.toMul (aevalEqAlgebraMap x - P)).left U s := by
      rw [sectionValueIdentity _ hIsIntegralEqPolynomial hm,
        sectionValueIdentity_19 _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ hIsIntegralEqPolynomial)), ← hd]
      rfl
    have v := congrArg (polynomialMvPolynomial_11 (specOverEmb A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← sectionValueIdentity_7 _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem embPush : AbelianVarietyToOverCondition_4 := by
  intro F _ A emb U t u N M hM hexpImpl hN W _ hW z₀ hz₀ v hvImpl
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.points emb := A.levelMapImpl u N M z₀
  let aevalEqAlgebraMap : ℂ → A.points emb := fun x => A.levelMapImpl u N M (z₀ + x • v)
  have hSubIdentity_28 : ∀ x, aevalEqAlgebraMap x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have hPolynomialMembership : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have hflatImpl : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue (Additive.toMul (aevalEqAlgebraMap x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := hexpImpl.subalgebraBall W c
    have hmemS : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have hHdiffIdentity := (hdiff.differentiableAt (hopen.mem_nhds hmemS)).comp z₀ L.differentiableAt
    have hfunImpl : (fun z => sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W c) =
        (fun z => sectionValue (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W c)
        (fderiv ℂ (fun z => sectionValue (Additive.toMul (A.levelMapImpl u N M z)).left W c) z₀)
        z₀ := by
      rw [hfunImpl]
      exact hHdiffIdentity.hasFDerivAt
    have hLogBound_36 : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) hLogBound_36 (by simp)
    rw [hcon c] at this
    exact this
  have hU0Impl : ⊤ ≤ (Additive.toMul (aevalEqAlgebraMap 0 - P)).left ⁻¹ᵁ U := by
    rw [hSubIdentity_28, zero_smul]
    exact hexpImpl.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => sectionValue (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := hasDerivAtGtSectionValue A hW P aevalEqAlgebraMap hP hPolynomialMembership hflatImpl (t i) hU0Impl
    simpa only [hSubIdentity_28] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := hexpImpl.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have hv0Impl : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have hcvImpl : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) hvImpl
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hcvImpl, hv0Impl⟩)

end Arithmetic.AbelianHeights
