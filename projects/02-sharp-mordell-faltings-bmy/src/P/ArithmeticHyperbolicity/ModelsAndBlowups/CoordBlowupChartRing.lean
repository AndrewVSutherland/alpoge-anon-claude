import P.ArithmeticHyperbolicity.ModelsAndBlowups.SchemeSpecIso
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ComapEqIdeal

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {X X' : Scheme.{0}}

def idealMvPolynomial_12 (J : X.IdealSheafData) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem comapIdentity_61 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom :=
  Ideal.comap_symm (I := I) e.commRingCatIsoToRingEquiv

theorem iIdentity_24 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).map e.inv.hom = I := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem nonZeroDivisorsMembership_5 {R S : CommRingCat.{0}} (e : R ≅ S) {f : S}
    (hf : f ∈ nonZeroDivisors S) : e.inv.hom f ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro x hx
  have h1 : e.hom.hom x * f = 0 := by
    have := congrArg e.hom.hom hx
    rwa [map_mul, map_zero, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply]
      at this
  have h2 := congrArg e.inv.hom (hf _ h1)
  rwa [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply, map_zero] at h2

theorem appLEIdentity_5 {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

theorem specIdentity_13 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    (ι : Spec (CommRingCat.of A) ⟶ X) (φ : A →+* B) :
    idealMvPolynomial_12 J (Spec.map (CommRingCat.ofHom φ) ≫ ι) = (idealMvPolynomial_12 J ι).map φ := by
  unfold idealMvPolynomial_12
  rw [Scheme.IdealSheafData.comap_comp,
    comapEqIdeal (J.comap ι) (Spec.map (CommRingCat.ofHom φ)) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ le_top,
    comapIdentity_61, comapIdentity_61, Ideal.map_map, Ideal.map_map]
  congr 1
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← CommRingCat.hom_comp]
  change _ = ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ).hom
  rw [← h]
  congr 2

theorem isLocallyGeneratedByNonZeroDivisor_4 (J : X.IdealSheafData) {B : Type} [CommRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) (f : B) (hf : f ∈ nonZeroDivisors B)
    (h : idealMvPolynomial_12 J ι = Ideal.span {f}) : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap ι) := by
  refine isLocallyGeneratedByNonZeroDivisor_3 (J.comap ι) ((Scheme.ΓSpecIso _).inv.hom f)
    (nonZeroDivisorsMembership_5 _ hf) ?_
  unfold idealMvPolynomial_12 at h
  rw [comapIdentity_61] at h
  rw [← iIdentity_24 (Scheme.ΓSpecIso (CommRingCat.of B))
    ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩), h, Ideal.map_span, Set.image_singleton]

theorem isLocallyGeneratedByNonZeroDivisor_2 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] (ι : Spec (CommRingCat.of A) ⟶ X) {n : ℕ} (am : Fin n → A)
    (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am)) (φ : A →+* B) (l : Fin n)
    (hl : φ (am l) ≠ 0) (hdivImpl : ∀ m, φ (am l) ∣ φ (am m)) :
    FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap (Spec.map (CommRingCat.ofHom φ) ≫ ι)) := by
  refine isLocallyGeneratedByNonZeroDivisor_4 J _ (φ (am l)) (mem_nonZeroDivisors_of_ne_zero hl) ?_
  rw [specIdentity_13, hJImpl, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hdivImpl m)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨l, rfl⟩

def coordBlowupChartRing (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    CommRingCat.of A ⟶ Γ(X', W) :=
  (Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv ≫ π.appLE (ι ''ᵁ ⊤) W hW

theorem comapEqCoordBlowupChartRing (J : X.IdealSheafData) (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (W : X'.affineOpens)
    (hW : W.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    (J.comap π).ideal W = (idealMvPolynomial_12 J ι).map (coordBlowupChartRing π ι W.1 hW).hom := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  rw [comapEqIdeal J π W ⟨ι ''ᵁ ⊤, hV⟩ hW]
  have h1 := J.ideal_comap_of_isOpenImmersion ι ⟨⊤, isAffineOpen_top _⟩
  rw [comapIdentity_61] at h1
  have h2 : J.ideal ⟨ι ''ᵁ ⊤, hV⟩ = (idealMvPolynomial_12 J ι).map
      ((Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv).hom := by
    rw [idealMvPolynomial_12, comapIdentity_61, CommRingCat.hom_comp, ← Ideal.map_map,
      iIdentity_24, h1]
    exact (iIdentity_24 _ _).symm
  rw [h2, Ideal.map_map, ← CommRingCat.hom_comp]
  rfl

theorem specEqFromSpec_2 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hWa : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    Spec.map (coordBlowupChartRing π ι W hW) ≫ ι = hWa.fromSpec ≫ π := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec π hV hWa hW
  have e2 := IsAffineOpen.SpecMap_appLE_fromSpec ι hV (isAffineOpen_top _)
    (ι.preimage_image_eq ⊤).ge
  rw [← Scheme.Hom.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e2
  rw [coordBlowupChartRing, Spec.map_comp, Category.assoc, ← e2, Spec.map_comp, Category.assoc,
    ← Spec.map_comp_assoc (Scheme.Hom.appIso ι ⊤).hom, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]
  exact e1

theorem coordBlowupChartRingIdentity (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] {W₁ W₂ : X'.Opens} (h : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    coordBlowupChartRing π ι W₁ (h.trans hW₂) = coordBlowupChartRing π ι W₂ hW₂ ≫ X'.presheaf.map (homOfLE h).op := by
  simp [coordBlowupChartRing]

theorem coordBlowupChartRingEqCommRingCat (π : X' ⟶ X) {A A' : Type} [CommRing A] [CommRing A']
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (φ : A →+* A')
    (ι' : Spec (CommRingCat.of A') ⟶ X') (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ ι)
    (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    coordBlowupChartRing π ι W hW ≫ ι'.app W = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W ≤ ⊤)).op := by
  simp only [coordBlowupChartRing, Category.assoc]
  rw [Scheme.Hom.app_eq_appLE ι', Scheme.Hom.appLE_comp_appLE, appLEIdentity_5 hι',
    Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
