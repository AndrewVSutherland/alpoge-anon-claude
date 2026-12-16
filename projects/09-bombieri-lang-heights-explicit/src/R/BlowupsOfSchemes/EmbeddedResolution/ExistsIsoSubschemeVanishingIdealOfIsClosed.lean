import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

theorem isClosedImmersion_2 {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact hU)

end AlgebraicGeometry.Scheme.Opens

namespace FunctorialResolution

private theorem schemeIdentity_24 {X : Scheme} [IsReduced X]
    (C : X.Opens) (Z : Closeds X) (hZImpl : (Z : Set X) = (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
  have hCclosed : IsClosed (C : Set X) := by rw [← hZImpl]; exact Z.2
  have : IsClosedImmersion C.ι :=
    IsClosedImmersion.of_isPreimmersion C.ι (by rw [C.range_ι]; exact hCclosed)
  have hSchemeIdentity_8 : ((Scheme.Hom.ker C.ι).support : Set X) = (Z : Set X) := by
    rw [Scheme.Hom.support_ker, C.range_ι, hCclosed.closure_eq]
    exact hZImpl.symm
  have hZsupp : (Scheme.Hom.ker C.ι).support = Z := TopologicalSpace.Closeds.ext hSchemeIdentity_8
  have hvan : Scheme.IdealSheafData.vanishingIdeal Z = (Scheme.Hom.ker C.ι).radical := by
    rw [← hZsupp]
    exact Scheme.IdealSheafData.vanishingIdeal_support
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    rw [hvan, Scheme.IdealSheafData.support_radical]
    exact hZsupp
  have hrange :
      Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (C : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact hZImpl
  have hle : Scheme.Hom.ker C.ι ≤
      Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hvan]
    exact Scheme.IdealSheafData.le_radical _
  let φ : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ C.toScheme :=
    IsClosedImmersion.lift C.ι (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι hle
  have hφ : φ ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι :=
    IsClosedImmersion.lift_fac _ _ hle
  have hCoprod : ∀ x, ⇑C.ι (⇑φ x) =
      ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x := by
    intro x
    rw [← hφ]
    simp
  have hinj : Function.Injective ⇑C.ι := C.ι.isOpenEmbedding.injective
  have hsurj : Function.Surjective ⇑φ := by
    intro y
    have hy : ⇑C.ι y ∈ Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
      rw [hrange, ← C.range_ι]
      exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [hCoprod x]
    exact hx
  have : IsPreimmersion (φ ≫ C.ι) := by rw [hφ]; infer_instance
  have : IsPreimmersion φ := IsPreimmersion.of_comp φ C.ι
  have : IsClosedImmersion φ :=
    IsClosedImmersion.of_isPreimmersion φ (by rw [hsurj.range_eq]; exact isClosed_univ)
  have hkerImpl : Scheme.Hom.ker φ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ]
    simp
  have : IsIso φ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hkerImpl
  exact ⟨asIso φ, hφ⟩

theorem exists_iso_subscheme_vanishingIdeal_of_isClosed
    {X : Scheme} [IsReduced X] (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal
        (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι =
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subschemeι :=
  schemeIdentity_24 C _ rfl

def opensInProof_6 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) : X.Opens :=
  ⟨(C : Set X)ᶜ, hC.isOpen_compl⟩

@[simp]
theorem opensIdentity_3 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((opensInProof_6 C hC : X.Opens) : Set X) = (C : Set X)ᶜ := rfl

theorem opensEqTop {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊔ opensInProof_6 C hC = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sup, opensIdentity_3, TopologicalSpace.Opens.coe_top]
  exact Set.union_compl_self _

theorem opensEqBot {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊓ opensInProof_6 C hC = ⊥ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, opensIdentity_3, TopologicalSpace.Opens.coe_bot]
  exact Set.inter_compl_self _

private theorem fEqG_35 {W Y : Scheme} (hW : IsEmpty ↥W) (f g : W ⟶ Y) : f = g := by
  have := hW
  exact Limits.IsInitial.hom_ext isInitialOfIsEmpty f g

private theorem isEmptyLimits {X : Scheme} (C U : X.Opens)
    (h : Disjoint (C : Set X) (U : Set X)) :
    IsEmpty ↥(Limits.pullback C.ι U.ι) := by
  refine ⟨fun w => ?_⟩
  have hcondImpl : ⇑(Limits.pullback.fst C.ι U.ι ≫ C.ι) w
      = ⇑(Limits.pullback.snd C.ι U.ι ≫ U.ι) w :=
    congrArg (fun m : (Limits.pullback C.ι U.ι ⟶ X) => ⇑m w) Limits.pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hcondImpl
  have h1 : ⇑C.ι (⇑(Limits.pullback.fst C.ι U.ι) w) ∈ (C : Set X) := by
    rw [← C.range_ι]
    exact Set.mem_range_self _
  have h2 : ⇑U.ι (⇑(Limits.pullback.snd C.ι U.ι) w) ∈ (U : Set X) := by
    rw [← U.range_ι]
    exact Set.mem_range_self _
  rw [← hcondImpl] at h2
  exact Set.disjoint_left.mp h h1 h2

private def opensInProof_7 {X : Scheme} (C U : X.Opens) : Bool → X.Opens
  | true => C
  | false => U

private theorem opensEqX {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    ∀ x : ↥X, ∃ (b : Bool) (y : ↥(opensInProof_7 C U b).toScheme), ⇑(opensInProof_7 C U b).ι y = x := by
  intro x
  have h : ((C : Set X) ∪ (U : Set X)) = (Set.univ : Set X) := by
    have h0 : ((C ⊔ U : X.Opens) : Set X) = ((⊤ : X.Opens) : Set X) := by rw [hsup]
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top] at h0
    exact h0
  have hx : x ∈ (C : Set X) ∪ (U : Set X) := by rw [h]; trivial
  rcases hx with hx | hx
  · have hx' : x ∈ Set.range ⇑C.ι := by rw [C.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨true, y, hy⟩
  · have hx' : x ∈ Set.range ⇑U.ι := by rw [U.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨false, y, hy⟩

private noncomputable def openCoverInProof {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (opensInProof_7 C U b).toScheme)
    (fun b => (opensInProof_7 C U b).ι) (opensEqX C U hsup)

private noncomputable def opensToScheme_2 {X : Scheme} (C U : X.Opens) :
    ∀ b : Bool, (opensInProof_7 C U b).toScheme ⟶ (C.toScheme ⨿ U.toScheme)
  | true => Limits.coprod.inl
  | false => Limits.coprod.inr

private theorem limitsIdentity_2 {X : Scheme} (C U : X.Opens) (hinf : C ⊓ U = ⊥) :
    ∀ b b' : Bool,
      Limits.pullback.fst (opensInProof_7 C U b).ι (opensInProof_7 C U b').ι ≫ opensToScheme_2 C U b
        = Limits.pullback.snd (opensInProof_7 C U b).ι (opensInProof_7 C U b').ι ≫ opensToScheme_2 C U b' := by
  have h0 : ((C ⊓ U : X.Opens) : Set X) = ((⊥ : X.Opens) : Set X) := by rw [hinf]
  rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot] at h0
  have hdisj : Disjoint (C : Set X) (U : Set X) := Set.disjoint_iff_inter_eq_empty.mpr h0
  intro b b'
  cases b <;> cases b'
  · show Limits.pullback.fst U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    have h : Limits.pullback.fst U.ι U.ι = Limits.pullback.snd U.ι U.ι :=
      (cancel_mono U.ι).mp Limits.pullback.condition
    rw [h]
  · show Limits.pullback.fst U.ι C.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    exact fEqG_35 (isEmptyLimits U C hdisj.symm) _ _
  · show Limits.pullback.fst C.ι U.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    exact fEqG_35 (isEmptyLimits C U hdisj) _ _
  · show Limits.pullback.fst C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    have h : Limits.pullback.fst C.ι C.ι = Limits.pullback.snd C.ι C.ι :=
      (cancel_mono C.ι).mp Limits.pullback.condition
    rw [h]

private noncomputable def toSchemeInProof {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤)
    (hinf : C ⊓ U = ⊥) : X ⟶ (C.toScheme ⨿ U.toScheme) :=
  (openCoverInProof C U hsup).glueMorphisms (opensToScheme_2 C U) (limitsIdentity_2 C U hinf)

theorem isIsoLimits {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    IsIso (Limits.coprod.desc C.ι U.ι) := by
  have hC : C.ι ≫ toSchemeInProof C U hsup hinf = Limits.coprod.inl :=
    (openCoverInProof C U hsup).ι_glueMorphisms (opensToScheme_2 C U) (limitsIdentity_2 C U hinf) true
  have hU : U.ι ≫ toSchemeInProof C U hsup hinf = Limits.coprod.inr :=
    (openCoverInProof C U hsup).ι_glueMorphisms (opensToScheme_2 C U) (limitsIdentity_2 C U hinf) false
  refine ⟨⟨toSchemeInProof C U hsup hinf, ?_, ?_⟩⟩
  · apply Limits.coprod.hom_ext
    · rw [← Category.assoc, Limits.coprod.inl_desc, hC, Category.comp_id]
    · rw [← Category.assoc, Limits.coprod.inr_desc, hU, Category.comp_id]
  · apply (openCoverInProof C U hsup).hom_ext
    have hkeyImpl : ∀ b : Bool,
        (opensInProof_7 C U b).ι ≫ (toSchemeInProof C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι)
          = (opensInProof_7 C U b).ι ≫ 𝟙 X := by
      intro b
      cases b
      · show U.ι ≫ (toSchemeInProof C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = U.ι ≫ 𝟙 X
        rw [← Category.assoc, hU, Limits.coprod.inr_desc, Category.comp_id]
      · show C.ι ≫ (toSchemeInProof C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = C.ι ≫ 𝟙 X
        rw [← Category.assoc, hC, Limits.coprod.inl_desc, Category.comp_id]
    exact hkeyImpl

theorem isIsoLimits_2 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    IsIso (Limits.coprod.desc C.ι (opensInProof_6 C hC).ι) :=
  isIsoLimits C (opensInProof_6 C hC) (opensEqTop C hC) (opensEqBot C hC)

theorem limitsIdentity {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    ∃ e : (C.toScheme ⨿ U.toScheme) ≅ X, e.hom = Limits.coprod.desc C.ι U.ι :=
  ⟨@asIso _ _ _ _ _ (isIsoLimits C U hsup hinf), rfl⟩

theorem isIsoLimits_3 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (Limits.coprod.desc U.ι V.ι) :=
  isIsoLimits U V h.sup_eq_top h.inf_eq_bot

theorem limitsIdentity_4 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : (U.toScheme ⨿ V.toScheme) ≅ X, e.hom = Limits.coprod.desc U.ι V.ι :=
  limitsIdentity U V h.sup_eq_top h.inf_eq_bot

theorem limitsIdentity_3 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : X ≅ (U.toScheme ⨿ V.toScheme),
      e.inv = Limits.coprod.desc U.ι V.ι ∧ U.ι ≫ e.hom = Limits.coprod.inl ∧
        V.ι ≫ e.hom = Limits.coprod.inr := by
  obtain ⟨e, he⟩ := limitsIdentity_4 U V h
  refine ⟨e.symm, he, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inr_desc]

end FunctorialResolution
