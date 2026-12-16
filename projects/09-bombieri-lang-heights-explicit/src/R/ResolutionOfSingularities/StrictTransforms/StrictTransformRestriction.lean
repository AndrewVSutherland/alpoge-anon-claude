import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.StrictTransforms.Saturation
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformSubscheme
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformFlatBaseChange
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem ker_le_ker_of_comp_eq {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem comap_strictTransform_of_iso {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (isLocallyGeneratedByNonZeroDivisor_12 : IsLocallyGeneratedByNonZeroDivisor (Z.comap π))
    [QuasiCompact (strictTransformOpensToScheme π Z D)]
    [QuasiCompact (strictTransformOpensToScheme (f.hom ≫ π) Z D)] :
    (strictTransform π Z D).comap f.hom = strictTransform (f.hom ≫ π) Z D := by
  have hRHSImpl : strictTransform (f.hom ≫ π) Z D
      = strictTransform f.hom (Z.comap π) (D.comap π) :=
    strictTransform_eq_of_comap_eq (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.exists_iso_subscheme_comap_of_isIso f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ strictTransformOpens π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : strictTransformOpens f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ strictTransformOpens π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have hComapSubscheme : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hComapSubscheme_2 : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, hComapSubscheme]
  have hinvle : strictTransformOpens π Z D
      ≤ inv m₀ ⁻¹ᵁ strictTransformOpens f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ strictTransformOpens π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ strictTransformOpens π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have hfac1 : (Scheme.Hom.resLE m₀ (strictTransformOpens π Z D)
        (strictTransformOpens f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (strictTransformOpensToScheme π Z D ≫ inv f.hom)
      = strictTransformOpensToScheme f.hom (Z.comap π) (D.comap π) := by
    rw [schemeIdentity_5 π Z D,
      schemeIdentity_5 f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, hComapSubscheme]
  have hfac2 : (Scheme.Hom.resLE (inv m₀)
        (strictTransformOpens f.hom (Z.comap π) (D.comap π))
        (strictTransformOpens π Z D) hinvle)
      ≫ strictTransformOpensToScheme f.hom (Z.comap π) (D.comap π)
      = strictTransformOpensToScheme π Z D ≫ inv f.hom := by
    rw [schemeIdentity_5 f.hom (Z.comap π) (D.comap π),
      schemeIdentity_5 π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, hComapSubscheme_2, Category.assoc]
  have hcomp : (strictTransformOpensToScheme π Z D ≫ inv f.hom) ≫ f.hom
      = strictTransformOpensToScheme π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (strictTransformOpensToScheme π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((strictTransformOpensToScheme π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := comap_ker_comp_of_isOpenImmersion
    (strictTransformOpensToScheme π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [hRHSImpl, strictTransformEqKer_2 π Z D, hL,
    strictTransformEqKer_2 f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (ker_le_ker_of_comp_eq _ _ _ hfac1) (ker_le_ker_of_comp_eq _ _ _ hfac2)

theorem exists_iso_subscheme_of_ker_eq_strictTransform {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hkerImpl : Scheme.Hom.ker ι₁ = strictTransform π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (strictTransform π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ strictTransformSubschemeLift π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have hkH : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hkT : (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = strictTransform π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hkH) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hkH)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu hkH.symm
  have hu₁ : IsClosedImmersion.lift (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (hkT.trans hkerImpl.symm)) ≫
      (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (hkT.trans hkerImpl.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (hkerImpl.trans hkT.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq hkH)),
    asIso (IsClosedImmersion.lift (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (hkT.trans hkerImpl.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    strictTransformSubschemeLiftEq π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem comap_strictTransform_of_closedImmersion_commSq {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hkerImpl : Scheme.Hom.ker ι₁ = strictTransform π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (Scheme.Hom.ker ι :: E))
    (hHZ : Scheme.Hom.ker ι ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (strictTransform π Z D).comap ι₁ =
      strictTransform ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    exists_iso_subscheme_of_ker_eq_strictTransform π Z ι ι₁ ρ hsq hkerImpl
  have : IsLocallyNoetherian (strictTransform π Z (Scheme.Hom.ker ι)).subscheme :=
    isLocallyNoetherian_subscheme _
  have hq := isBlowupAlongIdealSheaf_strictTransformSubschemeLift π Z (Scheme.Hom.ker ι) hπ
  have hfinalImpl : (e₁.hom ≫ strictTransformSubschemeLift π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, strictTransformSubschemeLiftEq, ← Category.assoc, he₁, hsq]
  have hmainImpl := comap_strictTransform_eq_strictTransformSubschemeLift p π Z (Scheme.Hom.ker ι) E hsnc hHZ hπ D hD
  have h1 : (strictTransform π Z D).comap ι₁
      = ((strictTransform π Z D).comap
          (strictTransform π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, hmainImpl, comap_strictTransform_of_iso
    (strictTransformSubschemeLift π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine strictTransform_eq_of_comap_eq _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hfinalImpl]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hfinalImpl]

theorem comap_exceptionalIdeal_of_commSq {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (idealSheafData π Z).comap ι₁ = idealSheafData ρ (Z.comap ι) := by
  rw [comapIdentity_3, comapIdentity_3, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem map_comap_strictTransform_append_exceptionalIdeal {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (hkerImpl : Scheme.Hom.ker ι₁ = strictTransform π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (Scheme.Hom.ker ι :: E))
    (hHZ : Scheme.Hom.ker ι ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z) :
    (List.map (strictTransform π Z) E ++ [idealSheafData π Z]).map
        (fun A => A.comap ι₁) =
      List.map (strictTransform ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [idealSheafData ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact comap_strictTransform_of_closedImmersion_commSq p π Z ι ι₁ ρ hsq hkerImpl E hsnc hHZ hπ D hD
  · rw [comap_exceptionalIdeal_of_commSq π ι ι₁ ρ hsq Z]

end FunctorialResolution

end
