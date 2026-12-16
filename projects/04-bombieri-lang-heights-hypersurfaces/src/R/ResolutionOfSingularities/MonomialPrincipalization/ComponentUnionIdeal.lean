import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.OpenSubschemeKer
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CoordinateSubspaceIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialCenterGeometry

theorem isClosed_sUnion_intersectionComponents (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ intersectionComponents T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (intersectionComponentsBoundary T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => isClosed_of_mem_intersectionComponents T.boundary J C (h𝒞 hC))

theorem isClosed_componentUnionOpens (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ intersectionComponents T.boundary J)
    (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((componentUnionOpens T.boundary J 𝒞 hopImpl : Set ↥(intersectionIdeal T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := isClosed_sUnion_intersectionComponents T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((intersectionIdeal T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem componentUnionIdeal_eq_openSubschemeKer (T : MarkedIdealWithBoundary.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    componentUnionIdeal T.boundary J 𝒞 hopImpl
      = openSubschemeKer (intersectionIdeal T.boundary J) (componentUnionOpens T.boundary J 𝒞 hopImpl) := by
  rw [componentUnionIdeal_eq_ker, openSubschemeKer_eq_ker]

theorem center_smooth : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ intersectionComponents T.boundary J,
        ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((componentUnionIdeal T.boundary J 𝒞 hopImpl).subschemeι ≫ T.objSpec) := by
  intro T hT J 𝒞 h𝒞 hopImpl
  have hsmImpl : AlgebraicGeometry.Smooth ((intersectionIdeal T.boundary J).subschemeι ≫ T.objSpec) :=
    MonomialChart.markedIdealWithBoundaryIs T hT J
  rw [componentUnionIdeal_eq_openSubschemeKer T J 𝒞 hopImpl]
  exact smoothOpenSubschemeKer (intersectionIdeal T.boundary J)
    (componentUnionOpens T.boundary J 𝒞 hopImpl)
    (isClosed_componentUnionOpens T hT J 𝒞 h𝒞 hopImpl) T.objSpec

theorem center_snc : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ intersectionComponents T.boundary J,
        ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          HasStrictNormalCrossingsWith T.objSpec (componentUnionIdeal T.boundary J 𝒞 hopImpl) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 hopImpl
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro x hx
  have hWcl : IsClosed
      ((componentUnionOpens T.boundary J 𝒞 hopImpl : Set ↥(intersectionIdeal T.boundary J).subscheme)) :=
    isClosed_componentUnionOpens T hT J 𝒞 h𝒞 hopImpl
  have hce : componentUnionIdeal T.boundary J 𝒞 hopImpl
      = openSubschemeKer (intersectionIdeal T.boundary J) (componentUnionOpens T.boundary J 𝒞 hopImpl) :=
    componentUnionIdeal_eq_openSubschemeKer T J 𝒞 hopImpl
  have hximg : x ∈ ⇑(intersectionIdeal T.boundary J).subschemeι.base ''
      ((componentUnionOpens T.boundary J 𝒞 hopImpl : Set ↥(intersectionIdeal T.boundary J).subscheme)) := by
    rw [← support_openSubschemeKer (intersectionIdeal T.boundary J)
      (componentUnionOpens T.boundary J 𝒞 hopImpl) hWcl, ← hce]
    exact hx
  obtain ⟨U₁, hHnoneHsome, hU₁⟩ := subschemeLeW (intersectionIdeal T.boundary J)
    (componentUnionOpens T.boundary J 𝒞 hopImpl) x hximg
  obtain ⟨U₀, hBoundaryGet, m, c₀, a, ha1Impl, ha2Impl, ha3Impl⟩ :=
    (((inStrictNormalCrossingPosition_iff T.objSpec T.boundary).mp hT.sncImpl).2 x).exists_etaleChart
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨hBoundaryGet, hHnoneHsome⟩
  have hxsupp : x ∈ ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← componentUnionIdeal_support_eq_sUnion T hT J 𝒞 h𝒞 hopImpl]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : restrictIdeal (intersectionIdeal T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) :=
    MonomialChart.restrictIdeal_biSup_finset (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : restrictIdeal (componentUnionIdeal T.boundary J 𝒞 hopImpl) (U₀ ⊓ U₁)
      = restrictIdeal (intersectionIdeal T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact restrictIdeal_openSubschemeKer_of_preimage_le (intersectionIdeal T.boundary J)
      (componentUnionOpens T.boundary J 𝒞 hopImpl) hWcl (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have hJsome : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        restrictIdeal_eq_top_of_le (T.boundary.get j) inf_le_left
          (ha2Impl (j : ℕ) j.isLt hn)
      have hle : restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, restrictIdeal (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          restrictIdeal (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have htop' : restrictIdeal (intersectionIdeal T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.xNotMemSupport_2 (intersectionIdeal T.boundary J)
        htop' hxV hxsupp
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.restrictImpl (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := hJsome j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      restrictIdeal_eq_restrict_coordIdeal_of_le inf_le_left c₀ (T.boundary.get j) {t}
        (ha3Impl (j : ℕ) j.isLt t hat)⟩
  have key2Impl : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.restrictImpl (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t}
        = restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (restrictIdeal_eq_restrict_coordIdeal_of_le inf_le_left c₀ (T.boundary.get j) {t}
      (ha3Impl (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.restrictImpl (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, ha1Impl, ?_, ?_, ?_⟩
  · intro i hi hinImpl
    exact restrictIdeal_eq_top_of_le _ inf_le_left (ha2Impl i hi hinImpl)
  · intro i hi t hitImpl
    exact restrictIdeal_eq_restrict_coordIdeal_of_le inf_le_left c₀ _ {t} (ha3Impl i hi t hitImpl)
  · rw [h4, hbs, MonomialChart.coordIdeal_eq_biSup_singleton T.objSpec (U₀ ⊓ U₁) m
      (c₀.restrictImpl (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.restrictImpl (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := key2Impl t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end MonomialCenterGeometry

end FunctorialResolution

end
