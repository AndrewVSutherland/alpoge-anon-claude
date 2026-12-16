import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.BlowupIsoOffCenter
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.BlowupChart
import R.ResolutionOfSingularities.StrictTransforms.BlowupChartComputations
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.EmbeddedResolution.AffineSpaceSmooth
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem hasStrictNormalCrossingsWith_exceptionalIdeal (hZImpl : HasStrictNormalCrossingsWith p Z E) (hπ : IsBlowupAlongIdealSheaf π Z) :
    HasStrictNormalCrossingsWith (π ≫ p) (idealSheafData π Z) [] := by
  rw [hasStrictNormalCrossingsWith_iff]
  intro x hx
  rw [comapIdentity_3] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hZImpl.exists_etaleChart hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZU x hxU
  refine ⟨(blowupChartOfIsBlowup π c S hπ hZU s hs).domain, hxs, m,
    (blowupChartOfIsBlowup π c S hπ hZU s hs).chartImpl, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact BlowupChart.restrictIdeal_exceptionalIdeal
      (blowupChartOfIsBlowup π c S hπ hZU s hs) Z hs hZU

theorem isSmoothDivisor_exceptionalIdeal (hZImpl : HasStrictNormalCrossingsWith p Z E) (hπ : IsBlowupAlongIdealSheaf π Z) :
    IsSmoothDivisor (π ≫ p) (idealSheafData π Z) := by
  have hsmooth : Smooth ((idealSheafData π Z).subschemeι ≫ (π ≫ p)) :=
    smoothSubscheme (idealSheafData π Z) []
      (hasStrictNormalCrossingsWith_exceptionalIdeal hZImpl hπ)
  have hcart : IsLocallyGeneratedByNonZeroDivisor (idealSheafData π Z) := by
    rw [comapIdentity_3]
    exact hπ.1
  exact (isSmoothDivisor_iff (π ≫ p) (idealSheafData π Z)).mpr ⟨hcart, hsmooth⟩

private theorem smoothInProof_16 {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : EtaleChart q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.isEtale
  have hsmImpl : Smooth c.map := inferInstance
  have hsa : Smooth (affineSpaceFinToSpec K n) := affineSpaceIsSmooth K n
  rw [← c.comp_struct]
  infer_instance

theorem smooth_comp_of_isBlowupAlongIdealSheaf [Smooth p] (hZImpl : HasStrictNormalCrossingsWith p Z E) (hπ : IsBlowupAlongIdealSheaf π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hZImpl.exists_etaleChart hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZU x hxU
      exact ⟨(blowupChartOfIsBlowup π c S hπ hZU s hs).domain, hxB,
        smoothInProof_16 (blowupChartOfIsBlowup π c S hπ hZU s hs).chartImpl⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        blowupIsIsoOffCenter X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU hsmImpl using key
  have hUtop : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact smooth_of_iSup_eq_top (π ≫ p) U hUtop hsmImpl

theorem isSmoothDivisor_2
    (hZImpl : HasStrictNormalCrossingsWith p Z ([] : List X.IdealSheafData)) (hπ : IsBlowupAlongIdealSheaf π Z) :
    IsSmoothDivisor (π ≫ p) (idealSheafData π Z) :=
  isSmoothDivisor_exceptionalIdeal hZImpl hπ

theorem smoothInProof_20 [Smooth p]
    (hZImpl : HasStrictNormalCrossingsWith p Z ([] : List X.IdealSheafData)) (hπ : IsBlowupAlongIdealSheaf π Z) :
    Smooth (π ≫ p) :=
  smooth_comp_of_isBlowupAlongIdealSheaf hZImpl hπ

end FunctorialResolution
