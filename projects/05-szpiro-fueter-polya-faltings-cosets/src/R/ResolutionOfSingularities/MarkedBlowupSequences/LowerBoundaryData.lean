import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.OfSingleBlowup
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace FunctorialResolution

namespace DivisorReduction

noncomputable abbrev lowerIdealWithoutBlowup (T : MarkedIdealWithBoundary.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev lowerBoundaryWithoutBlowup (T : MarkedIdealWithBoundary.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem lowerBoundaryWithoutBlowup_eq (T : MarkedIdealWithBoundary.{u}) : lowerBoundaryWithoutBlowup T = T.boundary := by
  simp [lowerBoundaryWithoutBlowup]

noncomputable abbrev lowerIdealAfterBlowup (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  residualByPow ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)) T.mult

noncomputable abbrev lowerBoundaryAfterBlowup (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (strictTransform (𝟙 T.scheme) (containedComponentsIdeal T j hj)) ++
    [idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)]

noncomputable def ambientTowerOfLowerResolution (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersContainNoComponent) :
    BlowupSequenceData T.scheme :=
  letI := hdn.2
  ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
    hres hno hpr

theorem containedComponentsIdealEqScheme (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}) :
    containedComponentsIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  containedComponentsIdeal_eq_ker T j hj h

theorem containedComponentsIdeal_eq_top_of_not_isOpen_setOf_connectedComponent (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}) :
    containedComponentsIdeal T j hj = ⊤ :=
  containedComponentsIdeal_eq_top_of_not_isOpen T j hj h

theorem divisorReductionSeq_eq_of_containedComponentsIdeal_eq_top (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZImpl : containedComponentsIdeal T j hj = ⊤)
    (hdn : (restrictToBoundaryDivisor T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj (lowerIdealWithoutBlowup T)
      (lowerBoundaryWithoutBlowup T)) hdn.1)).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (ambientTowerOfLowerResolution hres hno T alg j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) hdn hpr).IsMarked
      T.objSpec T.ideal T.mult T.boundary) :
    polynomialIdentity_2 hres hno T alg j =
      ((ambientTowerOfLowerResolution hres hno T alg j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) hdn hpr).toMarkedBlowupSequenceData
        T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups := by
  have := hdn.2
  refine (divisorReductionSeq_eq_liftSeqFromDivisor_of_eq_top hres hno T alg j hj hcs hZImpl).trans ?_
  exact liftSeqFromDivisor_eq_toMarkedSequence hres hno T alg j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) id
    hdn.1 hpr hmkImpl

theorem divisorReductionSeq_eq_of_isBlowupAlongIdealSheaf (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZImpl : containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj))
    (hdn : (restrictToBoundaryDivisor T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj))
        hdn.1)).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
        (ambientTowerOfLowerResolution hres hno T alg j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
          hdn hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    polynomialIdentity_2 hres hno T alg j =
      ((BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
          (ambientTowerOfLowerResolution hres hno T alg j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
            hdn hpr)).toMarkedBlowupSequenceData
        T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups := by
  have := hdn.2
  refine (divisorReductionSeq_eq_liftSeqFromDivisor_prepend hres hno T alg j hj hcs hZImpl hb).trans ?_
  exact liftSeqFromDivisor_eq_toMarkedSequence hres hno T alg j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
    (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb) hdn.1 hpr hmkImpl

end DivisorReduction

end FunctorialResolution
