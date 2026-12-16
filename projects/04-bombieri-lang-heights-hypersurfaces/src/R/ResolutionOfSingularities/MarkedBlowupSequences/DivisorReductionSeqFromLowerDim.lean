import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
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

namespace BlowupSequenceData

def prependSchemeAt {X : Scheme.{u}} (d : BlowupSequenceData X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def prependMapImpl {X : Scheme.{u}} (d : BlowupSequenceData X) :
    (i : ℕ) → d.prependSchemeAt (i + 1) ⟶ d.prependSchemeAt i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def prependCenter {X : Scheme.{u}} (d : BlowupSequenceData X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.prependSchemeAt i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem isBlowupAlongIdealSheaf_prependMap {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (d : BlowupSequenceData X) (i : ℕ) (hi : i < d.length + 1) :
    IsBlowupAlongIdealSheaf (d.prependMapImpl i) (d.prependCenter Z i) := by
  cases i with
  | zero =>
      have h := hZImpl.iso_hom_comp d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.isBlowup n (by omega)

def prependImpl {X : Scheme.{u}} (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (d : BlowupSequenceData X) : BlowupSequenceData X where
  length := d.length + 1
  obj := d.prependSchemeAt
  map := d.prependMapImpl
  isoZero := Iso.refl X
  center := d.prependCenter Z
  isBlowup := fun i hi => isBlowupAlongIdealSheaf_prependMap Z hZImpl d i hi

section boundaryInProof_7

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (d : BlowupSequenceData X)

@[simp] theorem prepend_length : (prependImpl Z hZImpl d).length = d.length + 1 := rfl

@[simp] theorem prepend_schemeAt_zero : (prependImpl Z hZImpl d).obj 0 = X := rfl

@[simp] theorem prepend_schemeAt_succ (n : ℕ) : (prependImpl Z hZImpl d).obj (n + 1) = d.obj n := rfl

@[simp] theorem prepend_blowupMorphism_zero : (prependImpl Z hZImpl d).map 0 = d.isoZero.hom := rfl

@[simp] theorem prepend_blowupMorphism_succ (n : ℕ) : (prependImpl Z hZImpl d).map (n + 1) = d.map n := rfl

@[simp] theorem prepend_isoObjZero : (prependImpl Z hZImpl d).isoZero = Iso.refl X := rfl

@[simp] theorem prepend_center_zero : (prependImpl Z hZImpl d).center 0 = Z := rfl

@[simp] theorem prepend_center_succ (n : ℕ) : (prependImpl Z hZImpl d).center (n + 1) = d.center n := rfl

end boundaryInProof_7

def CentersContainNoComponent {S : Scheme.{u}} (d : BlowupSequenceData S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end BlowupSequenceData

namespace DivisorReduction

def boundaryGet (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}

noncomputable def containedComponentsIdeal (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem containedComponentsIdeal_eq_ker (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}) :
    containedComponentsIdeal T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem containedComponentsIdeal_eq_top_of_not_isOpen (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderAtLeastLocus T.ideal T.mult}) :
    containedComponentsIdeal T j hj = ⊤ := by
  exact dif_neg h

noncomputable def restrictToBoundaryDivisor (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : MarkedIdealWithBoundary.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def sizeBound (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme) : T.SequenceOfBlowups_2 :=
  if hdn : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersContainNoComponent then
      if hmkImpl : (pre (ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
          hres hno hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary then
        ((pre (ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData
            hres hno hpr)).toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups
      else emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary
    else emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary
  else emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary

theorem liftSeqFromDivisor_eq_toMarkedSequence (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : (pre (ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData
        hres hno hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    sizeBound hres hno T alg j hj I₀ E₀ pre =
      ((pre (ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData
          hres hno hpr)).toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups := by
  have h1 : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos hmkImpl))

theorem sizeBoundEqEmptyMarkedSequenceOf (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    (h : ¬ ((restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    sizeBound hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  unfold sizeBound
  exact dif_neg h

theorem sizeBoundEqEmptyMarkedSequenceOf_2 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersContainNoComponent) :
    sizeBound hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  have hdn : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have hpr' : ¬ (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdn.1)).toBlowupSequenceData.CentersContainNoComponent := hpr
  unfold sizeBound
  rw [dif_pos hdn, dif_neg hpr']

theorem sizeBoundEqEmptyMarkedSequenceOf_3 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : BlowupSequenceData T.scheme → BlowupSequenceData T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence
      (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData.CentersContainNoComponent)
    (hmkImpl : ¬ (pre (ambientBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence (alg (restrictToBoundaryDivisor T j hj I₀ E₀) hdim)).toBlowupSequenceData
        hres hno hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary) :
    sizeBound hres hno T alg j hj I₀ E₀ pre =
      emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  have h1 : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg hmkImpl))

noncomputable def polynomialIdentity_2 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) : T.SequenceOfBlowups_2 :=
  if hj : j < T.boundary.length then
    if orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme) then
      emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary
    else
      if containedComponentsIdeal T j hj = ⊤ then
        sizeBound hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj) then
          sizeBound hres hno T alg j hj
            (residualByPow ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (strictTransform (𝟙 T.scheme) (containedComponentsIdeal T j hj)) ++
              [idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)])
            (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb)
        else emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary
  else emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary

theorem polynomialIdentityEqEmptyMarked_2 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    polynomialIdentity_2 hres hno T alg j = emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  unfold polynomialIdentity_2
  exact dif_neg hj

theorem divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    polynomialIdentity_2 hres hno T alg j = emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  unfold polynomialIdentity_2
  rw [dif_pos hj, if_pos hcs]

theorem divisorReductionSeq_eq_liftSeqFromDivisor_of_eq_top (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZImpl : containedComponentsIdeal T j hj = ⊤) :
    polynomialIdentity_2 hres hno T alg j =
      sizeBound hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold polynomialIdentity_2
  rw [dif_pos hj, if_neg hcs, if_pos hZImpl]

theorem divisorReductionSeq_eq_liftSeqFromDivisor_prepend (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZImpl : containedComponentsIdeal T j hj ≠ ⊤) (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj)) :
    polynomialIdentity_2 hres hno T alg j =
      sizeBound hres hno T alg j hj
        (residualByPow ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (strictTransform (𝟙 T.scheme) (containedComponentsIdeal T j hj)) ++
          [idealSheafData (𝟙 T.scheme) (containedComponentsIdeal T j hj)])
        (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb) := by
  unfold polynomialIdentity_2
  rw [dif_pos hj, if_neg hcs, if_neg hZImpl, dif_pos hb]

theorem polynomialIdentityEqEmptyMarked (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (hZImpl : containedComponentsIdeal T j hj ≠ ⊤) (hb : ¬ IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj)) :
    polynomialIdentity_2 hres hno T alg j = emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary := by
  unfold polynomialIdentity_2
  rw [dif_pos hj, if_neg hcs, if_neg hZImpl, dif_neg hb]

noncomputable def divisorReductionSeqFromLowerDim (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) : T.SequenceOfBlowups_2 :=
  polynomialIdentity_2 hres hno T alg j

theorem divisorReductionSeqFromLowerDimEq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    (alg : ∀ S : MarkedIdealWithBoundary.{u}, S.dim < T.dim → S.SequenceOfBlowups_2) (j : ℕ) :
    divisorReductionSeqFromLowerDim hres hno T alg j = polynomialIdentity_2 hres hno T alg j := rfl

end DivisorReduction

end FunctorialResolution
