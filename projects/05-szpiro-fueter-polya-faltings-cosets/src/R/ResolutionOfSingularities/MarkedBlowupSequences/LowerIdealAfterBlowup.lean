import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictNormalCrossingsBlowup
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsWithoutUnitIdeals
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.StrictTransforms.ClopenStrictTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransformRestriction
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupMarked
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransformBasic
import R.ResolutionOfSingularities.DerivativeIdeals.DerivBalancedFactor
import R.ResolutionOfSingularities.MarkedBlowupSequences.GoingUpInvariantOnOpens
import R.ResolutionOfSingularities.MarkedBlowupSequences.GoingUpInvariantInduction
import R.ResolutionOfSingularities.MarkedBlowupSequences.GoingUpInvariant
import R.ResolutionOfSingularities.MarkedBlowupSequences.RestrictedBlowupEmbedding
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientCenterImage
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbedding
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.OfSingleBlowup
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace DivisorReduction

private theorem filterNeTop_append_top {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : filterNeTop (L ++ [D]) = filterNeTop L := by
  subst hD
  unfold filterNeTop
  simp [List.filter_append]

private theorem comap_eq_self_of_eq_id {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem map_comap_id {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_comp_comp {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem map_comap_comp_comp {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem schemeIdentity_23 {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem schemeIdentity_20 {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (hZImpl : Z' = Z) (hJImpl : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst hZImpl
  subst hJImpl
  rfl

private def boundaryDivisorEmbedding (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (restrictTwistedToDivisor T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem lowerIdealAfterBlowup_eq_residualByPow_exceptionalIdeal (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerIdealAfterBlowup T j hj =
      residualByPow ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (idealSheafData (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)) T.mult :=
  rfl

private theorem lowerBoundaryAfterBlowup_eq_map_comap_id_append (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerBoundaryAfterBlowup T j hj =
      List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [idealSheafData (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)] :=
  rfl

private theorem restrictTwistedToDivisor_boundary (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (restrictTwistedToDivisor T j hj).boundary =
      List.map (fun D => D.comap (boundaryDivisorEmbedding T j hj))
        (List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)) :=
  rfl

private theorem exceptionalIdeal_pow_mul_eq_comap_of_eq_id {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (hJImpl : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    idealSheafData f Z ^ m * J = (I.comap g).comap f := by
  have h1 : idealSheafData f Z = Z := by
    rw [comapIdentity_3]
    exact comap_eq_self_of_eq_id Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_eq_self_of_eq_id I g hg]
    exact comap_eq_self_of_eq_id I f hf
  rw [h1, h2]
  exact hJImpl

private theorem support_subset_orderAtLeastLocus_comap_of_eq_id {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ orderAtLeastLocus I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ orderAtLeastLocus (I.comap g) m := by
  rw [comap_eq_self_of_eq_id I g hg]
  exact h

private theorem lowerIdealAfterBlowup_eq_residualByPow (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerIdealAfterBlowup T j hj = residualByPow T.ideal (containedComponentsIdeal T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : idealSheafData (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)
      = containedComponentsIdeal T j hj := by
    rw [comapIdentity_3]
    exact comap_eq_self_of_eq_id (containedComponentsIdeal T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [lowerIdealAfterBlowup_eq_residualByPow_exceptionalIdeal, h1, h2]

private theorem pow_mul_lowerIdealAfterBlowup_eq_ideal (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal) :
    containedComponentsIdeal T j hj ^ T.mult * lowerIdealAfterBlowup T j hj = T.ideal := by
  rw [lowerIdealAfterBlowup_eq_residualByPow]
  exact pow_mul_residualByPow T.ideal (containedComponentsIdeal T j hj) T.mult hfac

private theorem isDerivBalanced_lowerIdealAfterBlowup (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.Smooth T.objSpec] [AlgebraicGeometry.LocallyOfFiniteType T.objSpec]
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal_2 : IsDerivBalanced T.base T.objSpec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal) :
    IsDerivBalanced T.base T.objSpec (lowerIdealAfterBlowup T j hj) T.mult :=
  isDerivBalanced_of_pow_mul T.base T.objSpec (containedComponentsIdeal T j hj) T.ideal (lowerIdealAfterBlowup T j hj) T.mult
    (pow_mul_lowerIdealAfterBlowup_eq_ideal T j hj hfac).symm hordImpl hbal_2

private theorem structureMorphism_ambientBlowupSeq_eq_projectionToBase_comp (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) (t : ℕ) :
    ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).proj t)
        T.objSpec :=
  rfl

private def complContainedComponentsOnDivisor (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((restrictTwistedToDivisor T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (boundaryDivisorEmbedding T j hj).base).obj (containedComponentsIdeal T j hj).support.compl

private def complContainedComponentsAtSchemeZero (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2) : (s.toSequenceOfBlowups.schemeAt 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ complContainedComponentsOnDivisor T j hj

private theorem mem_complOpens_iff (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2) (x : ↥(s.toSequenceOfBlowups.schemeAt 0)) :
    x ∈ (complContainedComponentsAtSchemeZero T j hj s : Set ↥(s.toSequenceOfBlowups.schemeAt 0)) ↔
      (boundaryDivisorEmbedding T j hj (s.isoZero.hom x)) ∉ ((containedComponentsIdeal T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem isClosed_complOpens_of_isOpen (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((containedComponentsIdeal T j hj).support : Set ↥T.scheme))) :
    IsClosed ((complContainedComponentsAtSchemeZero T j hj s : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) := by
  have h1 : ((complContainedComponentsAtSchemeZero T j hj s : Set ↥(s.toSequenceOfBlowups.schemeAt 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(boundaryDivisorEmbedding T j hj) ⁻¹'
          ((containedComponentsIdeal T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem support_ideal_zero_subset_complOpens (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) ⊆
      ((complContainedComponentsAtSchemeZero T j hj s : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) := by
  intro x hx
  have hfacEq : T.ideal = containedComponentsIdeal T j hj ^ T.mult * lowerIdealAfterBlowup T j hj :=
    (pow_mul_lowerIdealAfterBlowup_eq_ideal T j hj hfac).symm
  have h1 : s.ideal 0 = ((restrictTwistedToDivisor T j hj).ideal).comap s.isoZero.hom := s.ideal_zero
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((restrictTwistedToDivisor T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap ..).1 hx
  have h3 : boundaryDivisorEmbedding T j hj (s.isoZero.hom x) ∈ ((lowerIdealAfterBlowup T j hj).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap ..).1 h2
  have hfin : (boundaryDivisorEmbedding T j hj (s.isoZero.hom x))
      ∉ ((containedComponentsIdeal T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact not_mem_support_of_mem_support_of_pow_mul (containedComponentsIdeal T j hj) T.ideal
      (lowerIdealAfterBlowup T j hj) T.mult hfacEq hordImpl hmem h3
  exact (mem_complOpens_iff T j hj s x).mpr hfin

private theorem inStrictNormalCrossingPosition_lowerBoundaryAfterBlowup (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (hsncT : InStrictNormalCrossingPosition T.objSpec T.boundary)
    (hsnc : HasStrictNormalCrossingsWith T.objSpec (containedComponentsIdeal T j hj) T.boundary) :
    InStrictNormalCrossingPosition T.objSpec (lowerBoundaryAfterBlowup T j hj) := by
  have hE : InStrictNormalCrossingPosition T.objSpec
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hsncT
  have hZE : HasStrictNormalCrossingsWith T.objSpec (containedComponentsIdeal T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hsnc
  have h := inStrictNormalCrossingPosition_strictTransform_append T.objSpec
    (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE hZE
  rw [CategoryTheory.Category.id_comp] at h
  rw [lowerBoundaryAfterBlowup_eq_map_comap_id_append]
  exact h

private theorem lt_length_lowerBoundaryAfterBlowup (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (lowerBoundaryAfterBlowup T j hj).length := by
  rw [lowerBoundaryAfterBlowup_eq_map_comap_id_append, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem lowerBoundaryAfterBlowup_eq_map_strictTransform_append (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerBoundaryAfterBlowup T j hj =
      List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
          T.boundary ++
        [idealSheafData (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)] := by
  rw [lowerBoundaryAfterBlowup_eq_map_comap_id_append, map_comap_id]

private theorem lt_length_map_strictTransform_boundary (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
      (containedComponentsIdeal T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem restrictedEmbedding_zero_eq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hres hno hpr
        (complContainedComponentsAtSchemeZero T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (boundaryDivisorEmbedding T j hj)) := by
  have e0 := embeddingIntoAmbient_zero hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr
  rw [restrictedEmbeddingEqIterated]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)) g) e0

private theorem comap_restrictedEmbedding_zero (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (D : T.scheme.IdealSheafData) :
    D.comap (restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hres hno hpr
        (complContainedComponentsAtSchemeZero T j hj s) 0) =
      ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (restrictedEmbedding_zero_eq hres hno T j hj s hpr)) ?_
  exact comap_comp_comp (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)) s.isoZero.hom (boundaryDivisorEmbedding T j hj) D

private theorem lowerBoundaryAfterBlowup_getElem_eq_ker_restrictedEmbedding (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    (lowerBoundaryAfterBlowup T j hj)[j]'(lt_length_lowerBoundaryAfterBlowup T j hj) =
      Scheme.Hom.ker (restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hres hno
        hpr (complContainedComponentsAtSchemeZero T j hj s) 0) := by
  have hL : (lowerBoundaryAfterBlowup T j hj)[j]'(lt_length_lowerBoundaryAfterBlowup T j hj)
      = strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [lowerBoundaryAfterBlowup_eq_map_strictTransform_append T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (lt_length_map_strictTransform_boundary T j hj), List.getElem_map]
  have hA : strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (complContainedComponentsOnDivisor T j hj)) (boundaryDivisorEmbedding T j hj)) := by
    rw [strictTransformEqKer, comapSubschemeIdentity, comapSubschemeEqComap]
    exact schemeIdentity_20 (containedComponentsIdeal T j hj) (T.boundary.get ⟨j, hj⟩)
      ((containedComponentsIdeal T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have hkerImpl : Scheme.Hom.ker (restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s
        hres hno hpr (complContainedComponentsAtSchemeZero T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (complContainedComponentsOnDivisor T j hj)) (boundaryDivisorEmbedding T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (restrictedEmbedding_zero_eq hres hno T j hj s hpr)) ?_
    exact schemeIdentity_23 s.isoZero (complContainedComponentsOnDivisor T j hj) (boundaryDivisorEmbedding T j hj)
  rw [hL, hA]
  exact hkerImpl.symm

private theorem filterNeTop_comap_restrictedEmbedding_eraseIdx (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    filterNeTop (List.map (fun D => D.comap (restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj)
          (lowerBoundaryAfterBlowup T j hj) s hres hno hpr (complContainedComponentsAtSchemeZero T j hj s) 0))
        ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)) =
      filterNeTop (List.map (fun D => D.comap (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (lowerBoundaryAfterBlowup T j hj).eraseIdx j
      = (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
            (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j ++
        [idealSheafData (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj)] := by
    rw [lowerBoundaryAfterBlowup_eq_map_strictTransform_append T j hj,
      List.eraseIdx_append_of_lt_length (lt_length_map_strictTransform_boundary T j hj)]
  have hlen : ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
      (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (lt_length_map_strictTransform_boundary T j hj), List.length_map]
  have htake : List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)
      = (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (restrictTwistedToDivisor T j hj).boundary =
      List.map (fun D => D.comap (boundaryDivisorEmbedding T j hj))
        ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [restrictTwistedToDivisor_boundary, htake]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (boundaryDivisorEmbedding T j hj))
        ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (restrictTwistedToDivisor T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have hB0' : List.map (fun D => D.comap (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
          ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
            (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact map_comap_comp_comp (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)) s.isoZero.hom
      (boundaryDivisorEmbedding T j hj) _
  have htop' : (((idealSheafData (CategoryTheory.CategoryStruct.id T.scheme)
        (containedComponentsIdeal T j hj)).comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)) = ⊤ := by
    rw [comapIdentity_3, Scheme.IdealSheafData.comap_id]
    exact (FunctorialResolution.restrictIdeal_eq_top_iff_forall_notMem_support
      (((containedComponentsIdeal T j hj).comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom)
      (complContainedComponentsAtSchemeZero T j hj s)).mpr
      (fun x hx hmem => ((mem_complOpens_iff T j hj s x).mp hx)
        ((Scheme.IdealSheafData.mem_support_comap ..).1
          ((Scheme.IdealSheafData.mem_support_comap ..).1 hmem)))
  have hfunImpl : (fun D : T.scheme.IdealSheafData =>
        D.comap (restrictedEmbedding T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hres hno hpr
          (complContainedComponentsAtSchemeZero T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s))) :=
    funext (fun D => comap_restrictedEmbedding_zero hres hno T j hj s hpr D)
  have key : filterNeTop (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
        ((lowerBoundaryAfterBlowup T j hj).eraseIdx j))
      = filterNeTop (List.map (fun D => D.comap (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
          ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s)))
            ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
              (containedComponentsIdeal T j hj)) T.boundary).eraseIdx j)
          ++ [(((idealSheafData (CategoryTheory.CategoryStruct.id T.scheme)
              (containedComponentsIdeal T j hj)).comap (boundaryDivisorEmbedding T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (complContainedComponentsAtSchemeZero T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, filterNeTop_append_top _ _ htop']
    exact congrArg filterNeTop hB0'.symm
  refine Eq.trans (congrArg (fun f => filterNeTop
    (List.map f ((lowerBoundaryAfterBlowup T j hj).eraseIdx j))) hfunImpl) ?_
  exact key

theorem goingUpInvariantOnOpen_of_le (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.objSpec]
    [AlgebraicGeometry.LocallyOfFiniteType T.objSpec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (U₀ : (s.toSequenceOfBlowups.schemeAt 0).Opens)
    (hbal_2 : IsDerivBalanced T.base T.objSpec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictToBoundaryDivisor T j hj I₀ E₀).IsAdmissibleImpl) (hlift : StrictNormalCrossingsLiftFromDivisor.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toSequenceOfBlowups.schemeAt 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) ⊆
      (U₀ : Set ↥(s.toSequenceOfBlowups.schemeAt 0)))
    (distInProof_12 : InStrictNormalCrossingPosition T.objSpec E₀) (hjE : j < E₀.length)
    (hgetImpl : E₀[j] = Scheme.Hom.ker (restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : filterNeTop
        (List.map (fun D => D.comap (restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      filterNeTop (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    GoingUpInvariantOnOpen hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact goingUpInvariantOnOpen_zero hres hno T j hj I₀ E₀ s hpr U₀ distInProof_12 hjE hgetImpl hcmp
  | succ n ih =>
      exact GoingUpInvariantOnOpen.succImpl (ih (Nat.le_of_succ_le ht)) hbal_2 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem exists_isClosed_opens_goingUpInvariantOnOpen (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : StrictNormalCrossingsLiftFromDivisor.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal_2 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsDerivBalanced T.base T.objSpec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hasStrictNormalCrossingsWith_6 : containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (hVlow : (restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (algebraicGeometrySmooth_24 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (containedComponentsIdeal T j hj).subschemeι T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec (containedComponentsIdeal T j hj) T.boundary)
    (containedComponentsIdeal_2 : ((containedComponentsIdeal T j hj).support : Set ↥T.scheme) ⊆ orderAtLeastLocus T.ideal T.mult)
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((containedComponentsIdeal T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toSequenceOfBlowups.schemeAt 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toSequenceOfBlowups.schemeAt 0)) ⊆
        (U₀ : Set ↥(s.toSequenceOfBlowups.schemeAt 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
        IsDerivBalanced T.base T.objSpec (lowerIdealAfterBlowup T j hj) T.mult) ∧
      (∀ [derivLeAlgebraicGeometry_2 : AlgebraicGeometry.Smooth T.objSpec]
         [derivLeAlgebraicGeometry : AlgebraicGeometry.LocallyOfFiniteType T.objSpec]
         [charZeroBase_2 : CharZero T.base],
        ∀ t ≤ s.length,
          GoingUpInvariantOnOpen hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, hsmT, hsncT⟩ := id hV
  refine ⟨complContainedComponentsAtSchemeZero T j hj s, isClosed_complOpens_of_isOpen T j hj s hopen,
    support_ideal_zero_subset_complOpens T j hj s hordImpl hfac, ?_, ?_⟩
  · intro instFt
    have : AlgebraicGeometry.Smooth T.objSpec := hsmT
    exact isDerivBalanced_lowerIdealAfterBlowup T hordImpl hbal_2 j hj hfac
  · intro hsmoothImpl instFt instCh t ht
    have : AlgebraicGeometry.Smooth T.objSpec := hsmoothImpl
    have : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := instFt
    have : CharZero T.base := instCh
    exact goingUpInvariantOnOpen_of_le hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr
      (complContainedComponentsAtSchemeZero T j hj s) (isDerivBalanced_lowerIdealAfterBlowup T hordImpl hbal_2 j hj hfac) hm hVlow hlift
      (isClosed_complOpens_of_isOpen T j hj s hopen) (support_ideal_zero_subset_complOpens T j hj s hordImpl hfac)
      (inStrictNormalCrossingPosition_lowerBoundaryAfterBlowup T j hj hb hsncT hsnc) (lt_length_lowerBoundaryAfterBlowup T j hj)
      (lowerBoundaryAfterBlowup_getElem_eq_ker_restrictedEmbedding hres hno T j hj s hpr)
      (filterNeTop_comap_restrictedEmbedding_eraseIdx hres hno T j hj s hpr) t ht

theorem controlledTransform_prepend_ambientBlowupSeq_one (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
          (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).controlledTransform
        T.ideal T.mult 1 =
      (lowerIdealAfterBlowup T j hj).comap
        (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
          s hpr).isoZero.hom := by
  rw [BlowupSequenceData.controlledTransform_succ, BlowupSequenceData.controlledTransform_zero, BlowupSequenceData.prepend_isoObjZero,
    BlowupSequenceData.prepend_blowupMorphism_zero, BlowupSequenceData.prepend_center_zero]
  exact (Scheme.IdealSheafData.comap_id (lowerIdealAfterBlowup T j hj)).symm

theorem boundary_prepend_ambientBlowupSeq_one (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
          (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).boundaryFrom
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr).isoZero.hom)
        (lowerBoundaryAfterBlowup T j hj) := by
  rw [BlowupSequenceData.boundary_succ_2, BlowupSequenceData.boundary_zeroImpl, BlowupSequenceData.prepend_isoObjZero,
    BlowupSequenceData.prepend_blowupMorphism_zero, BlowupSequenceData.prepend_center_zero]
  exact (map_comap_id (lowerBoundaryAfterBlowup T j hj)).symm

theorem isMarked_prepend_ambientBlowupSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : StrictNormalCrossingsLiftFromDivisor.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal_2 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsDerivBalanced T.base T.objSpec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hZImpl : containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (hVlow : (restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hsmImpl : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (containedComponentsIdeal T j hj).subschemeι T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec (containedComponentsIdeal T j hj) T.boundary)
    (hsup : ((containedComponentsIdeal T j hj).support : Set ↥T.scheme) ⊆ orderAtLeastLocus T.ideal T.mult)
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((containedComponentsIdeal T j hj).support : Set ↥T.scheme))) :
    (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
        (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj)
          (lowerBoundaryAfterBlowup T j hj) s hpr)).IsMarked T.objSpec T.ideal T.mult T.boundary := by
  obtain ⟨U₀, hUcl, hUsupp, hbalLow, hinv⟩ :=
    exists_isClosed_opens_goingUpInvariantOnOpen hres hno hlift T hV hordImpl hbal_2 j hj hZImpl hb hVlow s hpr hsmImpl hsnc
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, hsmT, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hft
  have : AlgebraicGeometry.Smooth T.objSpec := hsmT
  obtain ⟨Jfac, hJfac⟩ := hfac
  have hctrl1 := controlledTransform_prepend_ambientBlowupSeq_one hres hno T j hj hb s hpr
  have hbdry1 := boundary_prepend_ambientBlowupSeq_one hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
        (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).proj 0)
      T.objSpec = T.objSpec := by
    rw [BlowupSequenceData.projectionToBase_prepend_zero]
    exact CategoryTheory.Category.id_comp T.objSpec
  have hlen : (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
      (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).length
      = s.length + 1 := by
    rw [BlowupSequenceData.prepend_length, ambientBlowupSeq_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨Jfac, ?_⟩
        rw [BlowupSequenceData.prepend_blowupMorphism_zero, BlowupSequenceData.prepend_center_zero,
          BlowupSequenceData.controlledTransform_zero, BlowupSequenceData.prepend_isoObjZero]
        exact exceptionalIdeal_pow_mul_eq_comap_of_eq_id T.ideal (containedComponentsIdeal T j hj) Jfac T.mult hJfac _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prepend_blowupMorphism_succ, BlowupSequenceData.prepend_center_succ,
          BlowupSequenceData.controlledTransform_prepend_succ (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)
            T.ideal (lowerIdealAfterBlowup T j hj) T.mult hctrl1 n]
        exact (hinv (n + 1) hn).ambientBlowupSeqIdentity n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [BlowupSequenceData.prepend_center_zero, BlowupSequenceData.controlledTransform_zero,
          BlowupSequenceData.prepend_isoObjZero]
        exact support_subset_orderAtLeastLocus_comap_of_eq_id T.ideal (containedComponentsIdeal T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prepend_center_succ,
          BlowupSequenceData.controlledTransform_prepend_succ (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)
            T.ideal (lowerIdealAfterBlowup T j hj) T.mult hctrl1 n]
        exact (hinv n (Nat.le_of_lt hn)).support_center_subset_orderAtLeastLocus hbalLow hm hVlow hUcl
          hUsupp hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact hsmImpl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupSequenceData.prepend_center_succ, BlowupSequenceData.projectionToBase_prepend_succ]
        exact smooth_ambientBlowupSeq_center_comp hres hno T j hj (lowerIdealAfterBlowup T j hj)
          (lowerBoundaryAfterBlowup T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have hb0Impl : (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)).boundaryFrom
            T.boundary 0 = T.boundary := by
          rw [BlowupSequenceData.boundary_zeroImpl, BlowupSequenceData.prepend_isoObjZero]
          exact map_comap_id T.boundary
        rw [h0, hb0Impl]
        exact hsnc
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).hasStrictNormalCrossingsWith hlift hm hVlow hUcl hUsupp hn
        rw [structureMorphism_ambientBlowupSeq_eq_projectionToBase_comp] at h4
        rw [BlowupSequenceData.prepend_center_succ, BlowupSequenceData.projectionToBase_prepend_succ,
          BlowupSequenceData.boundary_prepend_succ (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)
            T.boundary (lowerBoundaryAfterBlowup T j hj) hbdry1 n]
        exact h4

theorem comap_controlledTransform_prepend_ambientBlowupSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : StrictNormalCrossingsLiftFromDivisor.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal_2 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsDerivBalanced T.base T.objSpec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hZImpl : containedComponentsIdeal T j hj ≠ ⊤)
    (hb : IsBlowupAlongIdealSheaf (CategoryTheory.CategoryStruct.id T.scheme) (containedComponentsIdeal T j hj))
    (hVlow : (restrictTwistedToDivisor T j hj).IsAdmissibleImpl)
    (s : (restrictTwistedToDivisor T j hj).SequenceOfBlowups_2)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hsmImpl : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (containedComponentsIdeal T j hj).subschemeι T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec (containedComponentsIdeal T j hj) T.boundary)
    (hsup : ((containedComponentsIdeal T j hj).support : Set ↥T.scheme) ⊆ orderAtLeastLocus T.ideal T.mult)
    (hfac : ∃ J, containedComponentsIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((containedComponentsIdeal T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj)
              (lowerBoundaryAfterBlowup T j hj) s hpr)).controlledTransform T.ideal T.mult (t + 1)).comap
        (embeddingIntoAmbient hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    exists_isClosed_opens_goingUpInvariantOnOpen hres hno hlift T hV hordImpl hbal_2 j hj hZImpl hb hVlow s hpr hsmImpl hsnc
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, hsmT, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hft
  have : AlgebraicGeometry.Smooth T.objSpec := hsmT
  rw [BlowupSequenceData.controlledTransform_prepend_succ (containedComponentsIdeal T j hj) hb
      (ambientBlowupSeq hres hno T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) s hpr)
      T.ideal (lowerIdealAfterBlowup T j hj) T.mult
      (controlledTransform_prepend_ambientBlowupSeq_one hres hno T j hj hb s hpr) t]
  exact (hinv t ht).comap_controlledTransform ht

end DivisorReduction

end FunctorialResolution

end
