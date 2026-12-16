import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.StrictTransforms.BlowupIsoOffCenter
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.Saturation
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem exists_isOpen_inter_subset_of_maximal {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have hmemT : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [hTdef]
    exact Finset.mem_filter
  have hTcl : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, hTcl.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have hAsub : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, hsTImpl, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (hAsub.trans ?_)
          intro z hz
          obtain ⟨k, hk, hzkImpl⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), hzkImpl⟩)
    obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hsTImpl
    have hkS : k ∈ S := ((hmemT k).mp hkT).1
    have hkA : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, hkS, hz⟩
    exact ((hmemT k).mp hkT).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, hkS⟩) hCs hkA))
  · rintro z ⟨hzO, hzAImpl⟩
    rw [hA'] at hzAImpl
    obtain ⟨k, hkS, hzkImpl⟩ := Set.mem_iUnion₂.mp hzAImpl
    by_cases hk : (k : Set α) ⊆ C
    · exact hk hzkImpl
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (hmemT k).mpr ⟨hkS, hk⟩, hzkImpl⟩) hzO

theorem exists_specializes_of_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem exists_lift_of_specializes_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : IsBlowupAlongIdealSheaf π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.restrictImpl Z.support.compl
  rw [comapEqTop_2 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hAevalIffEval : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    exists_specializes_of_homeomorph (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ hAevalIffEval y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem eq_of_isBlowupAlongIdealSheaf_of_notMem_support {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : IsBlowupAlongIdealSheaf π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.restrictImpl Z.support.compl
  rw [comapEqTop_2 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem notMem_support_exceptionalIdeal {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (idealSheafData π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have hmemImpl : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at hmemImpl
  exact hy hmemImpl

theorem exists_eq_closure_of_isIrreducibleComponentOf_strictTransform :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.objSpec) →
        HasStrictNormalCrossingsWith T.objSpec Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowupAlongIdealSheaf π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              IsIrreducibleComponentOf C' (↑(strictTransform π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (idealSheafData π Z).support ∧
                IsIrreducibleComponentOf C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z algebraicGeometrySmooth_24 hCInProof_23 X' π hπ D isBalancedLocallyOfFiniteType_2 C' hC'
  have hTnoeth : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherianImpl
  have hAlgebraicGeometryEqIsNoetherianOf : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hπ
  have hAlgebraicGeometryIdentity_2 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have hTopologicalSpaceIdentity_2 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨isIrreducibleInProof_4, hIntersectionIdealInclusion, isIrreducibleInProof_5⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have hSclosed : IsClosed (↑(strictTransform π Z D).support : Set ↥X') :=
    (strictTransform π Z D).support.2
  have hSeq : (↑(strictTransform π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    support_strictTransform_eq_closure_preimage π Z D
  have hIsClosedEqBy : IsClosed C' := by
    have h1 : closure C' = C' :=
      isIrreducibleInProof_5 (closure C') isIrreducibleInProof_4.closure subset_closure
        (hSclosed.closure_subset_iff.mpr hIntersectionIdealInclusion)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober isIrreducibleInProof_4 hIsClosedEqBy
  have hClosureIdentity_7 : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, hOopen, hOne, hOsub⟩ :=
    exists_isOpen_inter_subset_of_maximal (↑(strictTransform π Z D).support : Set ↥X')
      hSclosed C' isIrreducibleInProof_4 hIntersectionIdealInclusion isIrreducibleInProof_5
  obtain ⟨w, hwO, hwS⟩ := hOne
  have hwA : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← hSeq]; exact hwS
  obtain ⟨a, haO, haAImpl⟩ := mem_closure_iff.mp hwA O hOopen hwO
  have haA' : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := haAImpl
  have haS : a ∈ (↑(strictTransform π Z D).support : Set ↥X') := by
    rw [hSeq]
    exact subset_closure haAImpl
  have haC' : a ∈ C' := hOsub ⟨haO, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have haVImpl : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := haA'.2
  have hSupportEqBy_30 : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [hClosureIdentity_7]; exact haC'
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen haVImpl
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have hBaseIdentity_10 : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := hSupportEqBy_30
  have hStrictTransformEqBy_2 : η' ∈ (↑(strictTransform π Z D).support : Set ↥X') := by
    refine hIntersectionIdealInclusion ?_
    rw [← hClosureIdentity_7]
    exact subset_closure rfl
  have hBaseEqBy_2 : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← hSeq]; exact hStrictTransformEqBy_2
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have hCirr : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have hCsub : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hBaseEqBy_2) D.support.2
  have hCmax : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ schemeInProof_34 hDen_7 hMulEqMulNonneg_35
    obtain ⟨ξ, hgen2⟩ := QuasiSober.sober schemeInProof_34.closure isClosed_closure
    have coreInProof_98 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := hgen2
    have hSupportEqBy_9 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← coreInProof_98]; exact subset_closure rfl
      exact (closure_minimal hMulEqMulNonneg_35 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [coreInProof_98]
      exact subset_closure (hDen_7 (subset_closure rfl))
    have hSupportMembership_3 : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact hBaseIdentity_10 ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π Z hπ ξ hSupportMembership_3 η' hBaseIdentity_10 hspec
    have hx1Impl : (⇑π.base) x = ξ := hx1
    have hxmemImpl : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [hx1Impl]
      exact ⟨hSupportEqBy_9, hSupportMembership_3⟩
    have hxS : x ∈ (↑(strictTransform π Z D).support : Set ↥X') := by
      rw [hSeq]
      exact subset_closure hxmemImpl
    have hclx : closure ({x} : Set ↥X') ⊆ (↑(strictTransform π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) hSclosed
    have hsub2 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← hClosureIdentity_7]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      isIrreducibleInProof_5 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure hsub2 hclx
    have hxCImpl : x ∈ closure ({η'} : Set ↥X') := by
      rw [hClosureIdentity_7, ← heq]
      exact subset_closure rfl
    have himgImpl : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, hxCImpl, rfl⟩
    rw [Set.image_singleton] at himgImpl
    have hClosureEqBy_2 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← hx1Impl]; exact himgImpl
    refine Set.Subset.antisymm ?_ hDen_7
    refine subset_trans subset_closure ?_
    rw [← coreInProof_98]
    exact closure_minimal (Set.singleton_subset_iff.mpr hClosureEqBy_2) isClosed_closure
  have hcomp : IsIrreducibleComponentOf (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨hCirr, hCsub, hCmax⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), hClosureIdentity_7.symm,
    notMem_support_exceptionalIdeal π Z η' hBaseIdentity_10, hcomp, ?_, rfl⟩
  intro hsub
  exact hBaseIdentity_10 (hsub (subset_closure rfl))

end FunctorialResolution

end
