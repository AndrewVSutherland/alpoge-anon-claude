import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.TotalTransform
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformSubscheme
import R.ResolutionOfSingularities.StrictTransforms.StrictNormalCrossingsBlowup
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.EtaleCoordinates.AffineOpens
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.StrictTransformComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.ComponentUnionIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.CoordinateSubspaceIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem getElem_map_strictTransform_append_of_lt {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (strictTransform π Z) ++ [idealSheafData π Z]).length) :
    (L.map (strictTransform π Z) ++ [idealSheafData π Z])[i]'hi'
      = strictTransform π Z (L[i]'hi) := by
  have h1 : i < (L.map (strictTransform π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem getElem_length_map_strictTransform_append {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (strictTransform π Z) ++ [idealSheafData π Z]).length) :
    (L.map (strictTransform π Z) ++ [idealSheafData π Z])[L.length]'hi'
      = idealSheafData π Z := by
  simp [List.getElem_append_right]

theorem transformedBoundary_get_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = strictTransform π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact getElem_map_strictTransform_append_of_lt π Z L (j : ℕ) j.isLt _

theorem mem_support_intersectionIdeal_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (intersectionIdeal L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [intersectionIdeal_eq_iSup]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [mem_support_iff_stalkIdeal_le_maximalIdeal, stalkIdeal_bot]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem mem_support_strictTransform_iff_of_notMem_support {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (strictTransform π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((strictTransform π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    support_strictTransform_eq_closure_preimage π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((strictTransform π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem mem_support_intersectionIdeal_transformedBoundary_iff (T : MarkedIdealWithBoundary.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (intersectionIdeal (transformedBoundary π Z T.boundary)
            (Finset.image (strictTransformIndex π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (strictTransform π Z (T.boundary.get j)).support := by
  rw [mem_support_intersectionIdeal_iff]
  constructor
  · intro h j hj
    have h1 := h (strictTransformIndex π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [transformedBoundary_get_strictTransformIndex] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [transformedBoundary_get_strictTransformIndex]
    exact h j hj

private theorem mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (intersectionIdeal (transformedBoundary π Z L) (J.image (strictTransformIndex π Z L))).support ↔
      π x' ∈ (intersectionIdeal L J).support := by
  rw [mem_support_intersectionIdeal_iff, mem_support_intersectionIdeal_iff]
  constructor
  · intro h j hj
    have h1 := h (strictTransformIndex π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [transformedBoundary_get_strictTransformIndex] at h1
    exact (mem_support_strictTransform_iff_of_notMem_support π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [transformedBoundary_get_strictTransformIndex]
    exact (mem_support_strictTransform_iff_of_notMem_support π Z (L.get j) x' hx').mpr (h j hj)

private theorem genericPoint_notMem_support_exceptionalIdeal
    (T : MarkedIdealWithBoundary.{u}) (Z : T.scheme.IdealSheafData)
    (hsncZ : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : IsBlowupAlongIdealSheaf π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (isIrreducibleInProof_4 : IsIrreducible C')
    (hIntersectionIdealInclusion : C' ⊆ (↑(intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (isIrreducibleInProof_5 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(intersectionIdeal (transformedBoundary π Z T.boundary)
          (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X') → D = C')
    (finiteIndexInProof : ↥X') (hAevalIffEval : IsGenericPoint finiteIndexInProof C') :
    finiteIndexInProof ∉ (idealSheafData π Z).support := by
  intro hmem
  have hIsIrreducibleOfMemIntersection_2 : π finiteIndexInProof ∈ Z.support := by
    have h0 : finiteIndexInProof ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [comapEqBase π Z] at h0
    exact h0
  have hIntersectionIdealMembership : finiteIndexInProof ∈ (intersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary))).support := hIntersectionIdealInclusion hAevalIffEval.mem
  have hpos := inStrictNormalCrossingPositionAt_strictTransform_of_mem_support
    T.objSpec π Z T.boundary hπ hsncZ finiteIndexInProof hIsIrreducibleOfMemIntersection_2
  obtain ⟨U, hTopologicalSpaceIdentity, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (strictTransform π Z) ++ [idealSheafData π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (strictTransform π Z) ++ [idealSheafData π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have hBlast :
      (T.boundary.map (strictTransform π Z) ++ [idealSheafData π Z])[T.boundary.length]'hnlt
        = idealSheafData π Z := getElem_length_map_strictTransform_append π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [hBlast] at h0
        exact xNotMemSupport (idealSheafData π Z) U finiteIndexInProof hTopologicalSpaceIdentity h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, hHexists_2⟩ := hexists
  have hexcU : restrictIdeal (idealSheafData π Z) U = c.coordIdeal {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ hHexists_2
    rwa [hBlast] at h0
  have hchoice : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        restrictIdeal (strictTransform π Z (T.boundary.get j)) U = c.coordIdeal {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have hjltImpl : (j : ℕ)
          < (T.boundary.map (strictTransform π Z) ++ [idealSheafData π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have hBj : (T.boundary.map (strictTransform π Z)
            ++ [idealSheafData π Z])[(j : ℕ)]'hjltImpl
          = strictTransform π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact getElem_map_strictTransform_append_of_lt π Z T.boundary (j : ℕ) j.isLt hjltImpl
      have hmemj : finiteIndexInProof ∈ (strictTransform π Z (T.boundary.get j)).support :=
        (mem_support_intersectionIdeal_transformedBoundary_iff T X' π Z J finiteIndexInProof).mp hIntersectionIdealMembership j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) hjltImpl hh
          rw [hBj] at h0
          exact xNotMemSupport _ U finiteIndexInProof hTopologicalSpaceIdentity h0 hmemj
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) hjltImpl t hh
          rwa [hBj] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose tfunImpl htfun using hchoice
  have hImageEqBy_6 : t₀ ∉ J.image tfunImpl := by
    intro hcon
    obtain ⟨j, hj, hjtImpl⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(htfun j hj).1, hjtImpl]
    have hjltImpl : (j : ℕ)
        < (T.boundary.map (strictTransform π Z) ++ [idealSheafData π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) hjltImpl T.boundary.length hnlt t₀ h1 hHexists_2
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have hstep1 : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U
      = ⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal ((transformedBoundary π Z T.boundary).get j') U := by
    rw [intersectionIdeal_eq_iSup]
    exact MonomialChart.restrictIdeal_biSup_finset U
      (fun j' => (transformedBoundary π Z T.boundary).get j') _
  have hstep2 : (⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal ((transformedBoundary π Z T.boundary).get j') U)
      = ⨆ j ∈ J, restrictIdeal
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have hstep3 : (⨆ j ∈ J, restrictIdeal
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.coordIdeal {tfunImpl j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [transformedBoundary_get_strictTransformIndex]
    exact (htfun j hj).2
  have hstep4 : (⨆ j ∈ J, c.coordIdeal {tfunImpl j}) = c.coordIdeal (J.image tfunImpl) := by
    rw [MonomialChart.coordIdeal_eq_biSup_singleton, Finset.iSup_finset_image]
  have hZU : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U = c.coordIdeal (J.image tfunImpl) :=
    hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  obtain ⟨O, hOopen, hOne, hOsub⟩ := exists_isOpen_inter_subset_of_maximal
    ((↑(intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (intersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary)))).isClosed C' isIrreducibleInProof_4 hIntersectionIdealInclusion isIrreducibleInProof_5
  have hFiniteIndexIdentity_2 : finiteIndexInProof ∈ O := by
    obtain ⟨y, hyO, hyA⟩ := hOne
    exact (hAevalIffEval.mem_open_set_iff hOopen).mpr ⟨y, hOsub ⟨hyO, hyA⟩, hyO⟩
  obtain ⟨V, hVMembership_3, hVleImpl⟩ :=
    AlgebraicGeometry.Scheme.exists_affineOpens_mem_le (X := X') (x := finiteIndexInProof)
      (U := U ⊓ ⟨O, hOopen⟩) ⟨hTopologicalSpaceIdentity, hFiniteIndexIdentity_2⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans hVleImpl inf_le_left
  have hZV : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) (V : X'.Opens)
      = (c.restrictImpl hVU).coordIdeal (J.image tfunImpl) :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU c _ _ hZU
  have hEV : restrictIdeal (idealSheafData π Z) (V : X'.Opens)
      = (c.restrictImpl hVU).coordIdeal {t₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU c _ _ hexcU
  refine not_inter_support_subset_support_of_notMem_coordIdeal (π ≫ T.objSpec) V.2
    (c.restrictImpl hVU) _ _ (J.image tfunImpl) t₀ hImageEqBy_6 hZV hEV finiteIndexInProof hVMembership_3 hIntersectionIdealMembership ?_
  rintro x ⟨hxA, hxV⟩
  have hxmemImpl := hVleImpl hxV
  have hxO : x ∈ O := hxmemImpl.2
  have hCE : C' ⊆ (↑(idealSheafData π Z).support : Set ↥X') :=
    (hAevalIffEval.mem_closed_set_iff
      (Scheme.IdealSheafData.support (idealSheafData π Z)).isClosed).mp hmem
  exact hCE (hOsub ⟨hxO, hxA⟩)

theorem intersectionComponents_transformedBoundary_of_isBlowupAlongIdealSheaf :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ intersectionComponents T.boundary J₀,
          ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            IsBlowupAlongIdealSheaf π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ intersectionComponents
                      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
                      (Finset.image
                        (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary) J),
                  ∀ finiteIndexInProof : ↥X', IsGenericPoint finiteIndexInProof C' →
                    finiteIndexInProof ∉ (idealSheafData π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support ∧
                      ∃ C ∈ intersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(idealSheafData π
                                  (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π finiteIndexInProof = ξ := by
  intro T hT J₀ 𝒞 h𝒞 hopImpl X' π hπ J C' hC' finiteIndexInProof hAevalIffEval
  have : IsNoetherian T.scheme := hT.isNoetherianImpl
  have : IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨isIrreducibleInProof_4, hIntersectionIdealInclusion, isIrreducibleInProof_5⟩ := hC'
  have hsncZ : HasStrictNormalCrossingsWith T.objSpec (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary :=
    MonomialCenterGeometry.center_snc T hT J₀ 𝒞 h𝒞 hopImpl
  have hComponentUnionIdealIdentity : finiteIndexInProof ∉ (idealSheafData π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support :=
    genericPoint_notMem_support_exceptionalIdeal T _ hsncZ X' π hπ J C' isIrreducibleInProof_4 hIntersectionIdealInclusion isIrreducibleInProof_5 finiteIndexInProof hAevalIffEval
  have hComponentUnionIdealEqBy_2 : π finiteIndexInProof ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).support := by
    intro hcon
    apply hComponentUnionIdealIdentity
    have h0 : finiteIndexInProof ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).comap π).support : Set ↥X') := by
      rw [comapEqBase]
      exact hcon
    exact h0
  have hIntersectionIdealMembership : finiteIndexInProof ∈ (intersectionIdeal
      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
      (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary))).support :=
    hIntersectionIdealInclusion hAevalIffEval.mem
  have hAMembership_2 : π finiteIndexInProof ∈ (intersectionIdeal T.boundary J).support :=
    (mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem π _ T.boundary J finiteIndexInProof hComponentUnionIdealEqBy_2).mp hIntersectionIdealMembership
  have hAclosed : IsClosed ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (intersectionIdeal T.boundary J)).isClosed
  have hCsubA : closure ({π finiteIndexInProof} : Set ↥T.scheme)
      ⊆ ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hAMembership_2) hAclosed
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π finiteIndexInProof} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π finiteIndexInProof} : Set ↥T.scheme) := by
    intro D hDirr hCD hDA
    obtain ⟨η, hBaseEqBy⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure hDirr) isClosed_closure
    have hClosureIdentity_3 : π finiteIndexInProof ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have hComponentUnionIdealEqBy : η ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).support := by
      intro hcon
      apply hComponentUnionIdealEqBy_2
      have h1 : closure D
          ⊆ (↑(componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).support : Set ↥T.scheme) := by
        rw [← hBaseEqBy]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).isClosed
      exact h1 hClosureIdentity_3
    have hs : π finiteIndexInProof ∈ closure ({η} : Set ↥T.scheme) := by
      rw [hBaseEqBy]; exact hClosureIdentity_3
    obtain ⟨x, hMulEqLog_2, hExistsLiftOfSpecializesOfIsBlowup⟩ := exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π
      (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) hπ η hComponentUnionIdealEqBy finiteIndexInProof hComponentUnionIdealEqBy_2 hs
    have hxnotZ : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).support := by
      rw [hMulEqLog_2]; exact hComponentUnionIdealEqBy
    have hxA' : x ∈ (intersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary))).support := by
      refine (mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem π _ T.boundary J x hxnotZ).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [hMulEqLog_2]; exact hBaseEqBy.mem
      exact (closure_minimal hDA hAclosed) h1
    have hclxsub : closure ({x} : Set ↥X') ⊆ (↑(intersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxA')
        (Scheme.IdealSheafData.support (intersectionIdeal
          (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
          (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)))).isClosed
    have hClosureIdentity_4 : C' ⊆ closure ({x} : Set ↥X') :=
      (hAevalIffEval.mem_closed_set_iff isClosed_closure).mp hExistsLiftOfSpecializesOfIsBlowup
    have hclx : closure ({x} : Set ↥X') = C' :=
      isIrreducibleInProof_5 _ (IsIrreducible.closure isIrreducible_singleton) hClosureIdentity_4 hclxsub
    have hxCImpl : x ∈ C' := by
      rw [← hclx]; exact subset_closure (Set.mem_singleton x)
    have hClosureEqBy_7 : x ∈ closure ({finiteIndexInProof} : Set ↥X') := by
      rw [hAevalIffEval.def]
      exact hxCImpl
    have hClosureEqBy_5 : π x ∈ closure ({π finiteIndexInProof} : Set ↥T.scheme) := by
      have hsub : closure ({finiteIndexInProof} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π finiteIndexInProof} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub hClosureEqBy_7
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π finiteIndexInProof} : Set ↥T.scheme) := by
      rw [← hBaseEqBy]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← hMulEqLog_2]; exact hClosureEqBy_5
    exact fun z hz => h2 (subset_closure hz)
  have hCcomp : closure ({π finiteIndexInProof} : Set ↥T.scheme) ∈ intersectionComponents T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, hCsubA, hmax⟩
  have hCnot : closure ({π finiteIndexInProof} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply hComponentUnionIdealEqBy_2
    have h1 : π finiteIndexInProof ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← componentUnionIdeal_support_eq_sUnion T hT J₀ 𝒞 h𝒞 hopImpl] at h1
    exact h1
  have hCeq : C' = closure ((⇑π ⁻¹' closure ({π finiteIndexInProof} : Set ↥T.scheme)) \
      (↑(idealSheafData π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← hAevalIffEval.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), hComponentUnionIdealIdentity⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have hxnotZ : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hopImpl).comap π).support
              : Set ↥X') := by
            rw [comapEqBase]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π
          (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) hπ (π finiteIndexInProof) hComponentUnionIdealEqBy_2 x hxnotZ hx1
        have hFiniteIndexIdentity_8 : x₀ = finiteIndexInProof :=
          eq_of_isBlowupAlongIdealSheaf_of_notMem_support π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) hπ x₀ finiteIndexInProof
            (by rw [hx₀]; exact hComponentUnionIdealEqBy_2) hComponentUnionIdealEqBy_2 hx₀
        rw [hFiniteIndexIdentity_8] at hxx₀
        rw [← hAevalIffEval.def]
        exact hxx₀
      · rw [← hAevalIffEval.def]
        exact isClosed_closure
  refine ⟨hComponentUnionIdealIdentity, closure ({π finiteIndexInProof} : Set ↥T.scheme), hCcomp, hCnot, hCeq, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π finiteIndexInProof) (closure ({π finiteIndexInProof} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end FunctorialResolution

end
