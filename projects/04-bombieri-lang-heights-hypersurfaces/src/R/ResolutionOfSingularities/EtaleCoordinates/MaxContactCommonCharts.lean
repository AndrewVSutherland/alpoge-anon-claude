import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.JacobianChartChange
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsChartNormalization
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsAddHypersurface
import R.ResolutionOfSingularities.EtaleCoordinates.SmoothCenterChart
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.EtaleCoordinates.OrderAtGenericPoint
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactCoordinate
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem presheafIdentity_6 (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem topIsoEqPresheaf {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (presheafIdentity_6 X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem presheaf_map_mem_ideal_of_mem (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem idealBound_14 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := sectionsAlgebra k p U
  have : IsNoetherianRing Γ(X, U) :=
    isNoetherianRing_sections k p ⟨U, hU⟩ (algebraMap_sectionsAlgebra k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have hspanImpl : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_eq_span_image_map_of_le D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [hspanImpl, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have hyDImpl : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact presheaf_map_mem_ideal_of_mem k p E hU hV h (hDE hyDImpl)

private theorem restrictIdeal_eq_coordIdeal_of_coord_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : EtaleChart p V n) (j : Fin n) (hcoord : c'.coordImpl j = c.coordImpl j)
    (D : X.IdealSheafData) (hD : restrictIdeal D V = c.coordIdeal {j}) :
    restrictIdeal D V = c'.coordIdeal {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.coordImpl '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_eq_span_coord hV D {j} hD
  refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hcoord]

theorem exists_common_charts_of_isMaxContactHypersurface (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (inStrictNormalCrossingPosition_6 : InStrictNormalCrossingPosition p (H₁ :: N)) (inStrictNormalCrossingPosition_5 : InStrictNormalCrossingPosition p (H₂ :: N))
    (hadm₁ : IsMaxContactHypersurface k p A μ H₁)
    (hadm₂ : IsMaxContactHypersurface k p A μ H₂)
    (x : X) (hx : x ∈ orderAtLeastLocus A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : EtaleChart p V n)
      (c₂ : EtaleChart p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      restrictIdeal H₁ V = c₁.coordIdeal {j₀} ∧
      restrictIdeal H₂ V = c₂.coordIdeal {j₀} ∧
      IsMaxContactCoord k p A μ c₁ j₀ ∧
      IsMaxContactCoord k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.coordImpl j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.coordImpl j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.coordImpl j = c₁.coordImpl j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → restrictIdeal (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → restrictIdeal (N[i]'hi) V = c₁.coordIdeal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have hSupportEqOrderAtLeastLocusSubset : x ∈ H₁.support := hadm₁.orderAtLeastLocus_subset_support hμ hx
  have hSupportEqOrderAtLeastLocusSubset_2 : x ∈ H₂.support := hadm₂.orderAtLeastLocus_subset_support hμ hx
  obtain ⟨U₁, hU₁, hHnoneHsome, hdisjInProof⟩ := (isMaxContactHypersurface_iff k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, hHVU_5, hHVaff⟩ :
      ∃ (n : ℕ) (c : EtaleChart p U₁ n) (j : Fin n),
        restrictIdeal H₁ U₁ = c.coordIdeal {j} ∧ IsMaxContactCoord k p A μ c j := by
    rcases hdisjInProof with ⟨hdisj, -⟩ | hc
    · exact absurd hHnoneHsome (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, hExistsEtaleChart_2, hdisjInProof_2⟩ := (isMaxContactHypersurface_iff k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, hHVU_8, hHVaff_2⟩ :
      ∃ (n : ℕ) (c : EtaleChart p U₂ n) (j : Fin n),
        restrictIdeal H₂ U₂ = c.coordIdeal {j} ∧ IsMaxContactCoord k p A μ c j := by
    rcases hdisjInProof_2 with ⟨hdisj, -⟩ | hc
    · exact absurd hExistsEtaleChart_2 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (maxContactIdeal k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.coordImpl '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_eq_span_coord hU₁ H₁ {i₁} hHVU_5
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (isMaxContactCoord_iff_coord_mem k p A μ hU₁ d₁ i₁).mp hHVaff
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (maxContactIdeal k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.coordImpl '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_eq_span_coord hU₂ H₂ {i₂} hHVU_8
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (isMaxContactCoord_iff_coord_mem k p A μ hU₂ d₂ i₂).mp hHVaff_2
  have hInStrictNormalCrossingPositionIff_2 := (inStrictNormalCrossingPosition_iff p (H₁ :: N)).mp inStrictNormalCrossingPosition_6
  have hInStrictNormalCrossingPositionIff := (inStrictNormalCrossingPosition_iff p (H₂ :: N)).mp inStrictNormalCrossingPosition_5
  have hIsLocallyGeneratedByNonZeroDivisor : IsLocallyGeneratedByNonZeroDivisor H₂ :=
    ((isSmoothDivisor_iff p H₂).mp (hInStrictNormalCrossingPositionIff.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, hHVU_2, -, hHVU_3⟩ := hIsLocallyGeneratedByNonZeroDivisor x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, hanone, hasome⟩ := (hInStrictNormalCrossingPositionIff_2.2 x).exists_etaleChart
  obtain ⟨V₀, hHVU_7, hAffineBasicOpen, hHVU_4⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have locInl : IsAffineOpen V₀ := hHVU_7
  have hdesc0 : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → restrictIdeal ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          restrictIdeal ((H₁ :: N)[i]'hi) V₀ = (c₀.restrictImpl hHVU_4).coordIdeal {j} := by
    intro i hi
    refine ⟨fun hn => restrictIdeal_eq_top_of_le _ hHVU_4 (hanone i hi hn), ?_⟩
    intro j hj
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hHVU_4 c₀ _ {j} (hasome i hi j hj)
  have hinj0 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', hxUImpl, n', c', a', hdesc', hinjImpl, hprime'⟩ :=
    exists_etaleChart_coord_mem_primeIdealOf (H₁ :: N) x V₀ locInl hAffineBasicOpen (c₀.restrictImpl hHVU_4) a hdesc0 hinj0
  have hlt0 : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (hdesc' 0 hlt0).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact notMem_support_of_mem_opens_of_restrictIdeal_eq_top H₁ U' htop x hxUImpl hSupportEqOrderAtLeastLocusSubset
    | some t => exact ⟨t, rfl⟩
  have hRestrictIdealEqCoordIdeal_4 : restrictIdeal H₁ U' = c'.coordIdeal {j₀} := by
    have h1 := (hdesc' 0 hlt0).2 j₀ hMulLeAdd
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, hMulIdentity_204, hHVU_6⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have hInjectiveEqGermToFunctionField : LabelingInjective γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [hMulIdentity_204 i hi] at hj
    rw [hMulIdentity_204 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := hinjImpl (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have hHVU : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [hMulIdentity_204 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := hinjImpl (i + 1) 0 h1 hlt0 j₀ hcon hMulLeAdd
      omega
    · rw [hHVU_6 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have hlabU' : IsCoordLabeling c' γ N := by
    intro i hi
    have hiE : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have hgetImpl : (H₁ :: N)[i + 1]'hiE = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← hMulIdentity_204 i hi]
        exact hnone
      have htop := (hdesc' (i + 1) hiE).1 ha'
      rw [hgetImpl] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← hMulIdentity_204 i hi]
        exact hj
      have h2 := (hdesc' (i + 1) hiE).2 j ha'
      rw [hgetImpl] at h2
      exact h2
  have hxNImpl : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have hiE : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← hMulIdentity_204 i hi]
      exact hj
    have h2 := (hlabU' i hi).2 j hj
    have hideal_2 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.coordImpl j} := by
      have h3 := c'.ideal_eq_span_coord hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine mem_support_of_ideal_le_primeIdealOf (N[i]'hi) hU' hxUImpl ?_
    rw [hideal_2, Ideal.span_le, Set.singleton_subset_iff]
    exact hprime' (i + 1) hiE j ha'
  obtain ⟨V, hVbImpl, hxV, hBaseChangeDistinct⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨hxUImpl, hHnoneHsome⟩, hExistsEtaleChart_2⟩, hHVU_2⟩)
  have hV : IsAffineOpen V := hVbImpl
  have hVU' : V ≤ U' := le_trans hBaseChangeDistinct (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have hLeTransIdentity_94 : V ≤ U₁ := le_trans hBaseChangeDistinct (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have hLeTransIdentity_96 : V ≤ U₂ := le_trans hBaseChangeDistinct (le_trans inf_le_left inf_le_right)
  have hLeTransIdentity_154 : V ≤ W₂ := le_trans hBaseChangeDistinct inf_le_right
  have hRestrictIdealEqRestrict_2 : restrictIdeal H₁ V = (c'.restrictImpl hVU').coordIdeal {j₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU' c' H₁ {j₀} hRestrictIdealEqCoordIdeal_4
  have hlab : IsCoordLabeling (c'.restrictImpl hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact restrictIdeal_eq_top_of_le (N[i]'hi) hVU' ((hlabU' i hi).1 hnone)
    · intro j hj
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hVU' c' (N[i]'hi) {j} ((hlabU' i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE hLeTransIdentity_154).op).hom f₂, ?_⟩
    have h2 := ideal_eq_span_image_map_of_le H₂ hW₂ hV hLeTransIdentity_154 ({f₂} : Set Γ(X, W₂)) hHVU_3
    rwa [Set.image_singleton] at h2
  obtain ⟨jd, hjdlab, hjdpd⟩ :=
    exists_unlabeled_index_partialDeriv_notMem_primeIdealOf hV (c'.restrictImpl hVU') hxV N γ
      H₂ g hlab hInjectiveEqGermToFunctionField (hInStrictNormalCrossingPositionIff.2 x) hg hSupportEqOrderAtLeastLocusSubset_2 hxNImpl
  have hjdpd' :
      chartPartialDeriv hV (c'.restrictImpl hVU') jd g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := hjdpd
  obtain ⟨c'', hCHclab, hclab, hpd⟩ : ∃ c'' : EtaleChart p V n',
      c''.coordImpl j₀ = (c'.restrictImpl hVU').coordImpl j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.coordImpl j = (c'.restrictImpl hVU').coordImpl j) ∧
      chartPartialDeriv hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : chartPartialDeriv hV (c'.restrictImpl hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have hNeInProof : j₀ ≠ jd := by
        intro hh
        rw [hh] at h0
        exact hjdpd' h0
      obtain ⟨c'', -, hcother, hderiv, -⟩ :=
        exists_etaleChart_coord_add_smul_chartPartialDeriv hV (c'.restrictImpl hVU') j₀ jd hNeInProof (1 : k)
      refine ⟨c'', hcother j₀ hNeInProof, ?_, ?_⟩
      · rintro j ⟨i, hi, hIsLtIdentity⟩
        refine hcother j ?_
        intro hjd
        exact hjdlab i hi (by rw [hIsLtIdentity, hjd])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply hjdpd'
        have heq : chartPartialDeriv hV (c'.restrictImpl hVU') jd g
            = chartPartialDeriv hV (c'.restrictImpl hVU') j₀ g
              - (chartPartialDeriv hV (c'.restrictImpl hVU') j₀ g
                 - chartPartialDeriv hV (c'.restrictImpl hVU') jd g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.restrictImpl hVU', rfl, fun j _ => rfl, h0⟩
  have hRestrictIdealEqC : restrictIdeal H₁ V = c''.coordIdeal {j₀} :=
    restrictIdeal_eq_coordIdeal_of_coord_eq hV (c'.restrictImpl hVU') c'' j₀ hCHclab H₁ hRestrictIdealEqRestrict_2
  have hlab'' : IsCoordLabeling c'' γ N := by
    intro i hi
    refine ⟨(hlab i hi).1, ?_⟩
    intro j hj
    exact restrictIdeal_eq_coordIdeal_of_coord_eq hV (c'.restrictImpl hVU') c'' j
      (hclab j ⟨i, hi, hj⟩) (N[i]'hi) ((hlab i hi).2 j hj)
  obtain ⟨V', hV', hVBound, hxVImpl, c₂, hHVHxV_2, hHVHxV⟩ :=
    exists_etaleChart_update_coord_of_partialDeriv_notMem hV c'' hxV j₀ g hpd
  have hRestrictIdealEqC_2 : restrictIdeal H₁ V' = (c''.restrictImpl hVBound).coordIdeal {j₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVBound c'' H₁ {j₀} hRestrictIdealEqC
  have hIdealIdentity_64 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.restrictImpl hVBound).coordImpl j₀} := by
    have h1 := (c''.restrictImpl hVBound).ideal_eq_span_coord hV' H₁ {j₀} hRestrictIdealEqC_2
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have hgV' : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.coordImpl j₀} := by
    have h2 := ideal_eq_span_image_map_of_le H₂ hV hV' hVBound ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, hHVHxV_2]
  have hRestrictIdealEqCoordIdeal_3 : restrictIdeal H₂ V' = c₂.coordIdeal {j₀} := by
    refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV' c₂ H₂ {j₀} ?_
    rw [hgV', Finset.coe_singleton, Set.image_singleton]
  have hIsMaxContactCoordEqBy : IsMaxContactCoord k p A μ (c''.restrictImpl hVBound) j₀ := by
    rw [isMaxContactCoord_iff_coord_mem k p A μ hV' (c''.restrictImpl hVBound) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (maxContactIdeal k p A μ).ideal ⟨V', hV'⟩ :=
      idealBound_14 k p H₁ (maxContactIdeal k p A μ) hU₁ hV'
        (le_trans hVBound hLeTransIdentity_94) hM₁
    refine h1 ?_
    rw [hIdealIdentity_64]
    exact Ideal.mem_span_singleton_self _
  have hIsMaxContactCoordEqBy_2 : IsMaxContactCoord k p A μ c₂ j₀ := by
    rw [isMaxContactCoord_iff_coord_mem k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (maxContactIdeal k p A μ).ideal ⟨V', hV'⟩ :=
      idealBound_14 k p H₂ (maxContactIdeal k p A μ) hU₂ hV'
        (le_trans hVBound hLeTransIdentity_96) hM₂
    refine h1 ?_
    rw [hgV']
    exact Ideal.mem_span_singleton_self _
  have hPresheafGerm_2 : (X.presheaf.germ V' x hxVImpl).hom ((c''.restrictImpl hVBound).coordImpl j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.restrictImpl hVBound).coordImpl j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [hIdealIdentity_64]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_stalkIdeal H₁ x ⟨V', hV'⟩ hxVImpl hmem
    exact (mem_support_iff_stalkIdeal_le_maximalIdeal H₁ x).mp hSupportEqOrderAtLeastLocusSubset h2
  have hPresheafGerm : (X.presheaf.germ V' x hxVImpl).hom (c₂.coordImpl j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.coordImpl j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [hgV']
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_stalkIdeal H₂ x ⟨V', hV'⟩ hxVImpl hmem
    exact (mem_support_iff_stalkIdeal_le_maximalIdeal H₂ x).mp hSupportEqOrderAtLeastLocusSubset_2 h2
  have hcoords : ∀ j : Fin n', j ≠ j₀ → c₂.coordImpl j = (c''.restrictImpl hVBound).coordImpl j := by
    intro j hj
    rw [hHVHxV j hj, EtaleChart.coord_restrict c'' hVBound j]
  have hlabV' : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → restrictIdeal (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          restrictIdeal (N[i]'hi) V' = (c''.restrictImpl hVBound).coordIdeal {j} := by
    intro i hi
    refine ⟨fun hn => restrictIdeal_eq_top_of_le (N[i]'hi) hVBound ((hlab'' i hi).1 hn), ?_⟩
    intro j hj
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hVBound c'' (N[i]'hi) {j} ((hlab'' i hi).2 j hj)
  exact ⟨V', hV', hxVImpl, n', c''.restrictImpl hVBound, c₂, γ, j₀, hRestrictIdealEqC_2, hRestrictIdealEqCoordIdeal_3, hIsMaxContactCoordEqBy, hIsMaxContactCoordEqBy_2,
    hPresheafGerm_2, hPresheafGerm, hcoords, hlabV', hInjectiveEqGermToFunctionField, hHVU⟩

end Compare

end FunctorialResolution
