import R.BlowupsOfSchemes.EmbeddedResolution.HironakaTheorem
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType

noncomputable section

open CategoryTheory AlgebraicGeometry FunctorialResolution

namespace Arithmetic.Hyperbolic.Log

theorem hstepMat : ResolutionRuleIsStrongResolution := by
  obtain ⟨R, hR, -, -⟩ := strongResolutionOfSingularitiesCharZero.{0}
  exact ⟨R, hR⟩

namespace TopIsoHomIdealTopTheory

def AffineOpensIdealCondition_2 {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem oBound_4 {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, hUO⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, hUO⟩

theorem idealIdentity_78 {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.comap_ideal_eq_map_appLE Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem idealSheafData_6 (X : Scheme.{0}) : AffineOpensIdealCondition_2 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.exists_affineOpens_mem x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem idealSheafData_4 {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : IsLocallyGeneratedByNonZeroDivisor Q) : AffineOpensIdealCondition_2 Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem AffineOpensIdealCondition_2.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : AffineOpensIdealCondition_2 Q)
    (hR : AffineOpensIdealCondition_2 R) : AffineOpensIdealCondition_2 (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := oBound_4 (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := idealIdentity_78 Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := idealIdentity_78 R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem AffineOpensIdealCondition_2.comapSubmodule {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : AffineOpensIdealCondition_2 Q)
    (f : X ⟶ Y) : AffineOpensIdealCondition_2 (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := oBound_4 (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.comap_ideal_eq_map_appLE Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem isLocallyGeneratedByNonZeroDivisor_5 {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : AffineOpensIdealCondition_2 Q) (hnz : NonzeroOnComponents Q) : IsLocallyGeneratedByNonZeroDivisor Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra hNeInProof
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply hNeInProof
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra hBoundedDegreeIdentity_3
    obtain ⟨z, -, hzO, hzQ⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, hBoundedDegreeIdentity_3⟩
    exact hzQ (hsub hzO)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem supportSubsetStrictTransform {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((strictTransform π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases hyZ : y ∈ (Z.comap π).support
  · exact Or.inr hyZ
  · left
    have hyU : y ∈ complComapSupport π Z := by
      rw [← SetLike.mem_coe, coe_complComapSupport]
      exact hyZ
    have h1 : (⟨y, hyU⟩ : (complComapSupport π Z).toScheme) ∈
        ((D.comap π).comap (complComapSupport π Z).ι).support := by
      exact Scheme.IdealSheafData.mem_support_comap.mpr
        (Scheme.IdealSheafData.mem_support_comap.mpr hy)
    rw [← strictTransformEqComap π Z D] at h1
    exact Scheme.IdealSheafData.mem_support_comap.mp h1

theorem prodEqSupport_2 {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem isStrictNormalCrossingsDivisor {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : IsStrictNormalCrossingsDivisor (D.comap φ).radical) : IsStrictNormalCrossingsDivisor D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      comap_vanishingIdeal_of_isOpenImmersion,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [closedPreimage_coe]
    exact Scheme.IdealSheafData.mem_support_comap.symm
  refine IsStrictNormalCrossingsDivisor.of_isOpenImmersion_jointly_surjective _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem isStrictNormalCrossingsDivisorProd {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : InStrictNormalCrossingPosition p E) : IsStrictNormalCrossingsDivisor E.prod.radical := by
  have hZImpl : HasStrictNormalCrossingsWith p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [restrictIdealEqComap, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, coordSubspaceIdeal_empty]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC himgImpl
    have hc : IsLocallyGeneratedByNonZeroDivisor (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.comap_iso _
    apply hc.not_irreducibleComponent_subset_support hC
    intro c hcCImpl
    exact Scheme.IdealSheafData.mem_support_comap.mpr (himgImpl ⟨c, hcCImpl, rfl⟩)
  have h := strictNormalCrossingsRestrictToClopen k W p E ⊥ hE hZImpl ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact isStrictNormalCrossingsDivisor _ _ h

end TopIsoHomIdealTopTheory

open TopIsoHomIdealTopTheory in
theorem haveIIsNoetherian_2 : CharZeroSchemeCondition := by
  intro k _ _ X f _ _ _ J hJImpl
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have formallyUnramifiedInProof_5 : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply hJImpl
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : NonzeroOnComponents J := nonzeroOnComponents_of_support_ne_univ J formallyUnramifiedInProof_5
  have hE : InStrictNormalCrossingPosition f ([] : List X.IdealSheafData) := inStrictNormalCrossingPosition_nil f
  let s := principalizationWithRadicalCenters.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    isFunctorialPrincipalization_principalizationWithRadicalCenters.lastIdeal_eq_top k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.schemeAt i).IdealSheafData,
      J.comap (s.objSpec i) = Q * s.ideal i ∧ AffineOpensIdealCondition_2 Q ∧
      NonzeroOnComponents (J.comap (s.objSpec i)) ∧
      (Q.support : Set (s.schemeAt i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.schemeAt i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.schemeAt i))) ⊆
        (s.objSpec i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.schemeAt i, g ≫ s.objSpec i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, idealSheafData_6 _, ?_, ?_, ?_, ?_⟩
        · rw [s.ideal_zero, Scheme.IdealSheafData.top_mul]
        · rw [SequenceOfBlowups.projectionToBase_zero]
          exact nonzeroOnComponents_comap_iso_hom s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [SequenceOfBlowups.projectionToBase_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, hIdealSheafData, hIdealSheafData_2, hQLeB, hBLeSubmoduleSystem, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.schemeAt (i + 1)) := s.isNoetherian_schemeAt (i + 1) hi
        have hb : IsBlowupAlongIdealSheaf (s.transitionMapSucc i) (s.center i) := s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism i hlt
        have hcomp : J.comap (s.objSpec (i + 1)) =
            (J.comap (s.objSpec i)).comap (s.transitionMapSucc i) := by
          rw [SequenceOfBlowups.projectionToBase_succ, Scheme.IdealSheafData.comap_comp]
        have dependsOnInProof_16 : ((s.center i).support : Set (s.schemeAt i)) ⊆
            (s.objSpec i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.ideal_vanishes i hlt) hy
          have h2 : y ∈ (J.comap (s.objSpec i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.mem_support_comap.mp h2
        refine ⟨Q.comap (s.transitionMapSucc i) * idealSheafData (s.transitionMapSucc i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.comap_mul, ← s.ideal_succ i hlt, mul_assoc]
        · exact (hIdealSheafData.comapSubmodule _).mul
            (idealSheafData_4 (isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal hb))
        · rw [hcomp]
          exact nonzeroOnComponents_of_pow_mul_eq_comap effectiveCartierSupportContainsNoComponent
            (s.transitionMapSucc i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) hIdealSheafData_2
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.boundary_succ i hlt]
          have hexc : idealSheafData (s.transitionMapSucc i) (s.center i) ∈
              (s.boundary i).map (strictTransform (s.transitionMapSucc i) (s.center i)) ++
                [idealSheafData (s.transitionMapSucc i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.transitionMapSucc i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.schemeAt i)) :=
              hQLeB (Scheme.IdealSheafData.mem_support_comap.mp hy)
            obtain ⟨D, hD, hyDImpl⟩ := Set.mem_iUnion₂.mp hy'
            rcases supportSubsetStrictTransform (s.transitionMapSucc i) (s.center i) D hyDImpl with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, hexc, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, hexc, hy⟩
        · rw [s.boundary_succ i hlt]
          intro y hy
          obtain ⟨D', hD', hNormStrictBound_2⟩ := Set.mem_iUnion₂.mp hy
          rw [SequenceOfBlowups.projectionToBase_succ, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := TransportedDivisor.support_strictTransform_subset_preimage_2 (s.transitionMapSucc i)
              (s.center i) D hNormStrictBound_2
            exact hBLeSubmoduleSystem (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [comapIdentity_3] at hNormStrictBound_2
            exact dependsOnInProof_16 (Scheme.IdealSheafData.mem_support_comap.mp hNormStrictBound_2)
        · have hCenterEqTop : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := dependsOnInProof_16 (Scheme.IdealSheafData.mem_support_comap.mp hu)
            have h2 : s.objSpec i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have hcart : IsLocallyGeneratedByNonZeroDivisor ((s.center i).comap g) := by
            rw [hCenterEqTop]
            exact isLocallyGeneratedByNonZeroDivisor_top _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g hcart
          refine ⟨h', ?_⟩
          rw [SequenceOfBlowups.projectionToBase_succ, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, hIdealSheafData, hLeRfl_10, hQLeB, hBLeSubmoduleSystem, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have hsmImpl : Smooth (s.toSequenceOfBlowups.lastMap ≫ f) := by
    have := s.smooth_structureMorphism s.length le_rfl
    rwa [IdealBlowupSequence.structureMorphism_def, ← SequenceOfBlowups.lastStructMap_eq_projectionToBase] at this
  haveI : IsReduced s.toSequenceOfBlowups.top := smooth_isReduced _ hsmImpl
  have hB : InStrictNormalCrossingPosition (s.toSequenceOfBlowups.lastMap ≫ f) (s.boundary s.length) := by
    have := s.inStrictNormalCrossingPosition_boundary_of_isNoetherian hE s.length le_rfl
    rwa [IdealBlowupSequence.structureMorphism_def, ← SequenceOfBlowups.lastStructMap_eq_projectionToBase] at this
  refine ⟨s.toSequenceOfBlowups, ?_, hsmImpl, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact formallyUnramifiedInProof_5 (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [SequenceOfBlowups.lastStructMap_eq_projectionToBase, hQ]
    refine isLocallyGeneratedByNonZeroDivisor_5 hIdealSheafData ?_
    rw [← hQ]
    exact hLeRfl_10
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toSequenceOfBlowups.top) =
        s.toSequenceOfBlowups.lastMap ⁻¹' (J.support : Set X) := by
      rw [prodEqSupport_2, SequenceOfBlowups.lastStructMap_eq_projectionToBase]
      refine Set.Subset.antisymm hBLeSubmoduleSystem ?_
      intro y hy
      apply hQLeB
      have h1 : y ∈ (J.comap (s.objSpec s.length)).support :=
        Scheme.IdealSheafData.mem_support_comap.mpr hy
      rwa [hQ] at h1
    rw [reducedInverseImage_eq_radical _ _ _ hsupp]
    exact isStrictNormalCrossingsDivisorProd _ _ hB

end Arithmetic.Hyperbolic.Log
