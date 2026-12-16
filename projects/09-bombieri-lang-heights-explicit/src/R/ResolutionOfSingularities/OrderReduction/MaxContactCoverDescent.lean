import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.BlowupSequences.StrictNormalCrossingsNil
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.KrullDimClosedSubset
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.StrictPullbackBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MaxContactFunctoriality

variable (hinv : ComapIsoInvariance) (A : ℕ → PrincipalizationAssignment.{u})
variable {P : ℕ → Prop}

theorem balancedTunedIdeal_eq_of_mult_eq_one (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (hm : T.mult = 1) :
    MaxContactCoverData.schemeIdealSheafData T hvImpl = T.ideal := by
  have := hvImpl.charZero
  have := hvImpl.locallyOfFiniteType
  have := hvImpl.smooth
  simp only [MaxContactCoverData.schemeIdealSheafData, hm, FunctorialResolution.balancedTunedSheaf_eq, FunctorialResolution.tuningExponent_one,
    FunctorialResolution.tunedSheaf_one_one]

theorem coverMap_flat (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) :
    AlgebraicGeometry.Flat (MaxContactCoverData.coverMapImpl T h.valid) :=
  MaxContactCoverData.flat_coverMap_of_isAdmissible T h.valid

private theorem orderAt_balancedTunedIdeal_le_tunedMult_of_nonempty (htune : TunedSheafProperties.{u})
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hNeInProof : (orderAtLeastLocus T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      orderAt (MaxContactCoverData.schemeIdealSheafData T hvImpl) x ≤ ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞) := by
  have := hvImpl.charZero
  have := hvImpl.smooth
  have := hvImpl.locallyOfFiniteType
  have hmax : MaxOrderEq T.ideal T.mult :=
    ⟨(orderLE_iff T.ideal T.mult).mpr hordImpl, hNeInProof⟩
  have hkeyImpl := htune.coSupport_tunedSheaf_eq_and_orderLE.orderLE T.base T.scheme T.objSpec
    T.ideal T.mult hvImpl.one_le_mult hmax (tuningExponent T.mult) (one_le_tuningExponent T.mult)
  have he0 : MaxContactCoverData.schemeIdealSheafData T hvImpl = balancedTunedSheaf T.base T.objSpec T.ideal T.mult := rfl
  have he : MaxContactCoverData.schemeIdealSheafData T hvImpl
      = tunedSheaf T.base T.objSpec T.ideal T.mult (tuningExponent T.mult) := by
    rw [he0, balancedTunedSheaf_eq]
  have hm : MaxContactCoverData.tunedMult T = tuningExponent T.mult := rfl
  intro x
  rw [he, hm]
  exact (orderLE_iff _ _).mp hkeyImpl x

theorem coverMap_surjective (htune : TunedSheafProperties.{u}) (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T) :
    AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl T h.valid) :=
  MaxContactCoverData.surjective_coverMap T h.valid
    (MaxContactOpenCover.exists_isMaxContactCover T h.valid
      (orderAt_balancedTunedIdeal_le_tunedMult_of_nonempty htune T h.valid h.orderLE h.coSupport_nonempty))

theorem IsLocalIsomorphism.iso_hom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : IsLocalIsomorphism f) :
    IsLocalIsomorphism (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem IsLocalIsomorphism.isIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : IsLocalIsomorphism g) :
    IsLocalIsomorphism (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem isLocalIsomorphism_of_eq {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : IsLocalIsomorphism f') : IsLocalIsomorphism f := by
  subst h
  exact hf

theorem isLocalIsomorphism_map_of_isLocalIsomorphism {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : IsLocalIsomorphism g) {t : SequenceOfBlowups X'} {s : SequenceOfBlowups X}
    (D : StrictPullbackBlowupSeq g t s) (i : ℕ) (hi : i ≤ t.length) :
    IsLocalIsomorphism (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact isLocalIsomorphism_of_eq D.map_zero_eq
      (IsLocalIsomorphism.isIso_comp t.isoZero.hom (g ≫ s.isoZero.inv)
        (IsLocalIsomorphism.iso_hom_comp g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact MaxContactOpenCover.isLocalIsomorphism_fst_of_isPullback (D.pullback n hn) (ih hn.le)

theorem isLocalIsomorphism_map_coverBlowupSequence (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T)
    (d : BlowupSequenceData T.scheme)
    (D : StrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
      (coverBlowupSequence hinv A T h.valid).toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowupsAux)
    (i : ℕ) (hi : i ≤ (coverBlowupSequence hinv A T h.valid).length) :
    IsLocalIsomorphism
      (D.comp i ((coverBlowupSequence hinv A T h.valid).le_toSequenceOfBlowups_length hi)) :=
  isLocalIsomorphism_map_of_isLocalIsomorphism
    (MaxContactOpenCover.isLocalIsomorphism_coverMap T h.valid) D i
    ((coverBlowupSequence hinv A T h.valid).le_toSequenceOfBlowups_length hi)

theorem isNoetherian_blowupSequenceData_schemeAt (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : BlowupSequenceData X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.toSequenceOfBlowupsAux.schemeAt i) :=
    isNoetherian_schemeAt_3 d.toSequenceOfBlowupsAux i hi'
  rwa [BlowupSequenceData.toSequenceOfBlowups_schemeAt] at h

theorem algebraicGeometryLeCoverBlowup (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (T : MarkedIdealWithBoundary.{u})
    (h : OrderReductionHypotheses P T) (d : BlowupSequenceData T.scheme)
    (_hd : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T h.valid)
      (coverBlowupSequence hinv A T h.valid).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (coverBlowupSequence hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((coverBlowupSequence hinv A T h.valid).obj i) := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.quasiCompactImpl
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    isNoetherian_of_locallyOfFiniteType T.objSpec
  have hgood := MaxContactCoverData.isMaxContactCover_chosenCoverData T h.valid
    (hstar.exists_goodCover T h.valid h.orderLE)
  have hvc : (MaxContactCoverData.coverTriple T h.valid).IsAdmissibleImpl :=
    hstar.coverTriple_valid T h.valid h.orderLE hgood
  have := hvc.locallyOfFiniteType
  have := hvc.quasiCompactImpl
  have : IsNoetherianRing ↑(CommRingCat.of (MaxContactCoverData.coverTriple T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (MaxContactCoverData.coverTriple T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MaxContactCoverData.coverTriple T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (MaxContactCoverData.coverTriple T h.valid).scheme :=
    isNoetherian_of_locallyOfFiniteType (MaxContactCoverData.coverTriple T h.valid).objSpec
  constructor
  · intro i hi
    have := isNoetherian_blowupSequenceData_schemeAt T.scheme d i hi
    infer_instance
  · intro i hi
    have := isNoetherian_blowupSequenceData_schemeAt (MaxContactCoverData.coverTriple T h.valid).scheme
      (coverBlowupSequence hinv A T h.valid).toBlowupSequenceData i hi
    infer_instance

theorem orderAtLeMult_2 (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (T : MarkedIdealWithBoundary.{u})
    (hvImpl : T.IsAdmissibleImpl) (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.schemeAt i)) :
    orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  hstar.orderAt_level_le T hvImpl hordImpl s i hi x

private theorem imageIdealSheaf_inv_eq_comap {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    imageIdealSheaf φ.inv J = J.comap φ.hom := by
  have h1 : (imageIdealSheaf φ.inv J).comap φ.inv = J :=
    comap_map_of_isClosedImmersion φ.inv J
  have h2 : ((imageIdealSheaf φ.inv J).comap φ.inv).comap φ.hom = imageIdealSheaf φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc imageIdealSheaf φ.inv J = ((imageIdealSheaf φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem isAdmissible_and_dim_eq_withSchemeIdealBoundary_ker (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.objSpec = q)
    (J : Y.IdealSheafData) (hJImpl : (T.subst Y q J []).IsAdmissibleImpl)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) (imageIdealSheaf ε J) []).IsAdmissibleImpl ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) (imageIdealSheaf ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have hOneDivIdentity_3 : ε = (kerSubschemeIso e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, kerSubschemeIso_inv_comp]
  subst hOneDivIdentity_3
  have hsmq : AlgebraicGeometry.Smooth q := by
    have h := hJImpl.smooth
    rwa [MarkedIdealWithBoundary.withSchemeIdealBoundary_structureMorphism] at h
  have hftq : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := hJImpl.locallyOfFiniteType
    rwa [MarkedIdealWithBoundary.withSchemeIdealBoundary_structureMorphism] at h
  have hqcq : AlgebraicGeometry.QuasiCompact q := by
    have h := hJImpl.quasiCompactImpl
    rwa [MarkedIdealWithBoundary.withSchemeIdealBoundary_structureMorphism] at h
  have hnzJ : NonzeroOnComponents J := by
    have h := hJImpl.nonzeroOnComponents
    rwa [MarkedIdealWithBoundary.withSchemeIdealBoundary_ideal] at h
  have hkeyImpl : (Scheme.Hom.ker e).subschemeι ≫ T.objSpec
      = (kerSubschemeIso e).hom ≫ q := by
    rw [← hq, ← Category.assoc, kerSubschemeIso_hom_comp]
  have hsmImpl_2 : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) := by
    rw [hkeyImpl]
    infer_instance
  have hftImpl : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) := by
    rw [hkeyImpl]
    infer_instance
  have hqc' : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) := by
    rw [hkeyImpl]
    infer_instance
  have hnz : NonzeroOnComponents (imageIdealSheaf (kerSubschemeIso e).inv J) := by
    rw [imageIdealSheaf_inv_eq_comap (kerSubschemeIso e) J]
    exact nonzeroOnComponents_comap_iso_hom (kerSubschemeIso e) J hnzJ
  have hdim : krullDimSucc ((Scheme.Hom.ker e).subscheme) = krullDimSucc Y := by
    rw [krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim, krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim,
      topologicalKrullDim_eq_of_homeomorph (Scheme.homeoOfIso (kerSubschemeIso e))]
  exact ⟨⟨hvImpl.charZero, hftImpl, hnz, hvImpl.one_le_mult, hqc', hsmImpl_2,
    inStrictNormalCrossingPosition_nil ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)⟩, hdim⟩

end MaxContactFunctoriality

end FunctorialResolution

end
