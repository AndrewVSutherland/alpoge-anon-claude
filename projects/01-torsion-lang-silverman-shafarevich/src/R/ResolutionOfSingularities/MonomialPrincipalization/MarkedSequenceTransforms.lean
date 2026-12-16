import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.BlowupChartComputations
import R.ResolutionOfSingularities.StrictTransforms.SmoothCompOfIsBlowupAlongIdealSheaf
import R.ResolutionOfSingularities.StrictTransforms.StrictNormalCrossingsBlowup
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubschemeIso
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MonomialPrincipalization.IsoInvariance
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem inStrictNormalCrossingPosition_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : InStrictNormalCrossingPosition q L) :
    InStrictNormalCrossingPosition (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [inStrictNormalCrossingPosition_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact PrincipalizationIsoTransport.isSmoothDivisor_comap_iso q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      EtaleChart.injectiveIdentity_2 q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti htjImpl
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti htjImpl
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hsome i hi' t ht, EtaleChart.ofIso_coordIdeal]

namespace MarkedSequenceOfBlowups

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem projectionToSpec_zero (s : MarkedSequenceOfBlowups p I m E) :
    s.projectionToSpec 0 = s.toSequenceOfBlowups.isoZero.hom ≫ p := by
  rw [MarkedSequenceOfBlowups.projectionToSpec_eq, MarkedSequenceOfBlowups.projectionToBase_zero]

theorem projectionToSpec_succ (s : MarkedSequenceOfBlowups p I m E) (i : ℕ) :
    s.projectionToSpec (i + 1) = s.toSequenceOfBlowups.transitionMapSucc i ≫ s.projectionToSpec i := by
  have h : s.toSequenceOfBlowups.transitionMapSucc i ≫ s.toSequenceOfBlowups.objSpec i
      = s.toSequenceOfBlowups.objSpec (i + 1) := by
    rw [s.toSequenceOfBlowups.blowupMorphism_eq_transitionMap i]
    exact s.toSequenceOfBlowups.transitionMap_comp_projectionToBase (Nat.le_succ i)
  rw [MarkedSequenceOfBlowups.projectionToSpec_eq, MarkedSequenceOfBlowups.projectionToSpec_eq, ← h, Category.assoc]

theorem isNoetherian_schemeAt (isLocallyGeneratedByNonZeroDivisor_12 : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherianImpl
      exact isNoetherian_of_iso s.toSequenceOfBlowups.isoZero.symm
  | succ n ih =>
      have hn : n < s.toSequenceOfBlowups.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt n) := ih (le_of_lt hn)
      exact isNoetherian_of_isBlowupAlongIdealSheaf (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn)

end MarkedSequenceOfBlowups

private theorem smooth_and_inStrictNormalCrossingPosition_projectionToSpec (hcart : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) :
    ∀ i : ℕ, i ≤ s.toSequenceOfBlowups.length →
      AlgebraicGeometry.Smooth (s.projectionToSpec i) ∧ InStrictNormalCrossingPosition (s.projectionToSpec i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.objSpec := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [MarkedSequenceOfBlowups.projectionToSpec_zero]
        infer_instance
      · rw [MarkedSequenceOfBlowups.projectionToSpec_zero, s.boundary_zero]
        exact inStrictNormalCrossingPosition_comap_iso T.objSpec s.toSequenceOfBlowups.isoZero T.boundary hT.sncImpl
  | succ n ih =>
      intro hn
      have hn' : n < s.toSequenceOfBlowups.length := hn
      obtain ⟨hsmImpl, hsnc⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.projectionToSpec n) := hsmImpl
      have : AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt (n + 1)) :=
        MarkedSequenceOfBlowups.isNoetherian_schemeAt hcart hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toSequenceOfBlowups.schemeAt (n + 1)) := inferInstance
      have hπ := s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn'
      have hZE : HasStrictNormalCrossingsWith (s.projectionToSpec n) (s.toSequenceOfBlowups.center n) (s.boundary n) := by
        rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
        exact s.center_snc n hn'
      refine ⟨?_, ?_⟩
      · rw [MarkedSequenceOfBlowups.projectionToSpec_succ]
        exact smooth_comp_of_isBlowupAlongIdealSheaf hZE hπ
      · rw [MarkedSequenceOfBlowups.projectionToSpec_succ, s.boundary_succ n hn']
        exact inStrictNormalCrossingPosition_strictTransform_append (s.projectionToSpec n) (s.toSequenceOfBlowups.transitionMapSucc n)
          (s.toSequenceOfBlowups.center n) (s.boundary n) hπ hsnc hZE

namespace MarkedSequenceOfBlowups

theorem smooth_projectionToSpec (hcart : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    AlgebraicGeometry.Smooth (s.projectionToSpec i) :=
  (smooth_and_inStrictNormalCrossingPosition_projectionToSpec hcart hT s i hi).1

theorem inStrictNormalCrossingPosition (hcart : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    InStrictNormalCrossingPosition (s.projectionToSpec i) (s.boundary i) :=
  (smooth_and_inStrictNormalCrossingPosition_projectionToSpec hcart hT s i hi).2

theorem smooth_projectionToBase_comp_2 (hcart : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    AlgebraicGeometry.Smooth (s.toSequenceOfBlowups.objSpec i ≫ T.objSpec) := by
  rw [← MarkedSequenceOfBlowups.projectionToSpec_eq]
  exact smooth_projectionToSpec hcart hT s i hi

theorem inStrictNormalCrossingPositionObj_2 (hcart : EffectiveCartierSupportContainsNoComponent.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ)
    (hi : i ≤ s.toSequenceOfBlowups.length) :
    InStrictNormalCrossingPosition (s.toSequenceOfBlowups.objSpec i ≫ T.objSpec) (s.boundary i) := by
  rw [← MarkedSequenceOfBlowups.projectionToSpec_eq]
  exact inStrictNormalCrossingPosition hcart hT s i hi

end MarkedSequenceOfBlowups

def DimensionNonincreasingAlongBlowups : Prop :=
  ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → ∀ (s : T.SequenceOfBlowups_2) (i : ℕ), i ≤ s.toSequenceOfBlowups.length →
    krullDimSucc (s.toSequenceOfBlowups.schemeAt i) ≤ T.dim

namespace MarkedIdealWithBoundary

def existsLogCard (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toSequenceOfBlowups.schemeAt i
  objSpec := s.projectionToSpec i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem transformAt_baseField (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).base = T.base := rfl

@[simp]
theorem transformAt_scheme (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).scheme = s.toSequenceOfBlowups.schemeAt i := rfl

@[simp]
theorem transformAt_structureMorphism (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).objSpec = s.projectionToSpec i := rfl

@[simp]
theorem transformAt_ideal (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).ideal = s.ideal i := rfl

@[simp]
theorem transformAt_mult (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).mult = T.mult := rfl

@[simp]
theorem transformAt_boundary (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).boundary = s.boundary i := rfl

@[simp]
theorem transformAt_dim (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2) (i : ℕ) :
    (T.existsLogCard s i).dim = krullDimSucc (s.toSequenceOfBlowups.schemeAt i) := rfl

theorem IsAdmissibleImpl.existsLogCard (hcart : EffectiveCartierSupportContainsNoComponent.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    (T.existsLogCard s i).IsAdmissibleImpl := by
  obtain ⟨hsmImpl, hsnc⟩ := smooth_and_inStrictNormalCrossingPosition_projectionToSpec hcart hT s i hi
  have : AlgebraicGeometry.Smooth (s.projectionToSpec i) := hsmImpl
  have : AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt i) :=
    MarkedSequenceOfBlowups.isNoetherian_schemeAt hcart hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toSequenceOfBlowups.schemeAt i) := inferInstance
  refine
    { charZero := hT.charZero
      locallyOfFiniteType := ?_
      nonzeroOnComponents := MarkedSequenceOfBlowups.nonzeroOnComponentsIdeal hcart hT s i hi
      one_le_mult := hT.one_le_mult
      quasiCompactImpl := ?_
      smooth := hsmImpl
      sncImpl := hsnc }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.projectionToSpec i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.projectionToSpec i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem transformAt_dim_le (hdim : DimensionNonincreasingAlongBlowups.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    (T.existsLogCard s i).dim ≤ T.dim :=
  hdim T hT s i hi

end MarkedIdealWithBoundary

end FunctorialResolution

end
