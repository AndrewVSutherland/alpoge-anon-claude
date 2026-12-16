import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.IrreducibleComponentsEqOfStalkIsDomain
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformAvoidance
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.AffineResolutionConditions
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.DiscardedLocus

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem rangeEqSupport {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem mem_of_mem_support_vanishingIdeal {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem exists_iso_subscheme_vanishingIdeal_of_closure_range {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [rangeEqSupport, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have hBaseInProof_3 : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [hBaseInProof_3 y]; exact hy)⟩
  have hruImpl : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [hruImpl]; exact isClosed_univ)
  have hkerImpl : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hruImpl, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hkerImpl
  exact ⟨asIso ψ, hψ⟩

theorem exists_iso_of_range_base_eq {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have hKeq : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := exists_iso_subscheme_vanishingIdeal_of_closure_range f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := exists_iso_subscheme_vanishingIdeal_of_closure_range g (Scheme.Hom.ker f).support hB
    (by rw [← hKeq, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem isNoetherian_ambientLevel_ofAffine (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] :
    ∀ i ≤ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).lengthInProof,
      AlgebraicGeometry.IsNoetherian ((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard i) := by
  intro i hi
  have h := EmbeddedBlowupSequence.isNoetherian_schemeAt_2
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).toEmbeddedBlowupSequence i hi
  rw [AffineSpacePrincipalizationData.toEmbeddedBlowupSequence_schemeAt] at h
  exact h

private theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (mem_orderAtLeastLocus_one_iff I x).mp
    (orderAtLeastLocus_subset_of_le_ideal h 1 ((mem_orderAtLeastLocus_one_iff J x).mpr hx))

private theorem mem_support_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem mem_support_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [comapEqBase] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [comapEqBase]
      exact hx
    exact h

private theorem exists_mem_list_subset_of_isIrreducible {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro hclImpl hsub
      have hsubImpl : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have hacl : IsClosed (g a) := hclImpl a (List.mem_cons.mpr (Or.inl rfl))
      have hUcl : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => hclImpl t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ hacl hUcl hsubImpl with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, htsImpl⟩ := ih (fun t ht => hclImpl t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), htsImpl⟩

private theorem quasiCompact_strictTransformImmersion {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (comapSubschemeToScheme π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (comapSubschemeToScheme π Z J) := by
    rw [comapSubschemeIdentity]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((comapSubschemeToScheme π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem mem_support_strictTransform {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (comapSubschemeToScheme π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (strictTransform π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [rangeEqSupport]
    exact (mem_support_comap π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (mem_support_comap π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ comapSubscheme_2 π Z J := by
    rw [comapSubschemeEqComap]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(comapSubscheme_2 π Z J).ι.base := by
    have hRangeBase : Set.range ⇑(comapSubscheme_2 π Z J).ι.base
        = ((comapSubscheme_2 π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (comapSubscheme_2 π Z J).range_ι
    rw [hRangeBase]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(comapSubschemeToScheme π Z J).base y' = x := by
    rw [comapSubschemeIdentity]
    show ⇑(J.comap π).subschemeι.base (⇑(comapSubscheme_2 π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((strictTransform π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [strictTransformEqKer, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def principalizationSequenceIdeal {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (j : ℕ) :
    (S.existsLogCard j).IdealSheafData :=
  S.principalizationSequence.ideal j

private theorem exceptionalIdeal_mul_weakTransform_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (j : ℕ)
    (hj : j < S.lengthInProof) :
    idealSheafData (S.blowdown j) (S.ambientCenter j) * principalizationSequenceIdeal S (j + 1)
      = (principalizationSequenceIdeal S j).comap (S.blowdown j) :=
  S.principalizationSequence.ideal_succ j hj

private theorem weakTransform_le_ambientCenter {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (j : ℕ)
    (hj : j < S.lengthInProof) : principalizationSequenceIdeal S j ≤ S.ambientCenter j :=
  (vanishesAlong_iff_le _ _).mp (S.principalizationSequence.ideal_vanishes j hj)

private theorem boundaryIdentity {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (j : ℕ)
    (hj : j < S.lengthInProof) :
    S.boundaryImpl (j + 1)
      = List.map (strictTransform (S.blowdown j) (S.ambientCenter j)) (S.boundaryImpl j)
        ++ [idealSheafData (S.blowdown j) (S.ambientCenter j)] :=
  S.principalizationSequence.boundary_succ j hj

private theorem rangeIffStrictTransformIdeal {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl) (j : ℕ)
    (x : ↥(S.existsLogCard j)) :
    x ∈ Set.range ⇑(S.strictTransform_3 j).base ↔ x ∈ (S.strictTransformIdeal j).support := by
  have h : Set.range ⇑(S.strictTransform_3 j).base
      = (((S.strictTransformIdeal j).support : TopologicalSpace.Closeds ↥(S.existsLogCard j))
          : Set ↥(S.existsLogCard j)) := by
    rw [S.strictTransformEqStrictTransform j]
    exact rangeEqSupport _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.strictTransform_3 j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.strictTransformIdeal j).support : TopologicalSpace.Closeds ↥(S.existsLogCard j))
        : Set ↥(S.existsLogCard j)) := hx
    rw [← h] at h2
    exact h2

private theorem support_weakTransform_subset_range_or_boundary {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hbase : ∀ x : ↥(S.existsLogCard 0), x ∈ (principalizationSequenceIdeal S 0).support →
      x ∈ Set.range ⇑(S.strictTransform_3 0).base) :
    ∀ j ≤ S.lengthInProof, ∀ x : ↥(S.existsLogCard j), x ∈ (principalizationSequenceIdeal S j).support →
      x ∈ Set.range ⇑(S.strictTransform_3 j).base ∨ ∃ E ∈ S.boundaryImpl j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have hjltImpl : j < S.lengthInProof := hj
      have hNsImpl : AlgebraicGeometry.IsNoetherian (S.existsLogCard (j + 1)) := hN (j + 1) hj
      have hNSs : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard (j + 1)) := inferInstance
      have hxp : x ∈ (idealSheafData (S.blowdown j) (S.ambientCenter j)
          * principalizationSequenceIdeal S (j + 1)).support :=
        (mem_support_mul (idealSheafData (S.blowdown j) (S.ambientCenter j))
          (principalizationSequenceIdeal S (j + 1)) x).mpr (Or.inr hx)
      rw [exceptionalIdeal_mul_weakTransform_succ S j hjltImpl] at hxp
      have hx1 : ⇑(S.blowdown j).base x ∈ (principalizationSequenceIdeal S j).support :=
        (mem_support_comap (S.blowdown j) (principalizationSequenceIdeal S j) x).mp hxp
      by_cases hexc : x ∈ (idealSheafData (S.blowdown j) (S.ambientCenter j)).support
      · have hmem1Impl : idealSheafData (S.blowdown j) (S.ambientCenter j) ∈ S.boundaryImpl (j + 1) := by
          rw [boundaryIdentity S j hjltImpl]
          simp
        exact Or.inr ⟨_, hmem1Impl, hexc⟩
      · have hnc : ⇑(S.blowdown j).base x ∉ (S.ambientCenter j).support := by
          intro hc
          apply hexc
          have h6Impl : x ∈ ((S.ambientCenter j).comap (S.blowdown j)).support :=
            (mem_support_comap (S.blowdown j) (S.ambientCenter j) x).mpr hc
          rw [comapIdentity_3]
          exact h6Impl
        rcases ih (le_of_lt hjltImpl) (⇑(S.blowdown j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.blowdown j).base x ∈ (S.strictTransformIdeal j).support :=
            (rangeIffStrictTransformIdeal S j _).mp hA
          have h2 := mem_support_strictTransform (S.blowdown j) (S.ambientCenter j)
            (S.strictTransformIdeal j)
            (quasiCompact_strictTransformImmersion (S.blowdown j) (S.ambientCenter j)
              (S.strictTransformIdeal j)) x h1 hnc
          refine (rangeIffStrictTransformIdeal S (j + 1) x).mpr ?_
          rw [S.strictTransformIdeal_succ_eq_strictTransform j]
          exact h2
        · have hmem1Impl : strictTransform (S.blowdown j) (S.ambientCenter j) E
              ∈ S.boundaryImpl (j + 1) := by
            rw [boundaryIdentity S j hjltImpl]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have hmem2Impl := mem_support_strictTransform (S.blowdown j) (S.ambientCenter j) E
            (quasiCompact_strictTransformImmersion (S.blowdown j) (S.ambientCenter j) E) x hxE hnc
          exact Or.inr ⟨_, hmem1Impl, hmem2Impl⟩

private theorem detachedClopenInCenter_of_isNoetherian_of_support {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pYImpl : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pYImpl] (S : AffineSpacePrincipalizationData k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j))
    (hsupp : ∀ j ≤ S.lengthInProof, ∀ x : ↥(S.existsLogCard j), x ∈ (principalizationSequenceIdeal S j).support →
      x ∈ Set.range ⇑(S.strictTransform_3 j).base ∨ ∃ E ∈ S.boundaryImpl j, x ∈ E.support)
    (hmkImpl : ∀ j ≤ S.lengthInProof, ∀ C ∈ irreducibleComponents ↥(S.strictTransform_2 j), ∀ E ∈ S.boundaryImpl j,
      ¬ (⇑(S.strictTransform_3 j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard j)) : Set ↥(S.existsLogCard j)))) :
    S.DetachedClopenInCenter := by
  intro i hi
  have hNi : AlgebraicGeometry.IsNoetherian (S.existsLogCard i) := hN i hi.le
  have hNSi : TopologicalSpace.NoetherianSpace ↥(S.existsLogCard i) := inferInstance
  have hNoetherian : TopologicalSpace.NoetherianSpace ↥(S.strictTransform_2 i) :=
    S.topologicalSpaceNoetherianSpace_2 i hNSi
  have hsmW : AlgebraicGeometry.Smooth
      ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) := S.principalizationSequence.algebraicGeometrySmooth_3 i hi
  have hredW : AlgebraicGeometry.IsReduced (S.ambientCenter i).subscheme :=
    smooth_isReduced ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) hsmW
  have hNW : TopologicalSpace.NoetherianSpace ↥(S.ambientCenter i).subscheme := inferInstance
  have hrangeA : Set.range ⇑(S.strictTransform_3 i).base
      = (((S.strictTransformIdeal i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i))
          : Set ↥(S.existsLogCard i)) := by
    rw [S.strictTransformEqStrictTransform i]
    exact rangeEqSupport _
  have hrangeC : Set.range ⇑((S.ambientCenter i).subschemeι).base
      = (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i))
          : Set ↥(S.existsLogCard i)) :=
    rangeEqSupport _
  have hdom : ∀ x : ↥(S.ambientCenter i).subscheme,
      IsDomain (((S.ambientCenter i).subscheme).presheaf.stalk x) := fun x =>
    smooth_isDomain_stalk ((S.ambientCenter i).subschemeι ≫ S.schemeAtToSpec i) hsmW x
  have hsubr : ⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i
      ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
    rw [hrangeC]
    exact S.strictTransformSubsetAmbientCenter i
  have hRcl : IsClosed (Set.range ⇑(S.strictTransform_3 i).base ∪
      ⋃ E ∈ S.boundaryImpl i,
        ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i))) := by
    refine IsClosed.union ?_ ?_
    · rw [hrangeA]
      exact ((S.strictTransformIdeal i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundaryImpl i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.strictTransform_5 i,
      ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransform_3 i).base '' C)
        ∈ irreducibleComponents ↥(S.ambientCenter i).subscheme := by
    intro C hC
    obtain ⟨hCcomp, hCsub⟩ := (S.mem_detachedComponents i C).mp hC
    have himgImpl : IsIrreducible (⇑(S.strictTransform_3 i).base '' C) :=
      hCcomp.1.image _ ((S.strictTransform_3 i).continuous).continuousOn
    have hsubrC : ⇑(S.strictTransform_3 i).base '' C
        ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
      rw [hrangeC]
      exact hCsub
    refine ⟨isIrreducible_preimage_of_isEmbedding
      ((S.ambientCenter i).subschemeι.isEmbedding) himgImpl hsubrC, ?_⟩
    intro s hs hKs
    have hcimg : ⇑((S.ambientCenter i).subschemeι).base ''
        (⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransform_3 i).base '' C))
        = ⇑(S.strictTransform_3 i).base '' C := Set.image_preimage_eq_of_subset hsubrC
    have hFirrImpl : IsIrreducible (closure (⇑((S.ambientCenter i).subschemeι).base '' s)) :=
      (hs.image _ (((S.ambientCenter i).subschemeι).continuous).continuousOn).closure
    have hCsubF : ⇑(S.strictTransform_3 i).base '' C
        ⊆ closure (⇑((S.ambientCenter i).subschemeι).base '' s) := by
      rw [← hcimg]
      exact (Set.image_mono hKs).trans subset_closure
    have hcsI : ⇑((S.ambientCenter i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.strictTransform_3 i).base ∪
          ⋃ E ∈ S.boundaryImpl i,
            ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (S.ambientCenter i).support := by
        have h0 : ⇑((S.ambientCenter i).subschemeι).base w
            ∈ (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.existsLogCard i))
                : Set ↥(S.existsLogCard i)) := by
          rw [← hrangeC]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (principalizationSequenceIdeal S i).support :=
        mem_support_of_le (weakTransform_le_ambientCenter S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have hFsub : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.strictTransform_3 i).base ∪
          ⋃ E ∈ S.boundaryImpl i,
            ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i)) :=
      (IsClosed.closure_subset_iff hRcl).mpr hcsI
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirrImpl.2 _ _
        (by rw [hrangeA]; exact ((S.strictTransformIdeal i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundaryImpl i).finite_toSet (fun E _ => (E.support).2))
        hFsub with hcaseImpl | hcaseImpl
    · have hG := hCcomp.2
        (isIrreducible_preimage_of_isEmbedding ((S.strictTransform_3 i).isEmbedding) hFirrImpl hcaseImpl)
        (fun z hz => hCsubF (Set.mem_image_of_mem _ hz))
      have hclosureImpl : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
          ⊆ ⇑(S.strictTransform_3 i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset hcaseImpl]
        exact Set.image_mono hG
      intro z hz
      exact hclosureImpl (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := exists_mem_list_subset_of_isIrreducible hFirrImpl
        (fun E : (S.existsLogCard i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.existsLogCard i)) : Set ↥(S.existsLogCard i)))
        (S.boundaryImpl i) (fun E _ => (E.support).2) hcaseImpl
      exact ((hmkImpl i hi.le C hCcomp E hE) (hCsubF.trans hFE)).elim
  have hPreimageDiscarded : ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i)
      = ⋃₀ ((fun C : Set ↥(S.strictTransform_2 i) =>
          ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.strictTransform_3 i).base '' C))
            '' S.strictTransform_5 i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.detachedLocus_eq_sUnion i] at hw
      obtain ⟨C, hC, hwCImpl⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, hwCImpl, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, hwCImpl, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.detachedLocus_eq_sUnion i]
      exact ⟨C, hC, hwCImpl⟩
  have hopenU : IsOpen (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i)) := by
    rw [hPreimageDiscarded]
    refine isOpen_sUnion_of_irreducibleComponents _ ?_
    · intro ZsImpl hZs W hW hWnot
      obtain ⟨C, hC, rfl⟩ := hZs
      rw [Set.disjoint_left]
      intro z hz1Impl hz2
      have heqq := irreducibleComponents_eq_of_stalk_isDomain _ hdom (hcomp C hC) hW hz1Impl hz2
      refine hWnot ?_
      rw [← heqq]
      exact ⟨C, hC, rfl⟩
  have hembA : Topology.IsClosedEmbedding ⇑(S.strictTransform_3 i).base := by
    refine ⟨(S.strictTransform_3 i).isEmbedding, ?_⟩
    rw [hrangeA]
    exact ((S.strictTransformIdeal i).support).2
  have hclosedU : IsClosed (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i)) :=
    (hembA.isClosedMap _ (S.isClosedStrictTransform i)).preimage
      ((S.ambientCenter i).subschemeι).continuous
  obtain ⟨U, hUcoe⟩ : ∃ U : ((S.ambientCenter i).subscheme).Opens,
      (U : Set ↥(S.ambientCenter i).subscheme)
        = ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
          (⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i) :=
    ⟨⟨_, hopenU⟩, rfl⟩
  have hUcl : IsClosed ((U : Set ↥(S.ambientCenter i).subscheme)) := by
    rw [hUcoe]
    exact hclosedU
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.isClosedImmersion_2 U hUcl
  have : AlgebraicGeometry.IsReduced (S.strictTransformIdealSheafData i).subscheme := by
    rw [S.schemeIdentity_2 i]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hRangeDiscarded : Set.range ⇑(S.detachedSchemeStrictTransform i).base = S.strictTransform_4 i := by
    have h1 : Set.range ⇑(S.detachedSchemeStrictTransform i).base
        = (((S.strictTransformIdealSheafData i).support : TopologicalSpace.Closeds ↥(S.strictTransform_2 i))
            : Set ↥(S.strictTransform_2 i)) := rangeEqSupport _
    rw [h1, S.schemeIdentity_2 i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.detachedClosureEqStrictTransform i]
  have hrf : Set.range ⇑(S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i).base
      = ⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i := by
    rw [Scheme.Hom.range_comp_base, hRangeDiscarded]
  have hrUImpl : Set.range ⇑U.ι.base = (U : Set ↥(S.ambientCenter i).subscheme) := U.range_ι
  have hrgImpl : Set.range ⇑(U.ι ≫ (S.ambientCenter i).subschemeι).base
      = ⇑(S.strictTransform_3 i).base '' S.strictTransform_4 i := by
    rw [Scheme.Hom.range_comp_base, hrUImpl, hUcoe]
    exact Set.image_preimage_eq_of_subset hsubr
  obtain ⟨e, he⟩ := exists_iso_of_range_base_eq (S.detachedSchemeStrictTransform i ≫ S.strictTransform_3 i)
    (U.ι ≫ (S.ambientCenter i).subschemeι) (hrf.trans hrgImpl.symm)
  exact ⟨U, hUcl, e, he⟩

private theorem detachedClopenInCenter_ofAffine (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] :
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).DetachedClopenInCenter := by
  have hN := isNoetherian_ambientLevel_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl
  have hcl0 :
      IsClosed (Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 0).base) := by
    rw [(AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformEqStrictTransform 0, rangeEqSupport]
    exact (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransformIdeal 0).support).2
  have heq : principalizationSequenceIdeal (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 0).base, hcl0⟩ :
          TopologicalSpace.Closeds ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard 0)) :=
    OpenImmersionRestriction.principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal
      (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A hcl0
  have hbase : ∀ x : ↥((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).existsLogCard 0),
      x ∈ (principalizationSequenceIdeal (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl) 0).support →
        x ∈ Set.range ⇑((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).strictTransform_3 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_of_mem_support_vanishingIdeal _ x hx
  refine detachedClopenInCenter_of_isNoetherian_of_support _ hN (support_weakTransform_subset_range_or_boundary _ hN hbase) ?_
  intro j hj C hC E hE
  exact OpenImmersionRestriction.not_image_irreducibleComponent_subset_boundary_support
    (affineSpaceEmbeddingDatum hembImpl hsnc hsmImpl k Y pYImpl) A j hj C hC E hE

theorem affineDetachedSmooth (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) :
    AffineDetachedSmooth A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _ i hi
  obtain ⟨T, hTcl, e, he⟩ := detachedClopenInCenter_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl i hi
  have hsmC : AlgebraicGeometry.Smooth
      (((AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).ambientCenter i).subschemeι
        ≫ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).schemeAtToSpec i) :=
    (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).principalizationSequence.algebraicGeometrySmooth_3 i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.isClosedImmersion_2 T hTcl
  have key := congrArg
    (fun m => m ≫ (AffineSpacePrincipalizationData.ofAffine A hembImpl hsnc hsmImpl k Y pYImpl).schemeAtToSpec i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem affineDetachedClopenInCenter (A : PrincipalizationAlgorithm.{u})
    (hembImpl : AffineEmbedsIntoAffineSpace.{u}) (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u})
    (hsmImpl : AffineSpaceIsSmooth.{u}) :
    AffineDetachedClopenInCenter A hembImpl hsnc hsmImpl := by
  intro k _ _ Y pYImpl _ _ _ _
  exact detachedClopenInCenter_ofAffine A hembImpl hsnc hsmImpl k Y pYImpl

end FunctorialResolution

end
