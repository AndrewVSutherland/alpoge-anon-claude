import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.BlowupsOfSchemes.EmbeddedResolution.StrictNormalCrossingsOpenImmersion
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.ChartIsolation
import R.BlowupsOfSchemes.EmbeddedResolution.RestrictionToOpens
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.EmbeddedResolution.StrictTransformMapIterate
import R.BlowupsOfSchemes.EmbeddedResolution.DetachedLocus
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace EmbeddedBlowupSequence

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]

def AvoidsCenters (S : EmbeddedBlowupSequence k Y pYImpl) : ∀ (i : ℕ), ↥(S.existsLogCard i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) ∧
        AvoidsCenters S i ((S.blowdown i).base x)

@[simp] theorem avoidsCenters_zero (S : EmbeddedBlowupSequence k Y pYImpl) (x : ↥(S.existsLogCard 0)) : S.AvoidsCenters 0 x := trivial

@[simp] theorem avoidsCenters_succ_iff (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ) (x : ↥(S.existsLogCard (i + 1))) :
    S.AvoidsCenters (i + 1) x ↔
      ((S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) ∧
        S.AvoidsCenters i ((S.blowdown i).base x)) :=
  Iff.rfl

private theorem cMemIrreducibleComponents [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedBlowupSequence k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) :
    ∀ (i : ℕ), i ≤ S.lengthInProof → ∀ C : Set ↥(S.strictTransform_2 i),
      C ∈ irreducibleComponents ↥(S.strictTransform_2 i) →
      ∀ ξ : ↥(S.strictTransform_2 i), IsGenericPoint ξ C →
      S.AvoidsCenters i ((S.strictTransform_3 i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.avoidsCenters_zero _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.lengthInProof := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', existsCongr, hfr⟩ := S.exists_irreducibleComponent_isGenericPoint_strictTransformMap hN i hi' C hC ξ hξ
    have key : (S.strictTransform_3 i).base ((S.strictTransformMap i).base ξ)
        = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base ξ) := by
      have h : (S.strictTransformMap i ≫ S.strictTransform_3 i).base ξ
          = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base ξ := by
        rw [S.strictTransformMapEqStrict i]
      simpa using h
    refine (S.avoidsCenters_succ_iff i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.notMem_ambientCenter_support_of_isGenericPoint i C' hC' hfr _ existsCongr
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ existsCongr

theorem avoidsCentersStrictTransform [AlgebraicGeometry.IsReduced Y] (S : EmbeddedBlowupSequence k Y pYImpl)
    (hN : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i ≤ S.lengthInProof)
    (C : Set ↥(S.strictTransform_2 i)) (hC : C ∈ irreducibleComponents ↥(S.strictTransform_2 i))
    (ξ : ↥(S.strictTransform_2 i)) (hξ : IsGenericPoint ξ C) :
    S.AvoidsCenters i ((S.strictTransform_3 i).base ξ) :=
  cMemIrreducibleComponents S hN i hi C hC ξ hξ

theorem algebraicGeometryIsOpenImmersion (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ) (hi : i < S.lengthInProof)
    (U : (S.existsLogCard (i + 1)).Opens)
    (hU : (U : Set ↥(S.existsLogCard (i + 1))) ⊆
      ⇑(S.blowdown i).base ⁻¹' ((S.ambientCenterSupportCompl i : (S.existsLogCard i).Opens) : Set ↥(S.existsLogCard i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.blowdown i) := by
  have : CategoryTheory.IsIso (S.blowdown i ∣_ S.ambientCenterSupportCompl i) :=
    S.isIso_blowdown_restrict_ambientCenterSupportCompl i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.blowdown i ∣_ S.ambientCenterSupportCompl i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.ambientCenterSupportCompl i) := by
    intro x hx
    exact hU hx
  have key : (S.existsLogCard (i + 1)).homOfLE hle ≫
      ((S.blowdown i ∣_ S.ambientCenterSupportCompl i) ≫ (S.ambientCenterSupportCompl i).ι) = U.ι ≫ S.blowdown i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem blowdownMemStrictTransform (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ)
    (C : Set ↥(S.strictTransform_2 (i + 1))) (η : ↥(S.strictTransform_2 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictTransform_2 i)) (existsCongr : IsGenericPoint ((S.strictTransformMap i).base η) C')
    (x : ↥(S.existsLogCard (i + 1))) (hx : x ∈ ⇑(S.strictTransform_3 (i + 1)).base '' C) :
    (S.blowdown i).base x ∈ ⇑(S.strictTransform_3 i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.strictTransformMap i).base := (S.strictTransformMap i).base.hom.continuous
  have hIsIrreducibleEqGenericPointMem : closure ({η} : Set ↥(S.strictTransform_2 (i + 1))) = C := hη
  have hClosureIdentity_2 : closure ({(S.strictTransformMap i).base η} : Set ↥(S.strictTransform_2 i)) = C' := existsCongr
  have hclosed : IsClosed (⇑(S.strictTransformMap i).base ⁻¹' C') := by
    rw [← hClosureIdentity_2]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.strictTransformMap i).base ⁻¹' C' := by
    rw [← hIsIrreducibleEqGenericPointMem]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← hClosureIdentity_2]
    exact subset_closure rfl
  refine ⟨(S.strictTransformMap i).base c, hsub hc, ?_⟩
  have key : ((S.strictTransformMap i) ≫ (S.strictTransform_3 i)).base c
      = ((S.strictTransform_3 (i + 1)) ≫ (S.blowdown i)).base c := by
    rw [S.strictTransformMapEqStrict i]
  simpa using key

private theorem mem_closure_singleton_of_base_mem {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (hoe : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [comp_base_apply V.ι π (⟨x, hx⟩ : ↥V), comp_base_apply V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := hoe.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem xMemStrictTransform [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedBlowupSequence k Y pYImpl) (i : ℕ) (hi : i < S.lengthInProof)
    (C : Set ↥(S.strictTransform_2 (i + 1))) (η : ↥(S.strictTransform_2 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictTransform_2 i)) (existsCongr : IsGenericPoint ((S.strictTransformMap i).base η) C')
    (x : ↥(S.existsLogCard (i + 1)))
    (hx : (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)))
    (hmem : (S.blowdown i).base x ∈ ⇑(S.strictTransform_3 i).base '' C') :
    x ∈ ⇑(S.strictTransform_3 (i + 1)).base '' C := by
  have hgenericImage : IsGenericPoint ((S.strictTransform_3 (i + 1)).base η) (⇑(S.strictTransform_3 (i + 1)).base '' C) :=
    FunctorialResolution.isGenericPoint_image_of_isClosedEmbedding (S.topologyIsClosedEmbedding (i + 1)) hη
  have hgenericImagePrev : IsGenericPoint ((S.strictTransform_3 i).base ((S.strictTransformMap i).base η))
      (⇑(S.strictTransform_3 i).base '' C') :=
    FunctorialResolution.isGenericPoint_image_of_isClosedEmbedding (S.topologyIsClosedEmbedding i) existsCongr
  have hclA : closure ({(S.strictTransform_3 (i + 1)).base η} : Set ↥(S.existsLogCard (i + 1)))
      = ⇑(S.strictTransform_3 (i + 1)).base '' C := hgenericImage
  have hclB : closure ({(S.strictTransform_3 i).base ((S.strictTransformMap i).base η)} : Set ↥(S.existsLogCard i))
      = ⇑(S.strictTransform_3 i).base '' C' := hgenericImagePrev
  have key : (S.strictTransform_3 i).base ((S.strictTransformMap i).base η)
      = (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base η) := by
    have h : (S.strictTransformMap i ≫ S.strictTransform_3 i).base η
        = (S.strictTransform_3 (i + 1) ≫ S.blowdown i).base η := by
      rw [S.strictTransformMapEqStrict i]
    simpa using h
  have hclosureImpl_2 : (S.blowdown i).base x ∈
      closure ({(S.blowdown i).base ((S.strictTransform_3 (i + 1)).base η)} : Set ↥(S.existsLogCard i)) := by
    rw [← key, hclB]
    exact hmem
  have hy₀ : (S.blowdown i).base ((S.strictTransform_3 (i + 1)).base η) ∉
      ((S.ambientCenter i).support : Set ↥(S.existsLogCard i)) := by
    intro hmemc
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr hmemc)
      ((S.ambientCenter i).support).2 hclosureImpl_2)
  obtain ⟨V, hVdef⟩ : ∃ V : (S.existsLogCard (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.ambientCenterSupportCompl i) := ⟨_, rfl⟩
  have hVsub : (V : Set ↥(S.existsLogCard (i + 1))) ⊆
      ⇑(S.blowdown i).base ⁻¹'
        ((S.ambientCenterSupportCompl i : (S.existsLogCard i).Opens) : Set ↥(S.existsLogCard i)) := by
    rw [hVdef]
    intro y hy
    exact hy
  have hoi : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.blowdown i) :=
    S.algebraicGeometryIsOpenImmersion i hi V hVsub
  have hxV : x ∈ V := by
    rw [hVdef]
    exact hx
  have hyV : (S.strictTransform_3 (i + 1)).base η ∈ V := by
    rw [hVdef]
    exact hy₀
  have hmainImpl := mem_closure_singleton_of_base_mem (S.blowdown i) V
    (V.ι ≫ S.blowdown i).isOpenEmbedding hxV hyV hclosureImpl_2
  rw [← hclA]
  exact hmainImpl

theorem blowdownIffStrictTransform [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedBlowupSequence k Y pYImpl)
    (algebraicGeometryIsNoetherian : ∀ j ≤ S.lengthInProof, AlgebraicGeometry.IsNoetherian (S.existsLogCard j)) (i : ℕ) (hi : i < S.lengthInProof)
    (C : Set ↥(S.strictTransform_2 (i + 1))) (η : ↥(S.strictTransform_2 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictTransform_2 i)) (existsCongr : IsGenericPoint ((S.strictTransformMap i).base η) C')
    (x : ↥(S.existsLogCard (i + 1)))
    (hx : (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.existsLogCard i))) :
    ((S.blowdown i).base x ∈ ⇑(S.strictTransform_3 i).base '' C') ↔ (x ∈ ⇑(S.strictTransform_3 (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact xMemStrictTransform S i hi C η hη C' existsCongr x hx hmem
  · intro hxC
    exact blowdownMemStrictTransform S i C η hη C' existsCongr x hxC

end EmbeddedBlowupSequence

namespace OpenImmersionRestriction

theorem mem_support_of_mem_support_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [FunctorialResolution.comapEqBase] at hx
  exact hx

def reducedVanishingAssignment : VanishingAssignment.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem preimage_congr_of_inter_eq {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem vanishingIdeal_ideal_eq_of_inter_eq {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (preimage_congr_of_inter_eq h (fun a => (V.2.fromSpec).base a) hg)

theorem agreeNear_vanishingIdeal_of_inter_eq {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    AgreeNear (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (agreeNear_iff _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine vanishingIdeal_ideal_eq_of_inter_eq Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem comap_eq_comap_mul_of_comap_eq_top {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have hPtop : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [hPtop, ← Ideal.one_eq_top, one_mul]

theorem comap_eq_comap_comp_of_mul_eq {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine comap_eq_comap_mul_of_comap_eq_top _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
  [AlgebraicGeometry.QuasiCompact pYImpl]

omit [AlgebraicGeometry.QuasiCompact pYImpl] in
theorem isNoetherian_schemeAt_toEmbeddedBlowupSequence (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    ∀ i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof,
      AlgebraicGeometry.IsNoetherian ((D.toEmbeddedBlowupSequence A).existsLogCard i) :=
  fun i hi => (D.toEmbeddedBlowupSequence A).isNoetherian_schemeAt_2 i hi

private theorem forall_not_avoidsCenters_of_mem_boundary_support (D : EmbeddingDatum k Y pYImpl)
    (A : PrincipalizationAlgorithm.{u}) :
    ∀ (i : ℕ), i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ E : ((principalizationOfEmbedding k Y pYImpl D A).schemeAt i).IdealSheafData,
        E ∈ (principalizationOfEmbedding k Y pYImpl D A).boundary i →
        ∀ x : ↥((D.toEmbeddedBlowupSequence A).existsLogCard i),
          x ∈ (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i)) →
          ¬ (D.toEmbeddedBlowupSequence A).AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx hclImpl
      rw [(principalizationOfEmbedding k Y pYImpl D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hclImpl
      have hilt : i < (principalizationOfEmbedding k Y pYImpl D A).length := hi
      rw [(principalizationOfEmbedding k Y pYImpl D A).boundaryIdentity i hilt, List.mem_append] at hE
      have hcl' := ((D.toEmbeddedBlowupSequence A).avoidsCenters_succ_iff i x).mp hclImpl
      rcases hE with hE | hE
      · obtain ⟨E', hEImpl, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i)).support :
            Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (FunctorialResolution.comap_le_strictTransform
              ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i)
              ((principalizationOfEmbedding k Y pYImpl D A).center i) E') hx
        have hmem2Impl : ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i).base x ∈
            (E'.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i)) :=
          mem_support_of_mem_support_comap ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hEImpl _ hmem2Impl hcl'.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(principalizationOfEmbedding k Y pYImpl D A).exceptionalIdeal_eq i] at hx
        have hmem2Impl : ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i).base x ∈
            (((principalizationOfEmbedding k Y pYImpl D A).center i).support :
              Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i)) :=
          mem_support_of_mem_support_comap ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i)
            ((principalizationOfEmbedding k Y pYImpl D A).center i) x hx
        exact hcl'.1 hmem2Impl

theorem not_avoidsCenters_of_mem_boundary_support (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (i : ℕ) (hi : i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof)
    (E : ((principalizationOfEmbedding k Y pYImpl D A).schemeAt i).IdealSheafData)
    (hE : E ∈ (principalizationOfEmbedding k Y pYImpl D A).boundary i)
    (x : ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))
    (hx : x ∈ (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i))) :
    ¬ (D.toEmbeddedBlowupSequence A).AvoidsCenters i x :=
  forall_not_avoidsCenters_of_mem_boundary_support D A i hi E hE x hx

private theorem ker_congr {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem ker_comap_iso_hom_eq_ker_comp_inv {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := ker_congr h2.symm
  rw [h3]
  exact FunctorialResolution.comap_ker_comp_of_isOpenImmersion (j ≫ e.inv) e.hom

private theorem radical_ker_eq_of_isReduced_2 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have hradImpl : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) hradImpl
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem radical_eq_of_eq_ker {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact radical_ker_eq_of_isReduced_2 f

theorem principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (hclImpl : IsClosed (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base)) :
    (principalizationOfEmbedding k Y pYImpl D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base, hclImpl⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0)) := by
  have hB : (D.toEmbeddedBlowupSequence A).strictTransformIdeal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (principalizationOfEmbedding k Y pYImpl D A).isoZero.inv) :=
    EmbeddedBlowupSequence.strictTransformIdeal_zero (D.toEmbeddedBlowupSequence A)
  have hA : (principalizationOfEmbedding k Y pYImpl D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (principalizationOfEmbedding k Y pYImpl D A).isoZero.inv) := by
    rw [IdealBlowupSequence.ideal_zero, FunctorialResolution.SequenceOfBlowups.projectionToBase_zero]
    exact ker_comap_iso_hom_eq_ker_comp_inv D.emb (principalizationOfEmbedding k Y pYImpl D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base, hclImpl⟩ :
      TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0))
      = ((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0))
  have hradImpl : ((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0).radical = (D.toEmbeddedBlowupSequence A).strictTransformIdeal 0 :=
    radical_eq_of_eq_ker ((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0)
      (D.emb ≫ (principalizationOfEmbedding k Y pYImpl D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base, hclImpl⟩ :
        TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0))
      = (D.toEmbeddedBlowupSequence A).strictTransformIdeal 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact hradImpl
  exact hA.trans (hB.symm.trans key.symm)

def AgreesWithComponentsOrderOne (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i),
  ∀ ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C),
    AgreeNear ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i)))
        (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) ∧
      orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
        (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) = 1

private theorem eq_of_specializes_of_isField_stalk {X : Scheme.{u}} (x : ↥X)
    (hfieldImpl : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := hfieldImpl.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem closure_singleton_mem_irreducibleComponents {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem eq_of_specializes_iso_hom {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← comp_base_apply e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← comp_base_apply e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem notIsFieldToEmbeddedBlowupSequence {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0)) :
    ¬ IsField ↑(((D.toEmbeddedBlowupSequence A).existsLogCard 0).presheaf.stalk
      (((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ)) := by
  intro hfieldImpl
  have hB : (D.toEmbeddedBlowupSequence A).strictTransformIdeal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (principalizationOfEmbedding k Y pYImpl D A).isoZero.inv) :=
    EmbeddedBlowupSequence.strictTransformIdeal_zero (D.toEmbeddedBlowupSequence A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (principalizationOfEmbedding k Y pYImpl D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (principalizationOfEmbedding k Y pYImpl D A).isoZero.inv) :=
    ker_comap_iso_hom_eq_ker_comp_inv D.emb (principalizationOfEmbedding k Y pYImpl D A).isoZero
  have hxsupp : ((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ ∈
      ((((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0).support) : Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.toEmbeddedBlowupSequence A).strictTransformIdeal 0)]
    exact ⟨ξ, rfl⟩
  have hz : (principalizationOfEmbedding k Y pYImpl D A).isoZero.hom.base
        (((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.ambientImpl) := by
    refine mem_support_of_mem_support_comap (principalizationOfEmbedding k Y pYImpl D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact hxsupp
  have hnogen : ∀ y, y ⤳ ((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ
      → y = ((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ :=
    fun y hy => eq_of_specializes_of_isField_stalk _ hfieldImpl y hy
  have hcomp := closure_singleton_mem_irreducibleComponents
    ((principalizationOfEmbedding k Y pYImpl D A).isoZero.hom.base (((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ))
    (eq_of_specializes_iso_hom (principalizationOfEmbedding k Y pYImpl D A).isoZero
      (((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ) hnogen)
  exact D.nonzeroOnComponents_ker _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem agreesWithComponentsOrderOne_zero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    AgreesWithComponentsOrderOne D A 0 := by
  classical
  intro C hC ξ hξ hCcl
  have : AlgebraicGeometry.IsLocallyNoetherian ((principalizationOfEmbedding k Y pYImpl D A).schemeAt 0) :=
    ((D.toEmbeddedBlowupSequence A).isNoetherian_schemeAt_2 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) :=
    (D.toEmbeddedBlowupSequence A).topologicalSpaceNoetherianSpace (isNoetherian_schemeAt_toEmbeddedBlowupSequence D A) 0
      (Nat.zero_le _)
  have hembImpl := (D.toEmbeddedBlowupSequence A).topologyIsClosedEmbedding 0
  have hclr : IsClosed (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base) := hembImpl.isClosed_range
  have hid0 := principalizationOfEmbedding_ideal_zero_eq_vanishingIdeal D A hclr
  set notInPrime : Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) \ {C}),
      ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C'' with hBaddef
  have hfin : (irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have hBadcl : IsClosed notInPrime := by
    rw [hBaddef]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      hembImpl.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ ∈ notInPrimeᶜ := by
    intro hmem
    rw [hBaddef] at hmem
    obtain ⟨C'', hCMemIUnion, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, hzC'', hz⟩ := hxim
    have hXIdentity_8 : z = ξ := hembImpl.injective hz
    subst hXIdentity_8
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hzC'')
        (isClosed_of_mem_irreducibleComponents C'' hCMemIUnion.1)
    exact hCMemIUnion.2 (subset_antisymm (hC.2 hCMemIUnion.1.1 hsub) hsub)
  have hinterImpl : (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base) ∩ notInPrimeᶜ
      = (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C) ∩ notInPrimeᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [hBaddef]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ξ)
      (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C) :=
    FunctorialResolution.isGenericPoint_image_of_isClosedEmbedding hembImpl hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base))
      (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ hembImpl.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨hbirr, hbrImpl⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ⁻¹' b) :=
        FunctorialResolution.isIrreducible_preimage_of_isEmbedding hembImpl.isEmbedding hbirr hbrImpl
      have hCsub : C ⊆ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre hCsub
      obtain ⟨z, rfl⟩ := hbrImpl hy
      exact ⟨z, hle hy, rfl⟩
  have hfieldImpl := notIsFieldToEmbeddedBlowupSequence D A ξ
  refine ⟨?_, ?_⟩
  · rw [hid0]
    exact agreeNear_vanishingIdeal_of_inter_eq _ _ ⟨notInPrimeᶜ, hBadcl.isOpen_compl⟩ _ hxU hinterImpl
  · rw [hid0]
    exact FunctorialResolution.orderAt_vanishingIdeal_eq_one_of_not_isField _ _ _ hmax hgen hfieldImpl

private theorem agreesWithComponentsOrderOne_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.toEmbeddedBlowupSequence A).lengthInProof) (ih : AgreesWithComponentsOrderOne D A i) :
    AgreesWithComponentsOrderOne D A (i + 1) := by
  classical
  intro C hC η hQuasiSoberSober hCcl
  have hN := isNoetherian_schemeAt_toEmbeddedBlowupSequence D A
  have hi' : i < (D.toEmbeddedBlowupSequence A).lengthInProof := Nat.lt_of_succ_le hi
  have hilt : i < (principalizationOfEmbedding k Y pYImpl D A).length := hi'
  obtain ⟨C', hExistsCongr_2, existsCongr, hfr⟩ :=
    (D.toEmbeddedBlowupSequence A).exists_irreducibleComponent_isGenericPoint_strictTransformMap hN i hi' C hC η hQuasiSoberSober
  have hIsClosedIdentity : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C') :=
    ((D.toEmbeddedBlowupSequence A).topologyIsClosedEmbedding i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' hExistsCongr_2)
  obtain ⟨hagImpl, hordImpl⟩ := ih C' hExistsCongr_2 _ existsCongr hIsClosedIdentity
  obtain ⟨V, hxV, hVeqImpl⟩ := (agreeNear_iff _ _ _).mp hagImpl
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.toEmbeddedBlowupSequence A).existsLogCard i).Opens, V' = V := ⟨V, rfl⟩
  have hkeyImpl : ((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base (((D.toEmbeddedBlowupSequence A).strictTransformMap i).base η)
      = ((D.toEmbeddedBlowupSequence A).blowdown i).base (((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η) := by
    have h : ((D.toEmbeddedBlowupSequence A).strictTransformMap i ≫ (D.toEmbeddedBlowupSequence A).strictTransform_3 i).base η
        = ((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1) ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base η := by
      rw [(D.toEmbeddedBlowupSequence A).strictTransformMapEqStrict i]
    simpa using h
  have hnot :=
    (D.toEmbeddedBlowupSequence A).notMem_ambientCenter_support_of_isGenericPoint i C' hExistsCongr_2 hfr _ existsCongr
  have hxVImpl : ((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base (((D.toEmbeddedBlowupSequence A).strictTransformMap i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have hPrincipalizationOfEmbedding_2 : ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap V'.ι := by
    rw [hV']; exact hVeqImpl
  obtain ⟨U, hUdef⟩ : ∃ U : ((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.toEmbeddedBlowupSequence A).blowdown i).base).obj
        (V' ⊓ (D.toEmbeddedBlowupSequence A).ambientCenterSupportCompl i) := ⟨_, rfl⟩
  have hUsubImpl : (U : Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1))) ⊆
      ⇑((D.toEmbeddedBlowupSequence A).blowdown i).base ⁻¹'
        (((D.toEmbeddedBlowupSequence A).ambientCenterSupportCompl i : ((D.toEmbeddedBlowupSequence A).existsLogCard i).Opens) :
          Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard i)) := by
    rw [hUdef]
    intro y hy
    exact hy.2
  have hmemU : ∀ y : ↥U, ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base y) ∉
      (((D.toEmbeddedBlowupSequence A).ambientCenter i).support :
        Set ↥((D.toEmbeddedBlowupSequence A).existsLogCard i)) := by
    intro y
    exact hUsubImpl y.2
  have hxU : ((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η ∈ U := by
    rw [hUdef]
    have h1 : ((D.toEmbeddedBlowupSequence A).blowdown i).base
        (((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η) ∈ V' := by
      rw [← hkeyImpl]; exact hxVImpl
    have h2 : ((D.toEmbeddedBlowupSequence A).blowdown i).base
        (((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η)
        ∈ (D.toEmbeddedBlowupSequence A).ambientCenterSupportCompl i := by
      rw [← hkeyImpl]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
    EmbeddedBlowupSequence.algebraicGeometryIsOpenImmersion (D.toEmbeddedBlowupSequence A) i hi' U hUsubImpl
  have hexc : ((principalizationOfEmbedding k Y pYImpl D A).exceptionalDivisor i).comap U.ι = ⊤ := by
    refine FunctorialResolution.comapEqTop _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(principalizationOfEmbedding k Y pYImpl D A).exceptionalIdeal_eq i] at hmem
    exact absurd (mem_support_of_mem_support_comap
      ((principalizationOfEmbedding k Y pYImpl D A).transitionMapSucc i) _ y hmem) (hUsubImpl hy)
  have hJImpl : ((principalizationOfEmbedding k Y pYImpl D A).ideal (i + 1)).comap U.ι
      = ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap
          (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
    comap_eq_comap_comp_of_mul_eq _ U _ _ _
      ((principalizationOfEmbedding k Y pYImpl D A).ideal_succ i hilt) hexc
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.toEmbeddedBlowupSequence A).blowdown i).base).obj V' := by
    rw [hUdef]
    intro y hy
    exact hy.1
  have hPrincipalizationOfEmbedding : ((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap
        (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap
          (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comapIdentity_15
      ((D.toEmbeddedBlowupSequence A).blowdown i) V' U hle _ _ hPrincipalizationOfEmbedding_2
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C', hIsClosedIdentity⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard i))).comap
        (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i)
      = Scheme.IdealSheafData.vanishingIdeal
          (FunctorialResolution.closedPreimage U.ι
            (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C, hCcl⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)))) := by
    refine FunctorialResolution.comap_vanishingIdeal_of_isOpenImmersion_of_coe_eq
      (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) _ _ ?_
    ext y
    have hcb := comp_base_apply U.ι ((D.toEmbeddedBlowupSequence A).blowdown i) y
    have hiff := EmbeddedBlowupSequence.blowdownIffStrictTransform
      (D.toEmbeddedBlowupSequence A) hN i hi' C η hQuasiSoberSober C' existsCongr (U.ι.base y) (hmemU y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C := hy
      have hy2 : ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base y)
          ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := hiff.mpr hy1
      have hy3Impl : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base y
          ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := by
        rw [hcb]; exact hy2
      exact hy3Impl
    · intro hy
      have hy1 : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base y
          ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := hy
      have hy2 : ((D.toEmbeddedBlowupSequence A).blowdown i).base (U.ι.base y)
          ∈ ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(agreeNear_iff _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact hJImpl.trans (hPrincipalizationOfEmbedding.trans (hLHS.trans
      (FunctorialResolution.comap_vanishingIdeal_of_isOpenImmersion U.ι
        (⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedBlowupSequence A).existsLogCard (i + 1)))).symm))
  · have e1 := FunctorialResolution.orderAt_comap_of_isOpenImmersion U.ι
      ((principalizationOfEmbedding k Y pYImpl D A).ideal (i + 1))
      (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := FunctorialResolution.orderAt_comap_of_isOpenImmersion
      (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i) ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
      (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U)
    have hAevalIdentity_39 : (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base
        (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base (((D.toEmbeddedBlowupSequence A).strictTransformMap i).base η) := by
      rw [comp_base_apply U.ι ((D.toEmbeddedBlowupSequence A).blowdown i)
        (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U)]
      exact hkeyImpl.symm
    calc FunctorialResolution.orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal (i + 1))
          (((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η)
        = FunctorialResolution.orderAt (((principalizationOfEmbedding k Y pYImpl D A).ideal (i + 1)).comap U.ι)
            (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = FunctorialResolution.orderAt (((principalizationOfEmbedding k Y pYImpl D A).ideal i).comap
            (U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i))
            (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U) := by rw [hJImpl]
      _ = FunctorialResolution.orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            ((U.ι ≫ (D.toEmbeddedBlowupSequence A).blowdown i).base
              (⟨((D.toEmbeddedBlowupSequence A).strictTransform_3 (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = FunctorialResolution.orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base
              (((D.toEmbeddedBlowupSequence A).strictTransformMap i).base η)) := by rw [hAevalIdentity_39]
      _ = 1 := hordImpl

private theorem forall_agreesWithComponentsOrderOne {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pYImpl : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
    [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) :
    ∀ i : ℕ, i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof → AgreesWithComponentsOrderOne D A i := by
  intro i
  induction i with
  | zero => intro _; exact agreesWithComponentsOrderOne_zero D A
  | succ i ih => intro hi; exact agreesWithComponentsOrderOne_succ D A i hi (ih (Nat.le_of_succ_le hi))

theorem agreesWithComponentsOrderOne_of_le [AlgebraicGeometry.IsReduced Y] (D : EmbeddingDatum k Y pYImpl)
    (A : PrincipalizationAlgorithm.{u}) (i : ℕ) (hi : i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof) :
    AgreesWithComponentsOrderOne D A i :=
  forall_agreesWithComponentsOrderOne D A i hi

theorem noetherianSpace_strictTransform_3 (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
        TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i) := by
  intro k _ _ Y _ _ pYImpl _ _ D i hi
  exact (D.toEmbeddedBlowupSequence A).topologicalSpaceNoetherianSpace (isNoetherian_schemeAt_toEmbeddedBlowupSequence D A) i hi

theorem iLeToEmbeddedBlowupSequence_2 (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
        Topology.IsClosedEmbedding ⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base := by
  intro k _ _ Y _ _ pYImpl _ _ D i _
  exact (D.toEmbeddedBlowupSequence A).topologyIsClosedEmbedding i

theorem genericPoint_notMem_boundary_support (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i),
      ∀ ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i), IsGenericPoint ξ C →
      ∀ E ∈ (principalizationOfEmbedding k Y pYImpl D A).boundary i,
        ((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ ∉
          (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i)) := by
  intro k _ _ Y _ _ pYImpl _ _ D i hi C hC ξ hξ E hE hx
  exact not_avoidsCenters_of_mem_boundary_support D A i hi E hE _ hx
    (EmbeddedBlowupSequence.avoidsCentersStrictTransform (D.toEmbeddedBlowupSequence A)
      (isNoetherian_schemeAt_toEmbeddedBlowupSequence D A) i hi C hC ξ hξ)

theorem agreeNear_and_orderAt_eq_one_reducedVanishingAssignment (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pYImpl : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pYImpl]
      [AlgebraicGeometry.QuasiCompact pYImpl] (D : EmbeddingDatum k Y pYImpl) (i : ℕ),
      i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i),
      ∀ ξ : ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C),
        AgreeNear ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            (reducedVanishingAssignment ((D.toEmbeddedBlowupSequence A).existsLogCard i)
              ⟨⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C, hC⟩)
            (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) ∧
          orderAt ((principalizationOfEmbedding k Y pYImpl D A).ideal i)
            (((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base ξ) = 1 := by
  intro k _ _ Y _ _ pYImpl _ _ D i hi C hC ξ hξ hCcl
  exact agreesWithComponentsOrderOne_of_le D A i hi C hC ξ hξ hCcl

theorem chartIsolationHypotheses_reducedVanishingAssignment (A : PrincipalizationAlgorithm.{u}) :
    ChartIsolationHypotheses reducedVanishingAssignment A :=
  { topologicalSpaceNoetherianSpace := noetherianSpace_strictTransform_3 A
    topologyIsClosedEmbedding := iLeToEmbeddedBlowupSequence_2 A
    generic_not_mem_member := genericPoint_notMem_boundary_support A
    agreeNear_orderAt_eq_one := agreeNear_and_orderAt_eq_one_reducedVanishingAssignment A }

theorem not_image_irreducibleComponent_subset_boundary_support [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y pYImpl) (A : PrincipalizationAlgorithm.{u}) (i : ℕ) (hi : i ≤ (D.toEmbeddedBlowupSequence A).lengthInProof)
    (C : Set ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i))
    (hC : C ∈ irreducibleComponents ↥((D.toEmbeddedBlowupSequence A).strictTransform_2 i))
    (E : ((principalizationOfEmbedding k Y pYImpl D A).schemeAt i).IdealSheafData)
    (hE : E ∈ (principalizationOfEmbedding k Y pYImpl D A).boundary i) :
    ¬ (⇑((D.toEmbeddedBlowupSequence A).strictTransform_3 i).base '' C ⊆
        (E.support : Set ↥((principalizationOfEmbedding k Y pYImpl D A).schemeAt i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact genericPoint_notMem_boundary_support A k Y pYImpl D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end OpenImmersionRestriction

end FunctorialResolution

end
