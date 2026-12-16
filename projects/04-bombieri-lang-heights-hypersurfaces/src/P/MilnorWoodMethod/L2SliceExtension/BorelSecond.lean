import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace borelSecond_2

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open Hyperbolic (Space)

variable {Y : Type} [MeasurableSpace Y] {n : ℕ} [TopologicalSpace Y]

theorem measurableEmbeddingDomRestrict (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hg : C.RestrictIsOpenBaseSecData) {O : Set (Space n)}
    {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) : MeasurableEmbedding (O.domRestrict σ) := by
  have := hG.borel
  have hc : Continuous (O.domRestrict σ) := continuousOn_iff_continuous_domRestrict.1 hs.2.2.1
  have hind : IsInducing (O.domRestrict σ) := by
    refine IsInducing.of_comp hc hG.cont ?_
    have : C.p ∘ O.domRestrict σ = Subtype.val := by
      funext ξ; exact hs.2.2.2 ξ ξ.2
    rw [this]; exact IsInducing.subtypeVal
  have hinj : Function.Injective (O.domRestrict σ) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg C.p hab
    simpa [hs.2.2.2 a a.2, hs.2.2.2 b b.2] using this
  have hrange : IsOpen (range (O.domRestrict σ)) := by
    rw [range_domRestrict]; exact (hg.fderivIdentity_2 O σ hs).1
  exact (IsOpenEmbedding.mk ⟨hind, hinj⟩ hrange).measurableEmbedding

theorem indicatorIdentity_12 (C : MvPolynomialSubmoduleSubgroupData Y n) {O : Set (Space n)} {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ)
    (A : Set Y) (ξ : Space n) :
    ∑' x : C.p ⁻¹' {ξ}, (A ∩ σ '' O).indicator (1 : Y → ℝ≥0∞) x =
      {η | η ∈ O ∧ σ η ∈ A}.indicator 1 ξ := by
  classical
  by_cases h : ξ ∈ O ∧ σ ξ ∈ A
  · rw [indicator_of_mem (show ξ ∈ {η | η ∈ O ∧ σ η ∈ A} from h)]
    have hp : σ ξ ∈ C.p ⁻¹' {ξ} := by simp [hs.2.2.2 ξ h.1]
    rw [tsum_eq_single (⟨σ ξ, hp⟩ : C.p ⁻¹' {ξ})]
    · exact indicator_of_mem (show σ ξ ∈ A ∩ σ '' O from ⟨h.2, mem_image_of_mem σ h.1⟩) _
    · rintro ⟨x, hx⟩ hNeInProof
      apply indicator_of_notMem
      rintro ⟨-, η, hη, rfl⟩
      apply hNeInProof
      have : η = ξ := by
        have := hs.2.2.2 η hη
        simp only [mem_preimage, mem_singleton_iff] at hx
        rw [← this, hx]
      subst this; rfl
  · rw [indicator_of_notMem (show ξ ∉ {η | η ∈ O ∧ σ η ∈ A} from h)]
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    rintro ⟨hxA, η, hη, rfl⟩
    apply h
    have h1 : η = ξ := by
      have h2 : C.p (σ η) = ξ := hx
      rwa [hs.2.2.2 η hη] at h2
    subst h1
    exact ⟨hη, hxA⟩

theorem restrictEqMeasure (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hg : C.RestrictIsOpenBaseSecData) {O : Set (Space n)}
    {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) :
    C.μ.restrict (σ '' O) = Measure.map (O.domRestrict σ) (Measure.comap Subtype.val volume) := by
  have := hG.borel
  have he := measurableEmbeddingDomRestrict C hG hg hs
  have hO : MeasurableSet O := hs.1.measurableSet
  have hvalImpl : MeasurableEmbedding (Subtype.val : O → Space n) := MeasurableEmbedding.subtype_coe hO
  have himgImpl : MeasurableSet (σ '' O) := (hg.fderivIdentity_2 O σ hs).1.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, he.map_apply, hvalImpl.comap_apply]
  have hS : Subtype.val '' (O.domRestrict σ ⁻¹' A) = {η | η ∈ O ∧ σ η ∈ A} := by
    ext η; constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ.2, hξ⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨η, h1⟩, h2, rfl⟩
  have hValuationIdentity_2 : MeasurableSet {η | η ∈ O ∧ σ η ∈ A} := by
    rw [← hS]; exact hvalImpl.measurableSet_image.2 (he.measurable hA)
  rw [hS, ← lintegral_indicator_one (hA.inter himgImpl), hG.mass _ (measurable_one.indicator
    (hA.inter himgImpl))]
  simp_rw [indicatorIdentity_12 C hs A]
  rw [lintegral_indicator_one hValuationIdentity_2, Measure.restrict_apply hValuationIdentity_2]
  congr 1
  exact inter_eq_left.2 (fun η hη => hs.2.1 hη.1)

theorem integralIdentity_13 (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hg : C.RestrictIsOpenBaseSecData) : ∀ O σ, C.IsOpenDifferentiableOnCondition O σ →
    (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔ ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧
      ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ) := by
  intro O σ hs
  have hO : MeasurableSet O := hs.1.measurableSet
  refine ⟨fun P => ?_, fun g => ?_⟩
  · rw [restrictEqMeasure C hG hg hs, (measurableEmbeddingDomRestrict C hG hg hs).ae_map_iff, ae_restrict_iff_subtype hO]
    rfl
  · rw [restrictEqMeasure C hG hg hs, (measurableEmbeddingDomRestrict C hG hg hs).lintegral_map, ← lintegral_subtype_comap hO]
    rfl

theorem borelSecond (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hg : C.RestrictIsOpenBaseSecData) : C.FiniteIsCompactBaseSecData := by
  have := hG.borel
  have := hG.second
  have := hG.t2
  have hdom : MeasurableSet C.mvPolynomialEqAdjoin := (hG.isOpen.preimage hG.cont).measurableSet
  have hpmImpl : Measurable C.p := hG.cont.measurable
  have hae : ∀ᵐ x ∂C.μ, x ∈ C.mvPolynomialEqAdjoin := by
    rw [ae_iff]
    have hm : MeasurableSet {x | ¬ x ∈ C.mvPolynomialEqAdjoin} := hdom.compl
    rw [← lintegral_indicator_one hm, hG.mass _ (measurable_one.indicator hm),
      setLIntegral_congr_fun hG.isOpen.measurableSet (g := fun _ => 0) ?_, lintegral_zero]
    intro ξ hξ
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    simp only [mem_setOf_eq, not_not]
    show C.p x ∈ C.base
    rw [show C.p x = ξ from hx]; exact hξ
  have hsplit : ∀ O d (σ : Fin d → Space n → Y), IsOpen O → C.LowOrbitRangeActionData O σ →
      C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O) := by
    intro O d σ hO hspImpl
    have hU : C.p ⁻¹' O = ⋃ i, σ i '' O := by
      ext x; constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := (hspImpl.2 (C.p x) hx).2.2 (show x ∈ C.p ⁻¹' {C.p x} from rfl)
        exact mem_iUnion.2 ⟨i, C.p x, hx, hi⟩
      · intro hx
        obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hx
        show C.p (σ i η) ∈ O
        rw [(hspImpl.1 i).2.2.2 η hη]; exact hη
    rw [hU, Measure.restrict_iUnion, Measure.sum_fintype]
    · intro i j hij
      show Disjoint (σ i '' O) (σ j '' O)
      refine disjoint_left.2 ?_
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : b = a := by
        have h2 := congrArg C.p hba
        rwa [(hspImpl.1 j).2.2.2 b hb, (hspImpl.1 i).2.2.2 a ha] at h2
      subst hab
      exact hij ((hspImpl.2 _ ha).2.1 (mem_univ i) (mem_univ j) hba.symm)
    · intro i; exact (hg.fderivIdentity_2 O (σ i) (hspImpl.1 i)).1.measurableSet
  have hfin : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤ := by
    intro K hK aevalPderiv_5
    rw [← Measure.map_apply hpmImpl hK.isClosed.measurableSet]
    refine hK.measure_lt_top_of_nhdsWithin fun ξ hξ => ?_
    obtain ⟨r, hr, depGt_2⟩ := Metric.isOpen_iff.1 hG.isOpen ξ (aevalPderiv_5 hξ)
    refine ⟨ball ξ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hr), ?_⟩
    rw [Measure.map_apply hpmImpl measurableSet_ball]
    obtain ⟨d, σ, hspImpl⟩ := hG.split (ball ξ r) isOpen_ball (convex_ball ξ r) depGt_2
    rw [← Measure.restrict_apply_univ, hsplit _ d σ isOpen_ball hspImpl, Measure.coe_finset_sum,
      Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    have h1 := (integralIdentity_13 C hG hg _ _ (hspImpl.1 i)).2 (fun _ => 1)
    simp only [setLIntegral_one] at h1
    rw [Measure.restrict_apply_univ, h1]
    exact measure_ball_lt_top
  have hSLeUniv : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.mvPolynomialEqAdjoin →
      ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
    intro g hgcImpl
    classical
    have hm : Measurable (C.mvPolynomialEqAdjoin.indicator g) := by
      rw [← piecewise_eq_indicator]
      exact hgcImpl.measurable_piecewise continuousOn_const hdom
    rw [lintegral_congr_ae (hae.mono fun x hx => (indicator_of_mem hx g).symm), hG.mass _ hm]
    refine setLIntegral_congr_fun hG.isOpen.measurableSet fun ξ hξ => ?_
    refine tsum_congr fun x => indicator_of_mem ?_ g
    show C.p x ∈ C.base
    rw [show C.p x = ξ from x.2]; exact hξ
  refine ⟨hae, hfin, hSLeUniv, hsplit, integralIdentity_13 C hG hg, ?_, ?_⟩
  · intro E _ _ O σ g hs
    have hO : MeasurableSet O := hs.1.measurableSet
    have he := measurableEmbeddingDomRestrict C hG hg hs
    refine ⟨?_, fun q => ?_⟩
    · rw [restrictEqMeasure C hG hg hs, he.integral_map, ← integral_subtype_comap hO]; rfl
    · rw [restrictEqMeasure C hG hg hs, he.memLp_map_measure_iff, ← map_comap_subtype_coe hO,
        (MeasurableEmbedding.subtype_coe hO).memLp_map_measure_iff]; rfl
  · intro E _ g hgcImpl
    have hsmImpl : AEStronglyMeasurable g C.μ := by
      have h1 := hgcImpl.aestronglyMeasurable (μ := C.μ) hdom
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
    have hbdImpl : ∀ K, IsCompact K → K ⊆ C.base → ∃ M, ∀ x ∈ C.p ⁻¹' K, ‖g x‖ ≤ M := by
      intro K hK aevalPderiv_5
      exact (hg.proper K hK aevalPderiv_5).exists_bound_of_continuousOn (hgcImpl.mono (preimage_mono aevalPderiv_5))
    refine ⟨hsmImpl, fun K q hK => ?_, fun W hW hcWImpl hsizeInProof_2 => ?_⟩
    · obtain ⟨hKc, aevalPderiv_5, h0⟩ := hK
      have hs : MeasurableSet (C.p ⁻¹' K) := hpmImpl hKc.isClosed.measurableSet
      obtain ⟨M, hM⟩ := hbdImpl K hKc aevalPderiv_5
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' K)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin K hKc aevalPderiv_5⟩
      have hr : MemLp g q (C.μ.restrict (C.p ⁻¹' K)) :=
        MemLp.of_bound hsmImpl.restrict M (ae_restrict_of_forall_mem hs hM)
      have heq : g =ᵐ[C.μ] (C.p ⁻¹' K).indicator g := by
        refine hae.mono fun x hx => ?_
        by_cases hxK : x ∈ C.p ⁻¹' K
        · rw [indicator_of_mem hxK]
        · rw [indicator_of_notMem hxK, h0 x hx hxK]
      exact (memLp_congr_ae heq).2 ((memLp_indicator_iff_restrict hs).2 hr)
    · obtain ⟨M, hM⟩ := hbdImpl (closure W) hcWImpl hsizeInProof_2
      have hsub : C.p ⁻¹' W ⊆ C.p ⁻¹' closure W := preimage_mono subset_closure
      have hs : MeasurableSet (C.p ⁻¹' W) := (hW.preimage hG.cont).measurableSet
      refine ⟨⟨M, fun x hx => hM x (hsub hx)⟩, fun q => ?_⟩
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' W)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono hsub).trans_lt (hfin _ hcWImpl hsizeInProof_2)⟩
      show MemLp g q (C.μ.restrict (C.p ⁻¹' W))
      exact MemLp.of_bound hsmImpl.restrict M
        (ae_restrict_of_forall_mem hs fun x hx => hM x (hsub hx))

end borelSecond_2

theorem borelSecond_2 : ArithmeticCondition_533 := by
  intro logMax_19 n Y _ _ C hG
  exact borelSecond_2.borelSecond C hG (logMax_19 n Y C hG)

end Arithmetic.MilnorWood.L2Extension
