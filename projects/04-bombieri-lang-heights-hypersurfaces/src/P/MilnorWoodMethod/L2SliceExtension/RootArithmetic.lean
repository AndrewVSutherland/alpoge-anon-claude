import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace rootArithmetic_2

open Hyperbolic (Space)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : MvPolynomialSubmoduleSubgroupData Y n}

lemma isOpenIff {O : Set (Space n)} {σ : Space n → Y} : C.IsOpenDifferentiableOnCondition O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma continuousAtInProof_7 {O : Set (Space n)} {σ : Space n → Y} (h : C.IsOpenDifferentiableOnCondition O σ) {ξ : Space n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := isOpenIff.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma memNhdsMonoMem {O : Set (Space n)} {σ : Space n → Y} (h : C.IsOpenDifferentiableOnCondition O σ) {ξ : Space n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := isOpenIff.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma baseMem_4 {O : Set (Space n)} {σ : Space n → Y} (h : C.IsOpenDifferentiableOnCondition O σ) {ξ : Space n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.mvPolynomialEqAdjoin := by
  obtain ⟨-, h2, -, h4⟩ := isOpenIff.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma secIdentity_3 (hC : C.ValuationCondition) {y : Y} (hy : y ∈ C.mvPolynomialEqAdjoin) {τ : Space n → Y} {ξ : Space n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma secIdentity_5 (hC : C.ValuationCondition) {O : Set (Space n)} {σ : Space n → Y} (h : C.IsOpenDifferentiableOnCondition O σ)
    {ξ : Space n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  secIdentity_3 hC (baseMem_4 h hξ) (continuousAtInProof_7 h hξ) rfl ((memNhdsMonoMem h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma t2SeparationNhdsFilterUpwardsNe [T2Space Y] {τ τ' : Space n → Y} {ξ : Space n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (hNeInProof : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, hvImpl, huv⟩ := t2_separation_nhds hNeInProof
  filter_upwards [hc.eventually hu, hc'.eventually hvImpl] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma secEqX (hC : C.ValuationCondition) {x : Y} (hx : x ∈ C.mvPolynomialEqAdjoin) :
    (∃ O, C.IsOpenDifferentiableOnCondition O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma aevalEqZero_7 (evalEqPow : SchemeBranchSmoothCurveIntegralData) (hC : C.ValuationCondition) : C.RestrictIsOpenBaseSecData := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (secEqX hC hx).2, ?isOpenMemTarget, fun O σ hO => ?fderivIdentity_2, ?unique,
    ?proper, ?smooth, ?pull, ?differentiableAtGtTop, ?lift⟩
  case restrict =>
    intro B hB hBBound_6
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.mvPolynomialEqAdjoin := hBBound_6 hx
      obtain ⟨O, hO, hxO⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := isOpenIff.1 hO
      exact ⟨⟨O ∩ B, isOpenIff.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, hxO, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc hOB
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (hOB.trans hBBound_6)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := isOpenIff.1 (hs i)
      exact isOpenIff.2 ⟨h1, hOB, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have hSLeUniv : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [hSLeUniv]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 hBBound_6]
  case isOpenMemTarget =>
    intro x hx
    obtain ⟨O, hO, hxO⟩ := (secEqX hC hx).1
    filter_upwards [memNhdsMonoMem hO hxO] with ξ hξ
    exact ⟨baseMem_4 hO hξ.1, hξ.2, secIdentity_5 hC hO hξ.1⟩
  case fderivIdentity_2 =>
    refine ⟨?_, fun ξ hξ => secIdentity_5 hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := isOpenIff.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((secIdentity_5 hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (baseMem_4 hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO hO' hpre ⟨mvPolynomialInProof_1018, stepCondition_30, he⟩ ξ₁ latticeInProof_19
    by_contra hValueNeZero_31
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := secIdentity_5 hC hO hξ
      have b := secIdentity_3 hC (baseMem_4 hO hξ) (continuousAtInProof_7 hO' hξ) h.symm
        ((memNhdsMonoMem hO' hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, hPointwiseSubmoduleEqHmaps, algebraMapAlgebraicNumbers_6, hZModEqBy⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (t2SeparationNhdsFilterUpwardsNe (continuousAtInProof_7 hO hξ)
            (continuousAtInProof_7 hO' hξ) h)))
      ⟨mvPolynomialInProof_1018, stepCondition_30, mem_interior_iff_mem_nhds.2 (hopen mvPolynomialInProof_1018 stepCondition_30 he)⟩
      ⟨ξ₁, latticeInProof_19, mem_interior_iff_mem_nhds.2 (t2SeparationNhdsFilterUpwardsNe (continuousAtInProof_7 hO latticeInProof_19) (continuousAtInProof_7 hO' latticeInProof_19) hValueNeZero_31)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset algebraMapAlgebraicNumbers_6
    have hvImpl : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset hZModEqBy
    exact hvImpl hu
  case proper =>
    intro K hK aevalPderiv_5
    have hclImpl : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (aevalPderiv_5 hξ)
    choose! ε hε0 hExpEqBy_3 using hε
    have hspImpl : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → Space n → Y), ξ ∈ K → C.LowOrbitRangeActionData (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (hExpEqBy_3 ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using hspImpl
    obtain ⟨t, htKImpl, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : Space n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) hclImpl ?_
    · have hKMembership_5 := htKImpl ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := isOpenIff.1 ((hσ ξ hKMembership_5).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ hKMembership_5)))
    · intro z hz
      obtain ⟨ξ, hMemBallSelfIdentity, hXIdentity_8⟩ := mem_iUnion₂.1 (hcov hz)
      have hKMembership_5 := htKImpl ξ hMemBallSelfIdentity
      have hzO : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 hXIdentity_8) (half_lt_self (hε0 ξ hKMembership_5)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ hKMembership_5).2 (C.p z) hzO).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, hMemBallSelfIdentity, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 hXIdentity_8))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (baseMem_4 hO hξ)
      rw [(isOpenIff.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((secIdentity_5 hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, hxO⟩ := (secEqX hC hx).1
    filter_upwards [memNhdsMonoMem hO hxO] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case differentiableAtGtTop =>
    intro f hf
    have hat : ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (baseMem_4 hO hξ)
      rw [(isOpenIff.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((secIdentity_5 hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.mvPolynomialEqAdjoin, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, hxO⟩ := (secEqX hC hx).1
      exact ((evalEqPow.differentiableAtGtTop n O (isOpenIff.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) hxO
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs htsImpl
    obtain ⟨hOo, hOb, -, h4⟩ := isOpenIff.1 hO
    have hinImpl : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [secIdentity_5 hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.mvPolynomialEqAdjoin, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx hxO
      obtain ⟨⟨O', hO', hMemToLeft⟩, hself⟩ := secEqX hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := htsImpl ht
        have hNeInProof : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [hself]
          exact fun h => hxO ⟨_, hξ, h.symm⟩
        filter_upwards [t2SeparationNhdsFilterUpwardsNe (continuousAtInProof_7 hO' hMemToLeft) (continuousAtInProof_7 hO hξ) hNeInProof, memNhdsMonoMem hO' hMemToLeft]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', existsCongr, he⟩
        have : η' = η := by rw [← h4 η' existsCongr, he, h2.2]
        subst this
        exact h1 he.symm
      · have logHeightLeFinrank : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [logHeightLeFinrank, memNhdsMonoMem hO' hMemToLeft] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, htsImpl.trans hOb, fun x hx ht => ?_⟩,
      fun x hx => ⟨hinImpl x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (hinImpl x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end rootArithmetic_2

theorem rootArithmetic_2 : ArithmeticCondition_126 := by
  intro evalEqPow n Y _ _ C hC
  exact _root_.Arithmetic.MilnorWood.L2Extension.rootArithmetic_2.aevalEqZero_7 evalEqPow hC

end Arithmetic.MilnorWood.L2Extension
