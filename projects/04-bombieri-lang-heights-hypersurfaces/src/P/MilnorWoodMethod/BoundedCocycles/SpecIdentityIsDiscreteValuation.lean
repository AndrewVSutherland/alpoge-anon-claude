import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

private theorem arithmeticInProof_244 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    {O O' : Set (Space n)} {σ : Space n → X} (h : U.IsOpenDifferentiableOnCondition O σ) (hO' : IsOpen O') (hsub : O' ⊆ O) :
    U.IsOpenDifferentiableOnCondition O' σ :=
  ⟨hO', h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem specIdentityIsDiscreteValuation : FilterConditionCondition_3 := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, hIdentInProof, hz₀⟩ := hz
  obtain ⟨S1, -, -, mvPolynomialInProof_18, -⟩ := hL.fderivIdentity_2 n X U hU.1
  obtain ⟨hcoordEach, NumberFieldLamCondition, hscalarImpl, FrameCondition_2⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (Space n)) (σ : Space n → Z) (g : G), IsPreconnected B → (U.pull π).IsOpenDifferentiableOnCondition B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ logHeightLeFinrank ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((NumberFieldLamCondition B σ hσ).2.1 g)
    have han := ((hL.locInProof_2.subalgebraBall n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ logHeightLeFinrank hζ
  have transfer : ∀ (B B' : Set (Space n)) (σ σ' : Space n → Z) (ξ : Space n), IsPreconnected B →
      (U.pull π).IsOpenDifferentiableOnCondition B σ → (U.pull π).IsOpenDifferentiableOnCondition B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ hAevalIffEval heq hzeroImpl g
    obtain ⟨h, hh⟩ := FrameCondition_2 B σ B' σ' ξ hσ hσ' hξ hAevalIffEval heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds hAevalIffEval] with ζ hζ filterUpwardsMemNhds_4
    have h0 := hzeroImpl (g * h⁻¹) ζ filterUpwardsMemNhds_4
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have chartImpl : ∀ x ∈ U.Ω, ∃ (B : Set (Space n)) (σ : Space n → Z), Convex ℝ B ∧ (U.pull π).IsOpenDifferentiableOnCondition B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, hSubgroupIdentity⟩ := hscalarImpl z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, arithmeticInProof_244 hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [hSubgroupIdentity]⟩
  have isOpenMemTarget : ∀ (B : Set (Space n)) (σ : Space n → Z) (x : X), x ∈ U.Ω → (U.pull π).IsOpenDifferentiableOnCondition B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB hOneLeAlgebraMap
    have h1 := mvPolynomialInProof_18 B (π ∘ σ) (NumberFieldLamCondition B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, hOneLeAlgebraMap] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let IsDisjointFromCenters : X → Prop := fun x => ∃ (B : Set (Space n)) (σ : Space n → Z), Convex ℝ B ∧
    (U.pull π).IsOpenDifferentiableOnCondition B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have hSpaceConvex : ∀ (x : X) (B : Set (Space n)) (σ : Space n → Z), Convex ℝ B → (U.pull π).IsOpenDifferentiableOnCondition B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (IsDisjointFromCenters x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB hOneLeAlgebraMap
    constructor
    · rintro ⟨B', σ', -, hσ', hB', hBHzero, hzeroImpl⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (hBHzero.trans hOneLeAlgebraMap.symm) hzeroImpl
    · exact fun h => ⟨B, σ, hBc, hσ, hB, hOneLeAlgebraMap, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (IsDisjointFromCenters x' ↔ IsDisjointFromCenters x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, hOneLeAlgebraMap⟩ := chartImpl x hx
    filter_upwards [isOpenMemTarget B σ x hx hσ hB hOneLeAlgebraMap] with x' hx'
    rw [hSpaceConvex x' B σ hBc hσ hx'.1 hx'.2, hSpaceConvex x B σ hBc hσ hB hOneLeAlgebraMap]
  have alive : ∀ x ∈ U.Ω, ¬IsDisjointFromCenters x := by
    have hcont : ContinuousOn (fun x => decide (IsDisjointFromCenters x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have hIsDisjointFromCentersEqBy : ¬IsDisjointFromCenters (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, hOneLeAlgebraMap, hzeroImpl⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 hOneLeAlgebraMap.symm).exists
      have h0 := hzeroImpl g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx hIdentInProof
    simp [hd, hIsDisjointFromCentersEqBy] at h
  obtain ⟨mvPolynomialInProof_1018, stepCondition_30⟩ : ∃ mvPolynomialInProof_1018 : Space n, MvPolynomial.eval mvPolynomialInProof_1018 U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, isOpenInProof_33, hBc, hSpaceIsOpen, hZeroEqBot⟩ : ∃ B : Set (Space n), IsOpen B ∧ Convex ℝ B ∧ mvPolynomialInProof_1018 ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) mvPolynomialInProof_1018 stepCondition_30
    exact ⟨Metric.ball mvPolynomialInProof_1018 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := hcoordEach B isOpenInProof_33 hBc hZeroEqBot
  have hchoice : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 mvPolynomialInProof_1018 hSpaceIsOpen
    have hp : U.p (π (τ i mvPolynomialInProof_1018)) = mvPolynomialInProof_1018 := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact hSpaceIsOpen, by rw [hp], h⟩
  choose g hg using hchoice
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((NumberFieldLamCondition B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (Space n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV hVBImpl ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, hNeInProof⟩ := hg i
    exact hNeInProof (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (hVBImpl hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.asIdealEqP)) (V : Set (Space n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV hVBImpl hVneImpl
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono hVBImpl).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, hStepInProof_3, latticeInProof_19⟩ := step a V hV hVBImpl hVneImpl
      obtain ⟨ξ, ⟨hVMembership_3, hCoreIdentity_2⟩, hIntermediateFieldIdentity_5⟩ := ih _ hV' (inter_subset_left.trans hVBImpl) ⟨ξ₁, hStepInProof_3, latticeInProof_19⟩
      refine ⟨ξ, hVMembership_3, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hCoreIdentity_2
      · exact hIntermediateFieldIdentity_5 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨identInProof, hξ⟩
    have hB := isOpenInProof_33.mem_nhds identInProof
    have logHeightLeFinrank : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 logHeightLeFinrank] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B isOpenInProof_33 subset_rfl ⟨mvPolynomialInProof_1018, hSpaceIsOpen⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨identInProof, hξ⟩
    refine ⟨hZeroEqBot ξ identInProof, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ identInProof).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end Arithmetic.MilnorWood.Order
