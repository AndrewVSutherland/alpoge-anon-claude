import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order

private lemma unfoldFderivEq_2 {f g : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) : relativeInequalityAtDet f t = relativeInequalityAtDet g t := by
  unfold relativeInequalityAtDet
  rw [h.fderiv.fderiv_eq]

private lemma unfoldFderivEqEq_3 {f g : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) : fderivInProof_7 f t = fderivInProof_7 g t := by
  unfold fderivInProof_7
  rw [h.fderiv_eq]

private lemma sumIdentity_540 {ι : Type} (s : Finset ι) (f : ι → ℂ → ℝ) {t : ℂ}
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t) : relativeInequalityAtDet (fun y => ∑ i ∈ s, f i y) t = ∑ i ∈ s, relativeInequalityAtDet (f i) t := by
  have hdiff : ∀ᶠ y in 𝓝 t, ∀ i ∈ s, DifferentiableAt ℝ (f i) y :=
    (eventually_all_finset s).2 fun i hi =>
      ((h i hi).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have logHeightLeFinrank : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 t] fun y => ∑ i ∈ s, fderiv ℝ (f i) y :=
    hdiff.mono fun y hy => by
      show fderiv ℝ (fun y => ∑ i ∈ s, f i y) y = ∑ i ∈ s, fderiv ℝ (f i) y
      rw [← Finset.sum_fn]
      exact fderiv_sum hy
  unfold relativeInequalityAtDet
  rw [logHeightLeFinrank.fderiv_eq, ← Finset.sum_fn, fderiv_sum fun i hi =>
    ((h i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)]
  simp [Finset.sum_add_distrib]

private lemma sumIdentity_854 {ι : Type} (s : Finset ι) (a : ι → ℂ → ℂ →L[ℝ] ℝ) {t : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (a i) t) : fderivInProof_7 (fun y => ∑ i ∈ s, a i y) t = ∑ i ∈ s, fderivInProof_7 (a i) t := by
  unfold fderivInProof_7
  rw [← Finset.sum_fn, fderiv_sum h]
  simp [Finset.sum_sub_distrib]

private lemma continuousOnInProof_2 {f : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O) :
    ContinuousOn (relativeInequalityAtDet f) O := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) O := h1.continuousOn_fderiv_of_isOpen hO le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma sumIdentity_604 {X Z M : Type} [AddCommMonoid M] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} {k : ℕ}
    (F : X → M) (τ : Fin k → ℂ → Z) {t : ℂ} (h : BijOn (fun i => π (τ i t)) univ (C.detLogIff (mvPolynomialEqAeval t))) :
    ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), F x = ∑ i, F (π (τ i t)) := by
  rw [← finsum_mem_eq_of_bijOn _ h (f := fun i => F (π (τ i t))) fun _ _ => rfl, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

section
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma continuousOnInProof_14 {E : Type} [TopologicalSpace E] (hL : TopologicalSpaceMulActionCondition_2) {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X}
    (hC : C.MvPolynomialEvalCondition) (hπ : MatrixSquareAlternatingBlockData G π C.Ω) (F : X → E)
    (hF : ∀ O τ, DerivationMatrixPosValuationData (C.pull π) O τ → ContinuousOn (fun t => F (π (τ t))) O) : ContinuousOn F C.Ω := by
  obtain ⟨-, -, -, hDerivInProof_12, hframesInProof⟩ := hL X Z G C π hC hπ
  have hp : ContinuousOn (fun x => C.p x 0) C.Ω := by
    refine (continuous_apply 0).comp_continuousOn ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    exact fun x => hC.2.2.1.continuousAt (hC.2.1 x x.2)
  intro x hx
  obtain ⟨z, rfl⟩ := hπ.surj x hx
  obtain ⟨O, τ, hτ, hO, hz⟩ := hDerivInProof_12 z hx
  have logHeightLeFinrank := ((hframesInProof O τ hτ).2.1 _ hO).2
  rw [hz] at logHeightLeFinrank
  have hc : ContinuousAt (fun t => F (π (τ t))) (C.p (π z) 0) := (hF O τ hτ).continuousAt (hτ.1.mem_nhds hO)
  refine (ContinuousAt.comp_continuousWithinAt (f := fun x => C.p x 0) hc (hp _ hx)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [logHeightLeFinrank] with y hy
    simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, hz]

end

theorem hconnSurj : ModelConditionCondition_16 := by
  intro _ hL X Z G T _ _ _ _ _ C π c w μ a u hC hπ hconn
  obtain ⟨-, hfin, hFderivIdentity_24, hDerivInProof_12, -⟩ := hL X Z G C π hC hπ
  have hμ : ∀ x ∈ C.Ω, 0 ≤ μ x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, hz⟩ := hDerivInProof_12 z hx
    have h := ((hconn.leaf O τ hτ).2.2.2 _ hO).2.1
    rw [hz] at h
    have : 0 ≤ 2 * Real.pi * |fderivInProof_7 (fun t => a (π (τ t))) (C.p (π z) 0)| := by positivity
    linarith
  have hloc : ∀ t₀ ∉ aevalIdentity_13 C, ∃ O ∈ 𝓝 t₀, ∃ τ : Fin C.asIdealEqP → ℂ → Z, (∀ i, DerivationMatrixPosValuationData (C.pull π) O (τ i)) ∧
      ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.detLogIff (mvPolynomialEqAeval t)) := by
    intro t₀ ht₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t₀ ht₀
    obtain ⟨τ, hτ, hbij⟩ := hFderivIdentity_24 _ Metric.isOpen_ball (convex_ball t₀ r) hball
    exact ⟨_, Metric.ball_mem_nhds t₀ hr, τ, hτ, hbij⟩
  refine ⟨continuousOnInProof_14 hL hC hπ a fun O τ hτ => (hconn.leaf O τ hτ).2.1.continuousOn,
    continuousOnInProof_14 hL hC hπ μ fun O τ hτ => (continuousOnInProof_2 hτ.1 (hconn.leaf O τ hτ).1).congr
      fun t ht => ((hconn.leaf O τ hτ).2.2.2 t ht).1, hμ, ?_, ?_, ?_⟩
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    refine (ContDiffAt.congr_of_eventuallyEq (f := fun t => ∑ i, w (π (τ i t)))
      (ContDiffAt.sum fun i _ => (hconn.leaf O (τ i) (hτ i)).1.contDiffAt hO) ?_).contDiffWithinAt
    filter_upwards [hO] with t ht using sumIdentity_604 w τ (hbij t ht)
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    refine (ContDiffAt.congr_of_eventuallyEq (f := fun t => ∑ i, a (π (τ i t)))
      (ContDiffAt.sum fun i _ => (hconn.leaf O (τ i) (hτ i)).2.1.contDiffAt hO) ?_).contDiffWithinAt
    filter_upwards [hO] with t ht using sumIdentity_604 a τ (hbij t ht)
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    have hMemOfMemNhdsIdentity : t₀ ∈ O := mem_of_mem_nhds hO
    have hw : (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), w x) =ᶠ[𝓝 t₀] fun t => ∑ i, w (π (τ i t)) := by
      filter_upwards [hO] with t ht using sumIdentity_604 w τ (hbij t ht)
    have ha : (fun t => ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), a x) =ᶠ[𝓝 t₀] fun t => ∑ i, a (π (τ i t)) := by
      filter_upwards [hO] with t ht using sumIdentity_604 a τ (hbij t ht)
    rw [sumIdentity_604 μ τ (hbij t₀ hMemOfMemNhdsIdentity)]
    constructor
    · rw [unfoldFderivEq_2 hw, sumIdentity_540 _ _ fun i _ => (hconn.leaf O (τ i) (hτ i)).1.contDiffAt hO]
      exact Finset.sum_congr rfl fun i _ => ((hconn.leaf O (τ i) (hτ i)).2.2.2 t₀ hMemOfMemNhdsIdentity).1.symm
    · rw [unfoldFderivEqEq_3 ha, sumIdentity_854 _ _ fun i _ =>
        ((hconn.leaf O (τ i) (hτ i)).2.1.contDiffAt hO).differentiableAt (by norm_num)]
      calc 2 * Real.pi * |∑ i, fderivInProof_7 (fun t => a (π (τ i t))) t₀|
          ≤ 2 * Real.pi * ∑ i, |fderivInProof_7 (fun t => a (π (τ i t))) t₀| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ i, 2 * Real.pi * |fderivInProof_7 (fun t => a (π (τ i t))) t₀| := Finset.mul_sum _ _ _
        _ ≤ ∑ i, μ (π (τ i t₀)) :=
            Finset.sum_le_sum fun i _ => ((hconn.leaf O (τ i) (hτ i)).2.2.2 t₀ hMemOfMemNhdsIdentity).2.1

end Arithmetic.MilnorWood.Order
