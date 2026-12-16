import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma matrixIdentity_1278 {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma analyticAtGt_40 (hValuationSubringGtPowerSeries : IdealCondition) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → submoduleInProof_9 g') {v : E} (hu : AnalyticAt ℂ u v) (hvImpl : u v ∈ submoduleInProof_11 g')
    (i j : nonUnitalSubalgebra g') : AnalyticAt ℝ (fun y => castAddNatAdd (u y) i j) v :=
  ((hValuationSubringGtPowerSeries g').2.1 i j (u v) hvImpl).comp hu.restrictScalars

theorem hpSubmodule : IdealConditionMvPolynomialCondition := by
  intro hValuationSubringGtPowerSeries coreInProof_9 g d e _ _ h S Γ hcov hpc g' X L ⟨finsuppStrictBound, σ, hσ, logHeightLeFinrank⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, hFLNePolynomial⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hLatticeEqBy_3 : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [hFLNePolynomial, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : submoduleInProof_9 g' → ℝ, G = fun v => f (castAddNatAdd v) := ⟨_, rfl⟩
  have logSc : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * castAddNatAdd v i j := fun v => by
    rw [hG]; exact matrixIdentity_1278 f _
  have hloc : ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ finsuppStrictBound).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (logHeightLeFinrank.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball finsuppStrictBound r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, algebraMapInProof_169⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst algebraMapInProof_169
      have hAevalEqPow : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.analyticAtGtPolynomial _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((analyticAtGt_40 hValuationSubringGtPowerSeries _ hAevalEqPow (X.analyticAtGtPolynomial _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => castAddNatAdd (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := hLatticeEqBy_3 _ (hL z)
        rw [matrixIdentity_1278] at hz
        simpa [matrixInProof_35] using hz
      rw [h0] at hs
      have hfunImpl : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * castAddNatAdd (X.pr (σ y).1) i j := funext fun y => logSc _
      rw [hfunImpl]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball finsuppStrictBound r, G (X.pr (σ w).1) = G (X.pr (σ finsuppStrictBound).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball finsuppStrictBound r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds finsuppStrictBound hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have hAnalyticAtEqAnalyticOnNhd : ∀ q ∈ S, AnalyticAt ℝ (fun q : inrIdentitySubmodule g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have hfunImpl : (fun q : inrIdentitySubmodule g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * castAddNatAdd (X.pr q.2.1) i j := funext fun q => logSc _
    have hpq : AnalyticAt ℂ (fun q : inrIdentitySubmodule g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : inrIdentitySubmodule g d e => q.2.1) (g := X.pr) (X.analyticAtGtPolynomial q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [hfunImpl]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (analyticAtGt_40 hValuationSubringGtPowerSeries _ hpq (X.analyticAtGtPolynomial q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ finsuppStrictBound).1) := by
    intro q hq
    have hF := coreInProof_9 g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ finsuppStrictBound).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((hAnalyticAtEqAnalyticOnNhd q hq).sub analyticAt_const))
      ⟨finsuppStrictBound, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end SiegelModularVarieties.SequenceOfBlowupsCondition
