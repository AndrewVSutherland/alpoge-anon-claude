import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.CircleAverageNonnegOfNonnegFderivTheory

open Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma normEqOne_25 (z : ℂ) : fderivInProof (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold fderivInProof
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem integrableOnGtLog_3 (closedBallInProof_4 : ClosedBallContDiffAtCondition) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := closedBallInProof_4.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [normEqOne_25, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma subEqDistBound (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (y V : Space N) :
    C.natDegreeIdentity δ φ y V - C.natDegreeIdentity 0 φ y V = δ * (distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V + measurableEqCons y V) := by
  unfold ConeSpaceToConeEqnData.natDegreeIdentity
  ring

private lemma spaceGtDistBound : Continuous fun p : (Fin N → Fin N → ℂ) × Space N => distBound_4 (Matrix.of p.1) p.2 := by
  simp only [distBound_4, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma continuousOnGtDeriv (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    ContinuousOn (fun z => C.natDegreeIdentity δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, hHc, polynomialEval_20⟩ := (formHeightImpl N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := hHc.comp hX.continuousOn hXC
  refine (spaceGtDistBound.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((polynomialEval_20 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrableOnGtLog_6 (formHeightImpl : SpaceContinuousOnCondition) (closedBallInProof_4 : ClosedBallContDiffAtCondition) (C : ConeSpaceToConeEqnData N n) (δ : ℝ)
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.natDegreeIdentity δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuousOnGtDeriv formHeightImpl C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (integrableOnGtLog_3 closedBallInProof_4).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem ballLogBound (formHeightImpl : SpaceContinuousOnCondition) (fderivInProof_19 : DepLamAllDepData) (closedBallInProof_4 : ClosedBallContDiffAtCondition) (C : ConeSpaceToConeEqnData N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {X : ℂ → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    C.ballLog 0 φ X ≤ C.ballLog δ φ X := by
  unfold ConeSpaceToConeEqnData.ballLog
  refine setIntegral_mono_on (integrableOnGtLog_6 formHeightImpl closedBallInProof_4 C 0 hφ hX hXC)
    (integrableOnGtLog_6 formHeightImpl closedBallInProof_4 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have differentiableOnEqExp : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ distBound_4 (Matrix.of (C.algebraicIndependentIdentity (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.fieldIdentityInl.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ measurableEqCons (X z) (deriv X z) := (((fderivInProof_19 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := subEqDistBound C δ φ (X z) (deriv X z)
  have h2 : C.natDegreeIdentity 0 φ (X z) (deriv X z) ≤ C.natDegreeIdentity δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem spaceLeBallLog (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ)
    {X : ℂ → Space N} {b : ℂ → Fin n → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ cardEqT (Fin.cons (X z) (b z) : Fin (n + 1) → Space N)) :
    -Real.log (cardEqT (Fin.cons (X 0) (b 0) : Fin (n + 1) → Space N)) + (n + 1) * Real.log (detIdentity (X 0)) ≤
      φ (X 0) + C.ballLog 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → Space N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (formHeightImpl N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ logDetIdentity 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → Space N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < cardEqT (Fin.cons (X z) (b z) : Fin (n + 1) → Space N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (cardEqT (Fin.cons (X z) (b z) : Fin (n + 1) → Space N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [logDetIdentity, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [logDetIdentity, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end Arithmetic.Hyperbolic.CircleAverageNonnegOfNonnegFderivTheory
