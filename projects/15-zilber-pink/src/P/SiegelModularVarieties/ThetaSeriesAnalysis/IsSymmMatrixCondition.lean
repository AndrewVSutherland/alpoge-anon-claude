import P.SiegelModularVarieties.ThetaSeriesAnalysis.DetLog
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Subring

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open SiegelModularVarieties Finset Matrix Complex Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
open scoped ContDiff
variable {g : ℕ}

def IsSymmMatrixCondition_2 (τ : Pt g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : submoduleInProof_9 g → submoduleInProof_9 g} {T : (EncArrTopEncData g → ℝ) → submoduleInProof_9 g}

theorem analyticAtLeNonnegative (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (nonnegativeInProof g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v hvImpl).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v hvImpl).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v hvImpl).1.differentiableAt]
      exact ((hs p v hvImpl).2.2 Δ).trans (nonnegativeLeMul hvImpl (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem uEqV_12 (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p) {t : EncArrTopEncData g → ℝ} {u v : submoduleInProof_9 g} (hu : u ∈ mvPowerSeries g)
    (hvImpl : v ∈ mvPowerSeries g) (h1 : u + ψ u = mvPolynomialPolynomial_3 t) (h2 : v + ψ v = mvPolynomialPolynomial_3 t) : u = v := by
  have powBoundInProof_3 := (powLeNonnegative g).2.2.2
  have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith
  have e0 : 0 < 1 / (nonnegativeInProof g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (nonnegativeInProof g : ℝ) ^ 3 = nonnegativeInProof g * (1 / (nonnegativeInProof g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := fderivIdentity (R := mvPowerSeries g) (ψ := ψ) (ρ := 1 / (nonnegativeInProof g : ℝ) ^ 3) (by positivity) fun v hvImpl =>
    ⟨(analyticAtLeNonnegative hs hvImpl).1, (analyticAtLeNonnegative hs hvImpl).2.1.trans (by rw [e1]; nlinarith), (analyticAtLeNonnegative hs hvImpl).2.2⟩
  have k := (hτ (mvPolynomialPolynomial_3 t) fun v hvImpl => (matrixBound_61 hvImpl).1).2.2.2
  exact (k u hu h1).symm.trans (k v hvImpl h2)

theorem symEqP (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p)
    (FlipClosedCondition : ∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t) {p : Pt g} (hp : IsSymmMatrixCondition_2 p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := powLeNonnegative g
  have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ nonnegativeInProof g := by nlinarith
  have e0 : 0 < 1 / (nonnegativeInProof g : ℝ) ^ 4 := by positivity
  have e2 : (nonnegativeInProof g : ℝ) ^ 2 * ((nonnegativeInProof g : ℝ) ^ 2 * (1 / (nonnegativeInProof g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := hp
  have sp : sym (isTranscendenceBasisEqTrdeg p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => symLeMin _ h) fun h =>
    (symIdentity_16 _ i j).trans ((symLeMin _ h).trans (s1.apply i j))
  have u : submonoidInProof_5 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have y0Impl : ∀ i j, matrixInProof_43 (isTranscendenceBasisEqTrdeg p) i j = iioInProof ν d i j := fun i j => by
    rw [matrixInProof_43, sp, ← diagonalIdentity_4, ← a7]; rfl
  have analyticAtInProof := mulIdentity_201 u a4Impl fun i j _ => y0Impl i j
  obtain ⟨t0, b1Impl, b2Impl, b3Impl⟩ := pointSubmoduleIdentity_8 (Y := matrixInProof_43 (isTranscendenceBasisEqTrdeg p)) (η := 0) (fun q => (isTranscendenceBasisEqTrdeg p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a4Impl ackBound_2 ackBound_3 (fun i => by linarith [a4Impl i]) fun i j h => by simp [analyticAtInProof i j h]
  have e := maxIdentity_10 b1Impl b3Impl
  have dfInProof : isTranscendenceBasisEqTrdeg p ∈ mvPowerSeries g := (matrixBound_61 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have smImpl := (analyticAtLeNonnegative hs dfInProof).2.1
  have nb : isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p) ∈ closedBall (mvPolynomialPolynomial_3 t0) (1 / (nonnegativeInProof g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact smImpl
  have dl : ∀ i, 16 * (nonnegativeInProof g * (1 / (nonnegativeInProof g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (ptsLeDetIdentity t0).one i
    simp only [b2Impl, analyticAtInProof i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ inlInr_2
    have k : 0 < (nonnegativeInProof g : ℝ) ^ 2 * (1 / (nonnegativeInProof g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (a4Impl i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (nonnegativeInProof g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right n2Impl e0.le
  obtain ⟨t, c1, -, c3Impl⟩ := pointSubmoduleIdentity_8 (Y := matrixInProof_43 (isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p))) (fun q => ((isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p)) q).re) (fun q => by
      have k1Impl := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans smImpl)
      have k2Impl : 1 / (nonnegativeInProof g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(isTranscendenceBasisEqTrdeg p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 a4Impl ackBound_2 ackBound_3 dl
    fun i j h => (castNonnegMulLeMulOfNonnegRight u dl (by positivity) e0.le (fun i j h => by rw [← y0Impl, ← b3Impl i j h]; exact matrixBound_109 nb i j)
      (η.trans (by linarith [mul_pos inlInr_2 e0])) i j h).trans η
  exact ⟨t, (congrArg sym (uEqV_12 hs (FlipClosedCondition t).1 dfInProof (FlipClosedCondition t).2 (maxIdentity_10 c1 c3Impl).symm)).trans sp⟩

theorem injectiveFderiv_6 (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p) (EvalPderivCondition : ContDiff ℝ ω T)
    (FlipClosedCondition : ∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t) (t : EncArrTopEncData g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => valueEqZero_744 (t := t) fun p => ?_
  have d := EvalPderivCondition.differentiable (by simp) t
  have c := differentiableAtEqFderiv (analyticAtLeNonnegative hs (FlipClosedCondition t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (FlipClosedCondition t).2] at k
  exact hasDerivAt_pi.1 k p

theorem fderivLeNonnegative {δ : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g} (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ mvPowerSeries g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (EncArrTopEncData g → ℝ) → submoduleInProof_9 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t) ∧
      (∀ p, IsSymmMatrixCondition_2 p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (matrixLog p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (isUnitIffEval i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (eeImpl (k + 1)) t ξ| ≤ Λ) → minAnalyticAt (T t) (fderiv ℝ T t ξ) ≤ (nonnegativeInProof g : ℝ) ^ 7 * Λ :=
  let ⟨T, EvalPderivCondition, FlipClosedCondition, _, TotalDegreeValuationSubringCondition_2, Tn⟩ := detLog hs hd
  ⟨T, EvalPderivCondition, FlipClosedCondition, fun _ => symEqP hs FlipClosedCondition, injectiveFderiv_6 hs EvalPderivCondition FlipClosedCondition, TotalDegreeValuationSubringCondition_2, Tn⟩

end SiegelOptimalBounds.DeprecatedContDiffTheory
